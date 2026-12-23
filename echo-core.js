/* echo-core.js - acoustic heart sensing engine. No dependencies, no DOM.
 * Runs in browsers, Node, and JS engines inside mobile apps.
 *
 * Audio -> per-tone channel response -> range taps -> chest motion (phase)
 *       -> cardiac waveform -> individual beats -> heart rate and HRV.
 *
 * Research prototype. Not a medical device.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.EchoCore = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';
  const VERSION = '0.6.1';
  const C_AIR = 343; // m/s near 20 C
  const N = 512; // probe period in samples (93.75 frames/s at 48 kHz)
  const TAU = 2 * Math.PI;

  // ---------- small maths helpers ----------
  const clamp = (x, a, b) => Math.max(a, Math.min(b, x));
  const mean = a => { let s = 0; for (let i = 0; i < a.length; i++) s += a[i]; return a.length ? s / a.length : NaN; };
  function quantile(a, q) {
    if (!a.length) return NaN;
    const s = Array.from(a).sort((x, y) => x - y), p = (s.length - 1) * q, i = Math.floor(p);
    return i + 1 < s.length ? s[i] + (p - i) * (s[i + 1] - s[i]) : s[i];
  }
  const median = a => quantile(a, 0.5);

  /** In-place radix-2 FFT. inverse=true includes the 1/n scaling. */
  const twiddles = new Map();
  function fft(re, im, inverse) {
    const n = re.length;
    if (n & (n - 1)) throw new Error('FFT length must be a power of two');
    let tw = twiddles.get(n);
    if (!tw) {
      tw = { c: new Float64Array(n / 2), s: new Float64Array(n / 2) };
      for (let i = 0; i < n / 2; i++) { tw.c[i] = Math.cos(TAU * i / n); tw.s[i] = Math.sin(TAU * i / n); }
      twiddles.set(n, tw);
    }
    for (let i = 1, j = 0; i < n; i++) {
      let bit = n >> 1;
      for (; j & bit; bit >>= 1) j ^= bit;
      j ^= bit;
      if (i < j) { let t = re[i]; re[i] = re[j]; re[j] = t; t = im[i]; im[i] = im[j]; im[j] = t; }
    }
    const sg = inverse ? 1 : -1;
    for (let len = 2; len <= n; len <<= 1) {
      const h = len >> 1, st = n / len;
      for (let i = 0; i < n; i += len) {
        for (let k = 0, t = 0; k < h; k++, t += st) {
          const wr = tw.c[t], wi = sg * tw.s[t], a = i + k, b = a + h;
          const xr = re[b] * wr - im[b] * wi, xi = re[b] * wi + im[b] * wr;
          re[b] = re[a] - xr; im[b] = im[a] - xi; re[a] += xr; im[a] += xi;
        }
      }
    }
    if (inverse) for (let i = 0; i < n; i++) { re[i] /= n; im[i] /= n; }
  }

  /** Zero-phase band-pass through the FFT, reflected edges, smooth transitions.
   *  deriv=true also differentiates. lo=0 gives a low-pass. */
  function bandpass(x, fs, lo, hi, deriv) {
    const L = x.length, pad = Math.min(L - 1, Math.round(fs * 4));
    let n = 1; while (n < L + 2 * pad) n <<= 1;
    const re = new Float64Array(n), im = new Float64Array(n);
    // odd reflection keeps value and slope continuous at the ends
    for (let i = 0; i < L; i++) re[pad + i] = x[i];
    for (let i = 1; i <= pad; i++) { re[pad - i] = 2 * x[0] - x[i]; re[pad + L - 1 + i] = 2 * x[L - 1] - x[L - 1 - i]; }
    const e0 = re[0], e1 = re[L + 2 * pad - 1], gap = n - (L + 2 * pad);
    for (let i = 0; i < gap; i++) re[L + 2 * pad + i] = e1 + (e0 - e1) * (0.5 - 0.5 * Math.cos(Math.PI * (i + 1) / (gap + 1)));
    fft(re, im);
    for (let k = 0; k <= n / 2; k++) {
      const f = k * fs / n;
      let g = 1;
      if (lo > 0) g *= 1 / (1 + Math.pow(lo / Math.max(f, 1e-9), 8));
      g *= 1 / (1 + Math.pow(f / hi, 8));
      const w = TAU * f;
      for (const j of (k === 0 || k === n / 2) ? [k] : [k, n - k]) {
        const s = j === k ? 1 : -1;
        if (deriv) { const a = re[j], b = im[j]; re[j] = -s * w * b * g; im[j] = s * w * a * g; }
        else { re[j] *= g; im[j] *= g; }
      }
    }
    if (lo > 0) { re[0] = 0; im[0] = 0; }
    fft(re, im, true);
    return re.slice(pad, pad + L);
  }

  // ---------- probe signal ----------
  /** Periodic, near-constant-envelope chirp built from exact harmonics, so the
   *  loop is seamless and leaks nothing into the audible band. */
  function makeProbe(opt) {
    const { fs, f1 = 17500, f2 = 21000, level = 0.8 } = opt;
    const kLo = Math.ceil(f1 * N / fs), kHi = Math.floor(Math.min(f2, fs * 0.46) * N / fs);
    const K = kHi - kLo + 1;
    if (K < 12) throw new Error('Probe band too narrow for sample rate ' + fs);
    const Xr = new Float64Array(K), Xi = new Float64Array(K), edge = 4;
    const p = new Float64Array(N);
    for (let i = 0; i < K; i++) {
      const d = Math.min(i, K - 1 - i);
      const a = d < edge ? 0.5 - 0.5 * Math.cos(Math.PI * (d + 1) / (edge + 1)) : 1;
      const ph = -Math.PI * i * i / K;
      Xr[i] = a * Math.cos(ph); Xi[i] = a * Math.sin(ph);
      for (let n = 0; n < N; n++) p[n] += a * Math.cos(TAU * ((kLo + i) * n % N) / N + ph);
    }
    let pk = 0; for (const v of p) pk = Math.max(pk, Math.abs(v));
    const g = level / pk, period = new Float32Array(N);
    for (let n = 0; n < N; n++) period[n] = p[n] * g;
    for (let i = 0; i < K; i++) { Xr[i] *= g; Xi[i] *= g; }
    return { fs, N, kLo, kHi, K, Xr, Xi, period, f1: kLo * fs / N, f2: kHi * fs / N, fc: (kLo + kHi) / 2 * fs / N, level };
  }

  // ---------- channel response per probe period ----------
  /** Hann window over two periods: exact nulls on neighbouring tones and very
   *  strong rejection of speech, music and rumble outside the probe band. */
  const HANN = new Float64Array(2 * N);
  for (let i = 0; i < 2 * N; i++) HANN[i] = 0.5 - 0.5 * Math.cos(TAU * i / (2 * N));

  function channelFrames(x, probe) {
    const { K, kLo, Xr, Xi, fs } = probe, M = Math.floor(x.length / N) - 1;
    if (M < 1) return { M: 0, K, Hr: new Float64Array(0), Hi: new Float64Array(0), rate: fs / N, clip: 0, peak: 0 };
    const Hr = new Float64Array(M * K), Hi = new Float64Array(M * K), out = new Float64Array(M);
    const side = []; for (let d = 8; d < 45; d++) { if (2 * kLo - d > 0) side.push(2 * kLo - d); if (2 * probe.kHi + d < N) side.push(2 * probe.kHi + d); } // just outside the probe: no echo can be there
    const re = new Float64Array(2 * N), im = new Float64Array(2 * N);
    let clip = 0, peak = 0;
    for (let i = 0; i < x.length; i++) { const v = Math.abs(x[i]); if (v > peak) peak = v; if (v > 0.985) clip++; }
    // two real frames per complex FFT
    for (let m = 0; m < M; m += 2) {
      const o1 = m * N, two = m + 1 < M, o2 = (m + 1) * N;
      for (let i = 0; i < 2 * N; i++) { re[i] = x[o1 + i] * HANN[i]; im[i] = two ? x[o2 + i] * HANN[i] : 0; }
      fft(re, im);
      for (const b of side) {
        const c = 2 * N - b, ar = re[b] + re[c], ai = im[b] - im[c], br = im[b] + im[c], bi = re[b] - re[c];
        out[m] += Math.log(ar * ar + ai * ai + 1e-20) / side.length; if (two) out[m + 1] += Math.log(br * br + bi * bi + 1e-20) / side.length;
      }
      for (let j = 0; j < K; j++) {
        const b = 2 * (kLo + j), c = 2 * N - b, d = Xr[j] * Xr[j] + Xi[j] * Xi[j], s = 2 / N / d;
        const ar = 0.5 * (re[b] + re[c]), ai = 0.5 * (im[b] - im[c]);
        const br = 0.5 * (im[b] + im[c]), bi = -0.5 * (re[b] - re[c]);
        let q = m * K + j;
        Hr[q] = (ar * Xr[j] + ai * Xi[j]) * s; Hi[q] = (ai * Xr[j] - ar * Xi[j]) * s;
        if (two) { q += K; Hr[q] = (br * Xr[j] + bi * Xi[j]) * s; Hi[q] = (bi * Xr[j] - br * Xi[j]) * s; }
      }
    }
    return { M, K, Hr, Hi, out, rate: fs / N, clip: clip / x.length, peak };
  }

  /** Repairs dropped or repeated audio blocks (seen as a sudden delay step) and
   *  flags frames hit by noise bursts. Works in place. */
  function repairTimeline(F, probe) {
    const { M, K, Hr, Hi } = F, { Xr, Xi, kLo } = probe;
    const bad = new Uint8Array(M), W = new Float64Array(K);
    for (let j = 0; j < K; j++) W[j] = Xr[j] * Xr[j] + Xi[j] * Xi[j];
    const Rr = new Float64Array(K), Ri = new Float64Array(K);
    let shift = 0, glitches = 0, init = 0, rotC = 1, rotS = 0;
    const rot = (m, d) => {
      for (let j = 0; j < K; j++) {
        const a = TAU * (kLo + j) * d / N, c = Math.cos(a), s = Math.sin(a), q = m * K + j;
        const r = Hr[q], i = Hi[q]; Hr[q] = r * c - i * s; Hi[q] = r * s + i * c;
      }
    };
    const corr = m => {
      let a = 0, ai = 0, b = 0, c = 0;
      for (let j = 0; j < K; j++) {
        const q = m * K + j;
        a += W[j] * (Hr[q] * Rr[j] + Hi[q] * Ri[j]); ai += W[j] * (Hi[q] * Rr[j] - Hr[q] * Ri[j]);
        b += W[j] * (Hr[q] * Hr[q] + Hi[q] * Hi[q]); c += W[j] * (Rr[j] * Rr[j] + Ri[j] * Ri[j]);
      }
      rotC = a; rotS = ai;
      return Math.hypot(a, ai) / Math.sqrt(b * c + 1e-300);
    };
    const bestShift = m => {
      const re = new Float64Array(N), im = new Float64Array(N);
      for (let j = 0; j < K; j++) {
        const q = m * K + j;
        re[kLo + j] = W[j] * (Hr[q] * Rr[j] + Hi[q] * Ri[j]);
        im[kLo + j] = W[j] * (Hi[q] * Rr[j] - Hr[q] * Ri[j]);
      }
      fft(re, im, true);
      let bi = 0, bv = -Infinity;
      for (let i = 0; i < N; i++) { const v = re[i] * re[i] + im[i] * im[i]; if (v > bv) { bv = v; bi = i; } }
      return bi;
    };
    for (let m = 0; m < M; m++) {
      if (shift) rot(m, shift);
      if (init < 1) { for (let j = 0; j < K; j++) { Rr[j] += (Hr[m * K + j] - Rr[j]) / (init + 1); Ri[j] += (Hi[m * K + j] - Ri[j]) / (init + 1); } init++; continue; }
      let r = corr(m);
      if (r < 0.8) {
        // A real step persists, so test it on a frame just past the transition.
        const t = Math.min(M - 1, m + 2);
        if (shift && t !== m) rot(t, shift);
        const d = bestShift(t);
        if (d) {
          rot(t, d); const after = corr(t); rot(t, -d);
          if (after > 0.9) {
            glitches++;
            for (let b = Math.max(0, m - 1); b <= t; b++) bad[b] = 1;
            rot(m, d); shift = (shift + d) % N;
            if (t !== m) rot(t, -(shift - d));
            r = corr(m);
            if (r < 0.8) continue;
          } else { if (shift && t !== m) rot(t, -shift); bad[m] = 1; continue; }
        } else { if (shift && t !== m) rot(t, -shift); bad[m] = 1; continue; }
      }
      // Reference follows the current phase, then averages
      const g = 0.03, h = Math.hypot(rotC, rotS) + 1e-300, cr = rotC / h, sr = rotS / h;
      for (let j = 0; j < K; j++) {
        const a = Rr[j] * cr - Ri[j] * sr, b = Rr[j] * sr + Ri[j] * cr;
        Rr[j] = a + g * (Hr[m * K + j] - a); Ri[j] = b + g * (Hi[m * K + j] - b);
      }
    }
    // Interpolate short bad runs
    let nb = 0;
    for (let m = 0; m < M; m++) {
      if (!bad[m]) continue;
      let e = m; while (e < M && bad[e]) e++;
      nb += e - m;
      const a = m - 1, b = e;
      for (let i = m; i < e; i++) for (let j = 0; j < K; j++) {
        const q = i * K + j, qa = a * K + j, qb = b * K + j, w = (i - a) / (b - a);
        if (a >= 0 && b < M) { Hr[q] = Hr[qa] * (1 - w) + Hr[qb] * w; Hi[q] = Hi[qa] * (1 - w) + Hi[qb] * w; }
        else if (a >= 0) { Hr[q] = Hr[qa]; Hi[q] = Hi[qa]; }
        else if (b < M) { Hr[q] = Hr[qb]; Hi[q] = Hi[qb]; }
      }
      m = e;
    }
    return { glitches, badFraction: M ? nb / M : 0, bad };
  }

  /** Per-tone SNR of the probe at the microphone: is ultrasound getting through? */
  function linkQuality(F, probe) {
    const { M, K, Hr, Hi } = F;
    if (M < 6) return { snrDb: -Infinity, usableTones: 0, tones: [] };
    const tones = [];
    for (let j = 0; j < K; j++) {
      // Second difference removes static path and slow motion, leaves noise (gain 6).
      const d = [];
      let p = 0;
      for (let m = 0; m < M; m++) { const q = m * K + j; p += Hr[q] * Hr[q] + Hi[q] * Hi[q]; }
      for (let m = 4; m < M; m++) {
        const a = m * K + j, b = (m - 2) * K + j, c = (m - 4) * K + j;
        const r = Hr[a] - 2 * Hr[b] + Hr[c], i = Hi[a] - 2 * Hi[b] + Hi[c];
        d.push((r * r + i * i) / 6);
      }
      const nz = median(d) / Math.LN2; // median of an exponential -> mean
      tones.push({ f: (probe.kLo + j) * probe.fs / N, snrDb: 10 * Math.log10(Math.max(1e-12, p / M / (nz + 1e-30) - 1)) });
    }
    const s = tones.map(t => t.snrDb);
    return { snrDb: median(s), usableTones: s.filter(v => v > 15).length, tones };
  }

  /** Frequency of a steady interfering tone between 10 and 40 Hz, or 0 if there is none. */
  function steadyLine(Hr, Hi, M, K, rate) {
    const n = 2 ** Math.floor(Math.log2(M)), p = new Float64Array(n / 2);
    for (let j = 1; j < K; j += 4) {
      const re = new Float64Array(n), im = new Float64Array(n); let a = 0, b = 0;
      for (let m = 0; m < n; m++) { a += Hr[m * K + j] / n; b += Hi[m * K + j] / n; }
      for (let m = 0; m < n; m++) { const w = 0.5 - 0.5 * Math.cos(TAU * m / n); re[m] = w * (Hr[m * K + j] - a); im[m] = w * (Hi[m * K + j] - b); }
      fft(re, im); for (let k = 1; k < n / 2; k++) p[k] += re[k] ** 2 + im[k] ** 2 + re[n - k] ** 2 + im[n - k] ** 2;
    }
    const a = Math.ceil(10 * n / rate), b = Math.min(n / 2 - 2, Math.floor(40 * n / rate)); let k = a; for (let i = a; i <= b; i++) if (p[i] > p[k]) k = i;
    if (!(p[k] > 100 * median(p.slice(a, b)))) return 0;
    const l = Math.sqrt(p[k - 1]), c = Math.sqrt(p[k]), h = Math.sqrt(p[k + 1]); // Hann-window peak between bins
    return (k + (h > l ? (2 * h - c) / (c + h) : -(2 * l - c) / (c + l))) * rate / n;
  }

  // ---------- range taps ----------
  function rangeTaps(F, probe, ranges) {
    const { M, K, Hr, Hi } = F, { kLo, kHi, fs } = probe;
    const win = new Float64Array(K); let ws = 0;
    for (let j = 0; j < K; j++) { win[j] = 0.54 - 0.46 * Math.cos(TAU * (j + 0.5) / K); ws += win[j]; }
    const kc = (kLo + kHi) / 2;
    const half = Math.min(Math.round(2 * F.rate), Math.floor((M - 1) / 2));
    const localLine = y => { // local linear fit, so a constant drift is followed right to the edges
      const out = new Float64Array(M);
      for (let m = 0; m < M; m++) {
        const a = clamp(m - half, 0, M - 1), b = clamp(m + half, 0, M - 1);
        let sx = 0, sy = 0, sxx = 0, sxy = 0, n = 0;
        for (let i = a; i <= b; i += 8) { const x = i - m; sx += x; sy += y[i]; sxx += x * x; sxy += x * y[i]; n++; }
        const D = n * sxx - sx * sx; out[m] = D > 0 ? (sy * sxx - sx * sxy) / D : y[m];
      }
      return out;
    };
    const undo = slow => { // remove a slowly changing delay, given as phase at the centre tone
      for (let m = 0; m < M; m++) {
        const dphi = slow[m] - slow[0]; if (Math.abs(dphi) < 1e-9) continue;
        for (let j = 0; j < K; j++) {
          const a = -dphi * (kLo + j) / kc, c = Math.cos(a), s = Math.sin(a), q = m * K + j, r = Hr[q], i = Hi[q];
          Hr[q] = r * c - i * s; Hi[q] = r * s + i * c;
        }
      }
      return slow[M - 1] - slow[0];
    };
    // Coarse clock drift: frame-to-frame rotation of the whole response
    const walk = new Float64Array(M);
    for (let m = 1; m < M; m++) {
      let a = 0, b = 0;
      for (let j = 0, q = m * K, p = q - K; j < K; j++, q++, p++) { a += Hr[q] * Hr[p] + Hi[q] * Hi[p]; b += Hi[q] * Hr[p] - Hr[q] * Hi[p]; }
      walk[m] = walk[m - 1] + Math.atan2(b, a);
    }
    let drift = undo(localLine(walk));
    // Direct speaker->mic path: strongest arrival of the averaged response
    const re = new Float64Array(8 * N), im = new Float64Array(8 * N);
    for (let j = 0; j < K; j++) {
      let a = 0, b = 0; for (let m = 0; m < M; m++) { a += Hr[m * K + j]; b += Hi[m * K + j]; }
      re[kLo + j] = win[j] * a / M; im[kLo + j] = win[j] * b / M;
    }
    fft(re, im, true);
    let pk = 0, pv = -1;
    for (let i = 0; i < 8 * N; i++) { const v = re[i] * re[i] + im[i] * im[i]; if (v > pv) { pv = v; pk = i; } }
    const d0 = pk / 8; // samples
    const tap = delay => {
      const zr = new Float64Array(M), zi = new Float64Array(M), c = new Float64Array(K), s = new Float64Array(K);
      for (let j = 0; j < K; j++) { const a = TAU * (kLo + j) * delay / N; c[j] = win[j] * Math.cos(a) / ws; s[j] = win[j] * Math.sin(a) / ws; }
      for (let m = 0; m < M; m++) {
        let r = 0, i = 0;
        for (let j = 0, q = m * K; j < K; j++, q++) { r += Hr[q] * c[j] - Hi[q] * s[j]; i += Hr[q] * s[j] + Hi[q] * c[j]; }
        zr[m] = r; zi[m] = i;
      }
      return { zr, zi };
    };
    // Fine clock drift, measured on the direct path itself
    const dp = tap(d0), ph = new Float64Array(M);
    for (let m = 0, off = 0; m < M; m++) {
      const a = Math.atan2(dp.zi[m], dp.zr[m]);
      if (m) { const u = a + off - ph[m - 1]; off -= TAU * Math.round(u / TAU); }
      ph[m] = a + off;
    }
    drift += undo(localLine(ph));
    // The direct path cannot move, so any change in it is the electronics (gain
    // control, sample-clock wobble). Divide it out of every frame.
    const ref = tap(d0); let ra = 0; for (let m = 0; m < M; m++) ra += Math.hypot(ref.zr[m], ref.zi[m]) / M;
    for (let m = 0; m < M; m++) {
      const a = ref.zr[m], b = ref.zi[m], e = a * a + b * b; if (!(e > 0.01 * ra * ra)) continue;
      const c = a * ra / e, s = -b * ra / e;
      for (let j = 0, q = m * K; j < K; j++, q++) { const r = Hr[q], i = Hi[q]; Hr[q] = r * c - i * s; Hi[q] = r * s + i * c; }
    }
    // Some phones add a steady tone to their own sound (16 Hz on a Galaxy A71). Follow
    // any such line above the heart band and subtract it from every frame.
    const line = steadyLine(Hr, Hi, M, K, F.rate);
    if (line) for (let j = 0; j < K; j++) for (const y of [Hr, Hi]) {
      const u = new Float64Array(M), v = new Float64Array(M); let m0 = 0; for (let m = 0; m < M; m++) m0 += y[m * K + j] / M;
      const L = Math.min(Math.round(2 * F.rate), M >> 1); let a = 0, b = 0;
      for (let m = 0; m < M; m++) { u[m] = (y[m * K + j] - m0) * Math.cos(TAU * line / F.rate * m); v[m] = (y[m * K + j] - m0) * Math.sin(TAU * line / F.rate * m); }
      const su = new Float64Array(M + 1), sv = new Float64Array(M + 1); for (let m = 0; m < M; m++) { su[m + 1] = su[m] + u[m]; sv[m + 1] = sv[m] + v[m]; }
      for (let m = 0; m < M; m++) { const s = clamp(m - (L >> 1), 0, M - L); a = (su[s + L] - su[s]) * 2 / L; b = (sv[s + L] - sv[s]) * 2 / L; y[m * K + j] -= a * Math.cos(TAU * line / F.rate * m) + b * Math.sin(TAU * line / F.rate * m); }
    }
    const driftPpm = M > 1 ? drift / (TAU * probe.fc * (M - 1) / F.rate) * 1e6 : 0;
    return { direct: ra, line, low: [0.02, 0.04, 0.06].map(r => ({ range: r, ...tap(d0 + 2 * r / C_AIR * fs) })), directDb: 10 * Math.log10(pv * (64 * N * N) / (ws * ws) + 1e-30), driftPpm, taps: ranges.map(r => ({ range: r, ...tap(d0 + 2 * r / C_AIR * fs) })) };
  }

  // ---------- is anybody there? ----------
  /** A living person always moves the echo by breathing and swaying; an empty room
   *  leaves only noise. Checked in 4 s windows, independently of any rhythm:
   *  ratio = slow movement within reach / movement expected from noise alone,
   *  near  = the same against the speaker itself (rejects sound-processing effects),
   *  far   = the same against anything behind the person's place.
   *  Phones put the speaker next to the microphone, so their own slow drift can
   *  match a weak echo. Breathing is then recognised by its size: 'size' is the
   *  movement relative to the direct sound. */
  function presence(low, taps, rate, o, direct) {
    const W = Math.round(4 * rate), hop = Math.round(2 * rate), M = taps[0].zr.length, out = [];
    const prep = t => ({ range: t.range, r: bandpass(t.zr, rate, 0.25, 3), i: bandpass(t.zi, rate, 0.25, 3), a: bandpass(t.zr, rate, 18, 40), b: bandpass(t.zi, rate, 18, 40) });
    const L = low.map(prep), T = taps.map(prep);
    const power = (t, s) => { let mr = 0, mi = 0, e = 0, n = 0; for (let k = s; k < s + W; k++) { mr += t.r[k] / W; mi += t.i[k] / W; } for (let k = s; k < s + W; k++) { e += (t.r[k] - mr) ** 2 + (t.i[k] - mi) ** 2; n += t.a[k] ** 2 + t.b[k] ** 2; } return { range: t.range, e, n: n * 2.75 / 22 }; };
    for (let s = 0; s + W <= M; s += hop) {
      const P = T.map(t => power(t, s)), hit = P.filter(p => p.range <= o.rMax + 1e-9).reduce((a, p) => p.e > a.e ? p : a);
      const nearest = Math.max(...L.map(t => power(t, s).e)), beyond = Math.max(1e-300, ...P.filter(p => p.range > o.rMax + 1e-9).map(p => p.e));
      const v = { t: s / rate, ratio: hit.e / (hit.n + 1e-300), near: hit.e / (nearest + 1e-300), far: hit.e / beyond, size: 10 * Math.log10(hit.e / W / (direct * direct) + 1e-30) };
      v.ok = v.ratio > o.pRatio && v.far > o.pFar && (v.near > o.pNear || (v.near > 0.5 && v.size > (hit.range >= 0.139 ? o.pSize : o.pSizeClose)) || (v.near > 0.42 && v.size > o.pSizeClose));
      v.close = !v.ok && nearest > 4 * hit.e && 10 * Math.log10(nearest / W / (direct * direct) + 1e-30) > -50; out.push(v);
    }
    // Somebody clearly seen in at least half of this recording stays "there" through a borderline moment while the
    // movement is still far stronger than an empty room (real Galaxy A71: person -35 to -65 dB, empty -64 to -78 dB)
    if (out.filter(v => v.ok).length >= out.length / 2) for (const v of out) if (!v.ok && v.ratio > o.pRatio && v.far > o.pFar && v.near > 0.3 && v.size > o.pSizeClose) { v.ok = true; v.close = false; }
    // After 12 s of a clearly seen person, equally strong movement that carries on without a gap is the
    // same person, even when most of it now comes from right next to the phone
    for (const v of out) v.strong = v.ratio > o.pRatio && v.far > o.pFar && v.size > o.pSizeClose;
    for (let i = 0, n = 0; i < out.length; i++) { n = out[i].ok ? n + 1 : 0; if (n >= 5) while (i + 1 < out.length && !out[i + 1].ok && out[i + 1].strong) { out[++i].ok = out[i].carried = true; out[i].close = false; } }
    for (let i = out.length - 1, n = 0; i >= 0; i--) { n = out[i].ok ? n + 1 : 0; if (n >= 5) while (i > 0 && !out[i - 1].ok && out[i - 1].strong) { out[--i].ok = out[i].carried = true; out[i].close = false; } }
    for (let i = 1; i < out.length - 1; i++) if (!out[i].ok && out[i - 1].ok && out[i + 1].ok) out[i].bridged = true; // one still moment is not an absence
    return out;
  }

  // ---------- chest motion from one tap ----------
  /** Algebraic circle fit (Taubin, Newton iteration). */
  function circleFit(x, y, a, b) {
    const n = b - a; let mx = 0, my = 0;
    for (let i = a; i < b; i++) { mx += x[i]; my += y[i]; } mx /= n; my /= n;
    let xx = 0, yy = 0, xy = 0, xz = 0, yz = 0, zz = 0;
    for (let i = a; i < b; i++) { const u = x[i] - mx, v = y[i] - my, z = u * u + v * v; xx += u * u; yy += v * v; xy += u * v; xz += u * z; yz += v * z; zz += z * z; }
    xx /= n; yy /= n; xy /= n; xz /= n; yz /= n; zz /= n;
    const z = xx + yy, cov = xx * yy - xy * xy, vz = zz - z * z;
    const a3 = 4 * z, a2 = -3 * z * z - zz, a1 = vz * z + 4 * cov * z - xz * xz - yz * yz;
    const a0 = xz * (xz * yy - yz * xy) + yz * (yz * xx - xz * xy) - vz * cov;
    let e = 0, f = a0;
    for (let it = 0; it < 30; it++) {
      const df = a1 + e * (2 * a2 + 3 * a3 * e), nx = e - f / df;
      if (!isFinite(nx) || nx === e) break;
      const nf = a0 + nx * (a1 + nx * (a2 + nx * a3));
      if (Math.abs(nf) >= Math.abs(f)) break;
      e = nx; f = nf;
    }
    const det = e * e - e * z + cov;
    const cx = (xz * (yy - e) - yz * xy) / det / 2, cy = (yz * (xx - e) - xz * xy) / det / 2;
    const tr = xx + yy, dd = Math.sqrt((xx - yy) * (xx - yy) + 4 * xy * xy);
    return { cx: cx + mx, cy: cy + my, r: Math.sqrt(cx * cx + cy * cy + z), mx, my, l1: (tr + dd) / 2, l2: (tr - dd) / 2, axis: 0.5 * Math.atan2(2 * xy, xx - yy) };
  }

  /** Displacement phase (rad). Overlapping windows; each uses the breathing arc's
   *  centre when an arc is visible, or its main axis when motion is tiny. */
  function tapMotion(zr, zi, rate) {
    const M = zr.length, W = Math.min(M, Math.round(8 * rate)), hop = Math.max(1, Math.floor(W / 2));
    // Mild smoothing only for estimating the geometry
    const sr = bandpass(zr, rate, 0, 8), si = bandpass(zi, rate, 0, 8);
    const out = new Float64Array(M), wt = new Float64Array(M); let arcs = 0, wins = 0;
    const starts = []; for (let s = 0; s + W < M; s += hop) starts.push(s); starts.push(M - W);
    let prev = null, prevS = 0;
    for (const s of starts) {
      const e = s + W, c = circleFit(sr, si, s, e), d = new Float64Array(W);
      let err = 0; for (let i = s; i < e; i++) { const q = Math.hypot(sr[i] - c.cx, si[i] - c.cy) - c.r; err += q * q; }
      err = Math.sqrt(err / W);
      const span = Math.sqrt(12 * c.l1) / c.r; // approx. arc angle
      const useArc = isFinite(c.r) && span > 0.6 && err / c.r < 0.3;
      wins++;
      if (useArc) {
        arcs++;
        for (let i = 0, off = 0; i < W; i++) {
          const a = Math.atan2(zi[s + i] - c.cy, zr[s + i] - c.cx);
          if (i) { const u = a + off - d[i - 1]; off -= TAU * Math.round(u / TAU); }
          d[i] = a + off;
        }
      } else {
        const ca = Math.cos(c.axis), sa = Math.sin(c.axis), g = 1 / (Math.hypot(c.mx, c.my) + 1e-30);
        for (let i = 0; i < W; i++) d[i] = ((zr[s + i] - c.mx) * ca + (zi[s + i] - c.my) * sa) * g;
      }
      if (prev) { // agree in sign and offset with the previous window on the overlap
        const o = s - prevS, L = W - o; let ma = 0, mb = 0;
        for (let i = 0; i < L; i++) { ma += prev[o + i]; mb += d[i]; } ma /= L; mb /= L;
        let cc = 0; for (let i = 1; i < L; i++) cc += (prev[o + i] - prev[o + i - 1]) * (d[i] - d[i - 1]);
        const sg = !useArc && cc < 0 ? -1 : 1;
        for (let i = 0; i < W; i++) d[i] = sg * (d[i] - mb) + ma;
      }
      for (let i = 0; i < W; i++) { const w = Math.sin(Math.PI * (i + 0.5) / W) ** 2 + 1e-6; out[s + i] += w * d[i]; wt[s + i] += w; }
      prev = d; prevS = s;
    }
    for (let i = 0; i < M; i++) out[i] /= wt[i];
    return { phase: out, arcFraction: arcs / wins };
  }

  // ---------- periodicity ----------
  function acf(x, a, b, lo, hi) {
    let e = 0; for (let i = a; i < b; i++) e += x[i] * x[i];
    const r = new Float64Array(hi + 2);
    for (let l = lo - 1; l <= hi + 1; l++) { let s = 0; for (let i = a + l; i < b; i++) s += x[i] * x[i - l]; r[l] = s / (e + 1e-30) * (b - a) / (b - a - l); }
    return r;
  }

  /** Beat period over time: windowed autocorrelation plus a smooth best path. */
  function trackPeriod(full, fullRate, opt) {
    // The signal is band-limited below 8 Hz, so half rate loses nothing here
    const s = new Float64Array(full.length >> 1), rate = fullRate / 2;
    for (let i = 0; i < s.length; i++) s[i] = full[2 * i];
    const lo = Math.floor(rate * 60 / opt.maxBpm), hi = Math.ceil(rate * 60 / opt.minBpm), M = s.length;
    const W = Math.min(M, Math.round(10 * rate)), hop = Math.round(2 * rate), st = [];
    for (let a = 0; a + W <= M; a += hop) st.push(a);
    const R = st.map(a => acf(s, a, a + W, lo, hi)), avg = new Float64Array(hi + 2);
    for (const r of R) for (let l = lo; l <= hi; l++) avg[l] += r[l] / R.length;
    // Rhythm varies, so blur each lag in proportion to its length
    const blur = r => { const o = new Float64Array(hi + 2); for (let l = lo; l <= hi; l++) { const w = Math.max(1, Math.round(l * 0.04)); let v = 0, n = 0; for (let j = -w; j <= w; j++) if (l + j >= lo && l + j <= hi) { v += r[l + j]; n++; } o[l] = v / n; } return o; };
    const B = blur(avg), peaks = [];
    for (let l = lo + 1; l < hi; l++) if (B[l] >= B[l - 1] && B[l] > B[l + 1] && B[l] > 0) peaks.push(l);
    if (!peaks.length) return { T0: NaN, alts: [], strength: 0, local: null };
    const mx = Math.max(...peaks.map(l => B[l]));
    // Multiples of the true period score alike: take the shortest strong one
    const L0 = peaks.find(l => B[l] >= 0.8 * mx);
    const a = Math.max(lo, Math.floor(L0 * 0.72)), b = Math.min(hi, Math.ceil(L0 * 1.35)), n = b - a + 1;
    let cost = null; const back = [];
    for (const r0 of R) {
      const r = blur(r0), nc = new Float64Array(n), bk = new Int32Array(n);
      for (let i = 0; i < n; i++) {
        let bv = 0, bi = i;
        if (cost) { bv = -Infinity; for (let j = Math.max(0, i - 6); j <= Math.min(n - 1, i + 6); j++) { const v = cost[j] - 30 * Math.log((a + i) / (a + j)) ** 2; if (v > bv) { bv = v; bi = j; } } }
        nc[i] = bv + r[a + i]; bk[i] = bi;
      }
      cost = nc; back.push(bk);
    }
    let bi = 0; for (let i = 1; i < n; i++) if (cost[i] > cost[bi]) bi = i;
    const path = new Array(R.length); for (let w = R.length - 1; w >= 0; w--) { path[w] = a + bi; bi = back[w][bi]; }
    const local = new Float64Array(M);
    for (let i = 0; i < M; i++) { const p = clamp((i - W / 2) / hop, 0, path.length - 1), j = Math.floor(p); local[i] = j + 1 < path.length ? path[j] + (p - j) * (path[j + 1] - path[j]) : path[j]; }
    const alts = peaks.filter(l => B[l] >= 0.35 * mx).sort((x, y) => B[y] - B[x]).slice(0, 4);
    const wide = new Float64Array(full.length); // back to the full rate
    for (let i = 0; i < full.length; i++) wide[i] = 2 * local[Math.min(M - 1, i >> 1)];
    return { avg, avgRate: rate, T0: 2 * L0, alts: alts.map(l => 2 * l), local: wide, strength: mean(path.map((l, i) => Math.max(...[-1, 0, 1].map(d => R[i][clamp(l + d, lo, hi)])))) };
  }

  // ---------- individual beats ----------
  /** Chain of beats maximising template match, with a gentle rhythm prior. */
  function beatChain(score, local, lambda) {
    const M = score.length, D = new Float64Array(M), P = new Int32Array(M).fill(-1);
    for (let t = 0; t < M; t++) {
      const T = local[t], a = Math.round(T * 0.55), b = Math.round(T * 1.7);
      let bv = t < T ? 0 : -Infinity, bi = -1;
      for (let l = a; l <= b && l <= t; l++) { const g = Math.log(l / T), v = D[t - l] - lambda * g * g; if (v > bv) { bv = v; bi = t - l; } }
      if (bv === -Infinity) bv = 0;
      D[t] = score[t] + bv; P[t] = bi;
    }
    let e = M - 1; for (let t = Math.max(0, M - Math.round(local[M - 1])); t < M; t++) if (D[t] > D[e]) e = t;
    const beats = []; for (; e >= 0; e = P[e]) beats.push(e);
    return beats.reverse();
  }

  function matchScore(s, tpl, pre) {
    const M = s.length, L = tpl.length, o = new Float64Array(M);
    let te = 0; for (const v of tpl) te += v * v;
    for (let t = 0; t < M; t++) {
      let c = 0, e = 0;
      for (let i = 0; i < L; i++) { const j = t - pre + i; if (j < 0 || j >= M) continue; c += s[j] * tpl[i]; e += s[j] * s[j]; }
      o[t] = c / Math.sqrt(te * e + 1e-30);
    }
    return o;
  }

  /** Tries several candidate periods; keeps the one whose repeating beat shape
   *  explains the most signal energy (each beat judged against the others). */
  function findBeats(s, track, rate) {
    let best = null; const M = s.length;
    for (const T of new Set([track.T0].concat(track.alts))) {
      let local = T === track.T0 ? track.local : new Float64Array(M).fill(T), f = null;
      for (let pass = 0; pass < 3; pass++) {
        const g = beatsForPeriod(s, { T0: T, local }, pass ? 4 : 10, f && f.template);
        if (!g) break;
        if (!f || g.explained > f.explained) f = g; else break;
        // Follow the rhythm just found: smoothed intervals become the new prior
        const b = g.beats, iv = b.slice(1).map((x, i) => x.t - b[i].t); if (iv.length < 5) break;
        const sm = iv.map((_, i) => median(iv.slice(Math.max(0, i - 2), i + 3)));
        local = new Float64Array(M); let k = 0;
        for (let i = 0; i < M; i++) { while (k < sm.length - 1 && b[k + 1].t < i) k++; local[i] = 0.6 * sm[k] + 0.4 * median(iv); }
      }
      if (!f) continue;
      const bpm = 60 * rate / median(f.beats.slice(1).map((x, i) => x.t - f.beats[i].t));
      f.score = f.explained * Math.exp(-0.5 * (Math.log(bpm / 70) / 0.7) ** 2); // broad resting-rate prior
      if (!best || f.score > best.score) best = f;
    }
    return best;
  }

  function beatsForPeriod(s, track, seeds, tpl0) {
    const M = s.length, T = track.T0, m = M >> 1, t2 = T / 2;
    if (M < 6 * T) return null;
    const h = new Float64Array(m), loc = new Float64Array(m);
    for (let i = 0; i < m; i++) { h[i] = s[2 * i]; loc[i] = track.local[2 * i] / 2; } // signal is < 8 Hz, so half rate is safe
    const pre = Math.round(t2 * 0.3), L = Math.round(t2 * 0.75), lambda = 6; let best = null;
    for (let q = 0; q < seeds; q++) {
      // Learn the beat shape from this recording; no pre-trained model
      const c = Math.round(pre + (m - L) * ((q + 0.5) / seeds) + (q % 4) / 4 * t2);
      if (c - pre < 0 || c - pre + L > m) continue;
      let tpl = tpl0 && q === 0 ? tpl0 : h.slice(c - pre, c - pre + L), sc = null, beats = null;
      for (let it = 0; it < 5; it++) {
        sc = matchScore(h, tpl, pre);
        beats = beatChain(sc, loc, lambda);
        const nt = new Float64Array(L); let n = 0;
        for (const b of beats) { const w = sc[b]; if (w <= 0.2 || b - pre < 0 || b - pre + L > m) continue; for (let i = 0; i < L; i++) nt[i] += w * h[b - pre + i]; n++; }
        if (n < 3) break;
        tpl = nt;
      }
      const v = mean(beats.map(b => sc[b]));
      if (!best || v > best.v) best = { v, tpl, beats };
    }
    if (!best) return null;
    // Full-rate refinement of each beat's position
    const P = 2 * pre, F = 2 * L, seg = b => b - P >= 0 && b - P + F <= M;
    let pos = best.beats.map(b => 2 * b), tpl = null, fr = null;
    for (let it = 0; it < 3; it++) {
      tpl = new Float64Array(F); for (const b of pos) if (seg(b)) for (let i = 0; i < F; i++) tpl[i] += s[b - P + i];
      const at = b => { let c = 0, e = 0; for (let i = 0; i < F; i++) { const j = b - P + i; if (j < 0 || j >= M) continue; c += s[j] * tpl[i]; e += s[j] * s[j]; } return c / Math.sqrt(e + 1e-30); };
      fr = new Float64Array(pos.length);
      pos = pos.map((b, k) => {
        const y = []; for (let d = -4; d <= 4; d++) y.push(at(b + d));
        let j = 4; for (let i = 1; i < 8; i++) if (y[i] > y[i - 1] && y[i] >= y[i + 1] && (y[i] > y[j] || j === 4 && !(y[4] > y[3] && y[4] >= y[5]))) j = i;
        const d2 = y[j - 1] - 2 * y[j] + y[j + 1]; fr[k] = d2 < 0 ? clamp(0.5 * (y[j - 1] - y[j + 1]) / d2, -0.5, 0.5) : 0;
        return clamp(b + j - 4, 0, M - 1);
      });
    }
    // Leave-one-out match: a beat must not vouch for itself through the template
    let ex = 0, tot = 0; for (let i = 0; i < M; i++) tot += s[i] * s[i];
    const sum = new Float64Array(F); for (const b of pos) if (seg(b)) for (let i = 0; i < F; i++) sum[i] += s[b - P + i];
    const out = pos.map((b, k) => {
      let c = 0, e1 = 0, e2 = 0; const own = seg(b) ? 1 : 0;
      for (let i = 0; i < F; i++) { const j = b - P + i; if (j < 0 || j >= M) continue; const v = s[j], u = sum[i] - own * v; c += u * v; e1 += v * v; e2 += u * u; }
      const q = c / Math.sqrt(e1 * e2 + 1e-30); ex += Math.max(0, q) ** 2 * e1;
      return { t: b + fr[k], q };
    });
    // Timing noise: project what the beat shape does not explain onto the shape's
    // slope. Size of that projection = how far noise pushes a beat in time.
    const res = Float64Array.from(s); let te = 0; for (const v of tpl) te += v * v;
    let amp = 0, na = 0;
    for (const b of pos) { let c = 0; for (let i = 0; i < F; i++) { const j = b - P + i; if (j >= 0 && j < M) c += s[j] * tpl[i]; } c /= te; if (seg(b)) { amp += c; na++; } for (let i = 0; i < F; i++) { const j = b - P + i; if (j >= 0 && j < M) res[j] -= c * tpl[i]; } }
    amp /= na || 1;
    const sl = new Float64Array(F); let se = 0; for (let i = 1; i < F - 1; i++) { sl[i] = (tpl[i + 1] - tpl[i - 1]) / 2; se += sl[i] * sl[i]; }
    const pr = []; for (let a = 0; a + F <= M; a += 5) { let c = 0; for (let i = 0; i < F; i++) c += res[a + i] * sl[i]; pr.push(Math.abs(c)); }
    const jitter = 1.4826 * median(pr) / (amp * se + 1e-30); // samples, robust sd
    return { beats: out, template: best.tpl, explained: ex / (tot + 1e-30), jitter };
  }

  // ---------- heart-rate variability ----------
  /** ibi in ms; ok[i] marks trusted intervals. Successive differences are only
   *  taken between neighbouring trusted intervals. */
  function hrv(ibi, ok) {
    const good = i => !ok || ok[i], nn = ibi.filter((_, i) => good(i));
    if (nn.length < 2) return { n: nn.length, meanIbi: nn.length ? nn[0] : NaN, hr: nn.length ? 60000 / nn[0] : NaN, sdnn: NaN, rmssd: NaN, pnn50: NaN, pairs: 0 };
    const m = mean(nn), sd = Math.sqrt(nn.reduce((s, v) => s + (v - m) * (v - m), 0) / (nn.length - 1));
    let d2 = 0, c = 0, p = 0;
    for (let i = 1; i < ibi.length; i++) if (good(i) && good(i - 1)) { const d = ibi[i] - ibi[i - 1]; d2 += d * d; c++; if (Math.abs(d) > 50) p++; }
    return { n: nn.length, meanIbi: m, hr: 60000 / m, sdnn: sd, rmssd: c ? Math.sqrt(d2 / c) : NaN, pnn50: c ? 100 * p / c : NaN, pairs: c };
  }

  // ---------- second opinion ----------
  /** Breathing is slow and smooth, a heartbeat is short and sharp. So look only at the
   *  sharpness of the movement and ask whether it pulses at the proposed heart rate.
   *  (a) magnitude of the second derivative of the complex echo (cf. Kyoto Univ. 2025,
   *      10.1109/ACCESS.2025.3575932); (b) short-time power over 0.4 s (cf. Han et al.
   *      2023, 10.3390/s23156681) of the 8-20 Hz band. Unlike the main method this
   *  never uses the 1-8 Hz waveform. Returns the correlation at the proposed period
   *  and the best one anywhere, for the better of the two measures. */
  /** Some phones make noise in a strict rhythm (an iPhone 12 Pro Max: 3.03 bursts a second; every
   *  second, third and fourth burst passes for 91, 61 and 45 bpm). It is found in the sound just
   *  outside the probe, where no echo can be, as a comb of exact lines. Returns its rate in Hz or 0. */
  function machinePulse(out, rate) {
    const M = out.length, h = Math.round(0.75 * rate), c = new Float64Array(M + 1), y = new Float64Array(M);
    if (M < 8 * rate) return { hz: 0, clear: 0 };
    for (let i = 0; i < M; i++) c[i + 1] = c[i] + out[i];
    for (let i = 0; i < M; i++) { const a = Math.max(0, i - h), b = Math.min(M, i + h + 1); y[i] = out[i] - (c[b] - c[a]) / (b - a); }
    const lim = 3 * 1.4826 * median(Array.from(y, Math.abs)); for (let i = 0; i < M; i++) y[i] = clamp(y[i], -lim, lim) * (0.5 - 0.5 * Math.cos(TAU * (i + 0.5) / M));
    let L = 1; while (L < 8 * M) L *= 2; const re = new Float64Array(L), im = new Float64Array(L); re.set(y); fft(re, im);
    const df = rate / L, P = new Float64Array(Math.ceil(12.5 / df)); for (let i = 0; i < P.length; i++) P[i] = re[i] * re[i] + im[i] * im[i];
    const med = median(Array.from(P.subarray(Math.round(1.2 / df)))) + 1e-30, at = f => Math.log(P[Math.round(f / df)] / med + 1e-3);
    let best = { hz: 0, clear: -1e9 };
    for (let f = 1.9; f <= 6; f += 0.0025) { const H = Math.min(4, Math.floor(12.2 / f)); let v = 0; for (let k = 1; k <= H; k++) v += Math.min(4, at(k * f)); v /= Math.sqrt(H); if (v > best.clear) best = { hz: f, clear: v }; }
    return best;
  }
  /** Takes exactly these frequencies out of a signal and leaves everything else. */
  function withoutPulse(y, hz, rate) {
    if (!hz) return y; const M = y.length, m = mean(y), z = Float64Array.from(y, v => v - m);
    for (let k = 1; k * hz < 12.2; k++) { let a = 0, b = 0; const w = TAU * k * hz / rate; for (let i = 0; i < M; i++) { a += z[i] * Math.cos(w * i); b += z[i] * Math.sin(w * i); } a *= 2 / M; b *= 2 / M; for (let i = 0; i < M; i++) z[i] -= a * Math.cos(w * i) + b * Math.sin(w * i); }
    return z;
  }

  const EV_BPM = Array.from({ length: 81 }, (_, i) => 45 + i);
  function secondOpinion(taps, rate, T0, o, pulses) {
    const clean = y => pulses.reduce((q, hz) => withoutPulse(q, hz, rate), y);
    const M = taps[0].zr.length, E = taps.map(t => { const a = bandpass(t.zr, rate, 0.25, 3), b = bandpass(t.zi, rate, 0.25, 3); let e = 0; for (let i = 0; i < M; i++) e += a[i] * a[i] + b[i] * b[i]; return e; });
    const best = E.map((e, i) => [e, i]).sort((a, b) => b[0] - a[0]).slice(0, 4).map(x => taps[x[1]]);
    const lo = Math.floor(rate * 60 / o.maxBpm), hi = Math.ceil(rate * 60 / o.minBpm), box = (x, h) => { const c = new Float64Array(M + 1), y = new Float64Array(M); for (let i = 0; i < M; i++) c[i + 1] = c[i] + x[i]; for (let i = 0; i < M; i++) { const a = Math.max(0, i - h), b = Math.min(M, i + h + 1); y[i] = (c[b] - c[a]) / (b - a); } return y; };
    const sharp = t => { const a = bandpass(t.zr, rate, 0, 12), b = bandpass(t.zi, rate, 0, 12), y = new Float64Array(M); for (let i = 2; i < M - 2; i++) y[i] = Math.hypot(a[i + 2] - 2 * a[i] + a[i - 2], b[i + 2] - 2 * b[i] + b[i - 2]); const l = box(y.map(v => v * v), Math.round(rate)); return bandpass(clean(y.map((v, i) => v / Math.sqrt(l[i] + 1e-30))), rate, 0.7, 6); };
    const power = t => { const a = bandpass(t.zr, rate, 8, 20), b = bandpass(t.zi, rate, 8, 20), y = box(a.map((v, i) => v * v + b[i] * b[i]), Math.round(0.2 * rate)); return bandpass(clean(y.map(v => Math.log(v + 1e-30))), rate, 0.7, 5); };
    let out = { at: 0, top: 0, hr: NaN }; const curves = [];
    for (const f of [sharp, power]) {
      const R = new Float64Array(hi + 1); for (const t of best) { const y = f(t), c = acf(y, 0, M, lo, hi); for (let l = lo; l <= hi; l++) R[l] += c[l] / best.length; }
      curves.push(R); let k = lo; for (let l = lo; l <= hi; l++) if (R[l] > R[k]) k = l; let at = -1; for (let l = Math.max(lo, Math.floor(T0 * 0.95)); l <= Math.min(hi, Math.ceil(T0 * 1.05)); l++) at = Math.max(at, R[l]);
      if (at > out.at) out = { at, top: R[k], hr: 60 * rate / k };
    }
    out.curves = curves; return out;
  }

  // ---------- full analysis ----------
  const DEFAULTS = {
    minBpm: 42, maxBpm: 150, rMin: 0.08, rMax: 0.45, rLook: 0.60, rStep: 0.02, gate: 0.08, keep: 0.7,
    beatLo: 1.0, beatHi: 8,
    minBeatQ: 0.5, relBeatQ: 0.8,
    // Acceptance limits, set from the empty-room and breathing-only tests
hrScore: 0.70, minSnr: 2.5, strongSnr: 20, weakScoreShort: 0.9, liveAgree: 0.8, liveAgreeMin: 0.1, vetoMin: 0.25, vetoShare: 0.6, hrCoverage: 0.6, hrvScore: 0.75, hrvQ: 0.7, hrvCoverage: 0.7, hrvBeats: 40, minCv: 0.006, minCvStrong: 0.01,
    // Presence limits: empty rooms stay below ratio 4.1, people measured 15 and up (breath held: 4.5 to 200)
    // HRV also needs a full minute, and few beat-to-beat jumps above 20% (the usual sign of misplaced beats)
    hrSeconds: 25, hrvSeconds: 55, hrvJumps: 0.05,
    pRatio: 6, pNear: 3, pFar: 1, pSize: -70, pSizeClose: -58, minPresent: 10, mustBeThereNow: false,
    pulseMin: 2.5, pulseHz: 0 // a weak sign is enough: taking out a few exact frequencies hardly changes the sharpness measures. Never do it to the main waveform: around a jolt that creates a false rhythm (88 bpm in an empty room)
  };

  function analyze(audio, probe, options) {
    const o = Object.assign({}, DEFAULTS, options), reasons = [];
    const res = { version: VERSION, ok: false, hrOk: false, hrvOk: false, reasons, hr: NaN, hrv: null, beats: [], ibi: [], ibiOk: [] };
    const F = channelFrames(audio, probe);
    res.duration = audio.length / probe.fs; res.frameRate = F.rate; res.clip = F.clip; res.peak = F.peak;
    if (F.M < 8 * F.rate || (o.present && !o.mustBeThereNow && !o.live && res.duration < o.hrSeconds)) { reasons.push('too-short'); return res; }
    res.link = linkQuality(F, probe);
    if (!(res.link.snrDb > 10) || res.link.usableTones < 8) { reasons.push('no-probe'); return res; }
    const fix = repairTimeline(F, probe);
    res.glitches = fix.glitches; res.badFraction = fix.badFraction;
    const ranges = []; for (let i = 0; o.rMin + i * o.rStep <= o.rLook + 1e-9; i++) ranges.push(+(o.rMin + i * o.rStep).toFixed(3));
    const T = rangeTaps(F, probe, ranges);
    res.driftPpm = T.driftPpm; res.directDb = T.directDb;
    const rate = F.rate, M = F.M;
    if (!o.present) {
      const V = presence(T.low, T.taps, rate, o, T.direct), on = V.map(v => (v.ok || !!v.bridged) && !(o.clearOnly && v.carried)); res.presence = V;
      let best = null; for (let i = 0; i < on.length; i++) { if (!on[i]) continue; let e = i; while (e + 1 < on.length && on[e + 1]) e++; if (!best || e - i > best[1] - best[0]) best = [i, e]; i = e; }
      res.here = on.length > 0 && on[on.length - 1];
      if (o.live) {
        res.surely = on.some(Boolean); // seen by the strict rules at least once
        const n = V.length, few = V.slice(-3), near = V.filter(v => v.ok && v.near > o.pNear).map(v => v.size), own = near.length ? median(near) : -Infinity;
        res.seen = few.every(v => v.near <= o.pNear && v.size < own - 6) ? 'left' : few.some((v, i) => on[n - few.length + i] || v.strong) ? 'here' : few.every(v => v.ratio > o.pRatio && v.near > o.pNear) ? 'too-far' : 'nobody';
      }
      else {
      if (!best || (o.mustBeThereNow && !res.here)) { reasons.push(V.length && (V.filter(v => v.close).length > V.length / 2 || (o.mustBeThereNow && V.slice(-2).every(v => v.strong && v.near <= 0.5))) ? 'too-close' : V.length && V.filter(v => v.ratio > o.pRatio && v.near > o.pNear).length > V.length / 2 ? 'too-far' : 'nobody'); return res; }
      // After somebody leaves, the room settles with movement far below that of a body
      const lev = median(V.slice(best[0], best[1] + 1).map(v => v.ratio));
      // (also when it no longer stands out from the speaker and is much smaller than before)
      const clear = V.slice(best[0], best[1] + 1).filter(v => v.near > o.pNear).map(v => v.size), usual = clear.length ? median(clear) : -Infinity;
      const settling = v => v.ratio < 0.01 * lev || (v.near <= o.pNear && v.size < usual - 6), end = best[1];
      while (best[1] > best[0] && settling(V[best[1]])) best[1]--;
      while (best[0] < best[1] && settling(V[best[0]])) best[0]++;
      if (o.mustBeThereNow && end - best[1] > 1) { res.here = false; reasons.push('nobody'); return res; }
      const whole = best[0] === 0 && best[1] === on.length - 1;
      // Keep only the stretch with a person, without the moments of sitting down or leaving
      const a = best[0] === 0 ? 0 : V[best[0]].t + 5, b = best[1] === on.length - 1 ? res.duration : V[best[1]].t - 1; // 1 s less: movement is smeared slightly past the moment of leaving
      if (b - a < (o.mustBeThereNow ? o.minPresent : o.hrSeconds)) { reasons.push('left'); return res; }
      if (!whole) { const cut = analyze(audio.subarray(Math.round(a * probe.fs), Math.round(b * probe.fs)), probe, Object.assign({}, options, { present: true })); return Object.assign(cut, { presence: V, here: res.here, recordedS: res.duration, startS: a, cropped: true }); }
      }
    }
    // White phase noise fills both bands in a known ratio, so the quiet 18-40 Hz
    // band tells how much of the 'heartbeat' band is only noise.
    const gain = (lo, hi) => { let q = 0; for (let f = 0.05; f < rate / 2; f += 0.05) q += (f / (1 + (lo / f) ** 8) / (1 + (f / hi) ** 8)) ** 2; return q; };
    const nRatio = gain(o.beatLo, o.beatHi) / gain(18, 40);
    // Nearest moving surface: the chest should be the closest thing that moves
    const mv = T.taps.map(tp => { const a = bandpass(tp.zr, rate, 0.1, 6), b = bandpass(tp.zi, rate, 0.1, 6), n = bandpass(tp.zr, rate, 18, 40); let e = 0, h = 0; for (let i = 0; i < M; i++) { e += a[i] * a[i] + b[i] * b[i]; h += 2 * n[i] * n[i]; } return Math.max(0, e / M - 0.3 * h / M); });
    const mMax = Math.max(...mv); let near = mv.findIndex((v, i) => v >= 0.25 * mMax && v >= (mv[i - 1] || 0) && v >= (mv[i + 1] || 0));
    if (near < 0) near = mv.indexOf(mMax);
    res.range = ranges[near];
    if (res.range > o.rMax) { reasons.push('too-far'); return res; } // nothing moving within reach
    const pulse = res.pulse = machinePulse(F.out, rate), pulses = [...(o.pulseHz ? [o.pulseHz] : []), ...(pulse.clear >= o.pulseMin && !(Math.abs(pulse.hz - o.pulseHz) < 0.03) ? [pulse.hz] : [])];
    // Every range up to just behind the nearest mover is a candidate. The chest may
    // echo less than the abdomen, so rank by heartbeat rhythm, not by echo power.
    const W = Math.round(2 * rate), cand = [], near2 = res.range;
    for (const tp of T.taps) {
      if (tp.range > Math.min(o.rMax, near2 + o.gate) + 1e-9) break;
      const m = tapMotion(tp.zr, tp.zi, rate), v = bandpass(m.phase, rate, o.beatLo, o.beatHi, true), hf = bandpass(m.phase, rate, 18, 40, true);
      let nv = 0, sv = 0; for (let i = 0; i < M; i++) { nv += hf[i] * hf[i]; sv += v[i] * v[i]; }
      // Normalise local strength so that one jolt cannot dominate
      const lv = [], s = new Float64Array(M);
      for (let a = 0; a < M; a += W) { let e = 0, n = 0; for (let i = a; i < Math.min(M, a + W); i++) { e += v[i] * v[i]; n++; } lv.push(Math.sqrt(e / n)); }
      const ref = median(lv) + 1e-12;
      for (let i = 0; i < M; i++) { const p = clamp((i - W / 2) / W, 0, lv.length - 1), j = Math.floor(p), g = j + 1 < lv.length ? lv[j] + (p - j) * (lv[j + 1] - lv[j]) : lv[j]; s[i] = clamp(v[i] / Math.max(g, 0.5 * ref), -4, 4); }
      const snr = sv / (nv * nRatio + 1e-30), track = trackPeriod(s, rate, o);
      cand.push({ range: tp.range, m, s, snr, track, w: Math.max(0, track.strength) * Math.max(0, 1 - 1 / snr) }); // snr 1 = pure noise
    }
    const lead = cand.reduce((a, c) => c.w > a.w ? c : a);
    if (!(lead.w > 0)) { reasons.push('no-motion'); return res; }
    res.range = lead.range; res.snr = lead.snr;
    // Principal component of the good neighbours: aligns sign, averages noise
    const top = cand.filter(c => Math.abs(c.range - lead.range) <= o.gate + 1e-9 && c.w > o.keep * lead.w), n = top.length;
    const G = top.map(a => top.map(b => { let c = 0; for (let t = 0; t < M; t++) c += a.s[t] * b.s[t]; return c * a.w * b.w / M; }));
    let w = top.map(c => c === lead ? 1 : 0);
    for (let it = 0; it < 60; it++) { const u = G.map(g => g.reduce((q, x, j) => q + x * w[j], 0)), q = Math.hypot(...u) + 1e-30; w = u.map(x => x / q); }
    const sig = new Float64Array(M); for (let i = 0; i < n; i++) for (let t = 0; t < M; t++) sig[t] += w[i] * top[i].w * top[i].s[t];
    const track = trackPeriod(sig, rate, o), motion = lead.m.phase;
    if (o.debug) res.debug = { taps: cand.map(c => c.m), vb: cand.map(c => c.s) };
    res.strength = track.strength || 0;
    res.arcFraction = lead.m.arcFraction;
    res.waveform = sig; res.motion = motion.map(p => p * C_AIR / (4 * Math.PI * probe.fc) * 1000); // mm
    // Breathing: dominant slow motion of the chest
    { const b = bandpass(motion, rate, 0.1, 0.6); const lo = Math.round(rate * 1.8), hi = Math.min(Math.round(rate * 9), Math.floor(M / 2)); if (hi > lo + 2) { const r = acf(b, 0, M, lo, hi); let bi = lo; for (let l = lo; l <= hi; l++) if (r[l] > r[bi]) bi = l; res.breathing = r[bi] > 0.4 ? 60 * rate / bi : NaN; } }
    if (!isFinite(track.T0)) { reasons.push('no-rhythm'); return res; }
    const fb = findBeats(sig, track, rate);
    if (!fb) { reasons.push('too-short'); return res; }
    res.template = fb.template; res.explained = fb.explained;
    { // spread of beat periods, used to spot fans and other machines
      const iv = fb.beats.slice(1).map((b, i) => b.t - fb.beats[i].t), md = median(iv); res.periodCv = 1.4826 * median(iv.map(v => Math.abs(v - md))) / md; }
    const t0 = N / probe.fs; // frame centre offset
    res.beats = fb.beats.map(b => ({ t: b.t / rate + t0, q: b.q }));
    const B = res.beats;
    for (let i = 1; i < B.length; i++) res.ibi.push((B[i].t - B[i - 1].t) * 1000);
    // A beat much less clear than the rest of the same recording may be misplaced
    const minQ = Math.max(o.minBeatQ, o.relBeatQ * median(B.map(b => b.q)));
    res.ibiOk = res.ibi.map((v, i) => {
      const nb = res.ibi.slice(Math.max(0, i - 5), i + 6), m = median(nb);
      const f0 = Math.max(0, Math.floor(fb.beats[i].t)), f1 = Math.min(M - 1, Math.ceil(fb.beats[i + 1].t));
      let bad = 0; for (let f = f0; f <= f1; f++) bad += fix.bad[f];
      return B[i].q >= minQ && B[i + 1].q >= minQ && Math.abs(v - m) < 0.3 * m && bad < 6;
    });
    res.beatQ = median(B.map(b => b.q)); res.coverage = mean(res.ibiOk.map(Number));
    const H = hrv(res.ibi, res.ibiOk);
    // Timing noise inflates variability: each interval carries 2 sigma^2, each
    // successive difference 6 sigma^2. Report both the raw and corrected values.
    { let j = 0, c = 0; for (let i = 1; i < res.ibi.length; i++) if (res.ibiOk[i] && res.ibiOk[i - 1]) { c++; if (Math.abs(res.ibi[i] / res.ibi[i - 1] - 1) > 0.2) j++; } res.jumps = c ? j / c : 1; }
    res.jitterMs = fb.jitter / rate * 1000;
    const j2 = res.jitterMs ** 2, fixv = (v, k) => Math.sqrt(Math.max(0, v * v - k * j2));
    H.rmssdRaw = H.rmssd; H.sdnnRaw = H.sdnn; H.rmssd = fixv(H.rmssd, 6); H.sdnn = fixv(H.sdnn, 2);
    res.hr = H.n >= 5 ? H.hr : 60 * rate / track.T0;
    res.score = res.explained + res.strength;
    res.second = secondOpinion(T.taps.filter(t => t.range <= o.rMax + 1e-9), rate, 60 * rate / res.hr, o, pulses);
    { // how well each heart rate fits this piece, for following it over time
      const at = (R, rt) => EV_BPM.map(b => { const l = 60 * rt / b, j = Math.floor(l); return R[j] === undefined || R[j + 1] === undefined ? 0 : R[j] + (l - j) * (R[j + 1] - R[j]); });
      res.evidence = [at(track.avg, track.avgRate), ...res.second.curves.map(c => at(c, rate))]; delete res.second.curves; }
    const machine = res.machine = res.periodCv < (res.strength > 0.9 ? o.minCvStrong : o.minCv); // no living heart is this regular
    // In a short piece a faint heartbeat needs a much clearer rhythm: chance rhythms on a real phone reached 0.83
    const need = res.snr < o.strongSnr && res.duration < 40 ? Math.max(o.hrScore, o.weakScoreShort) : o.hrScore;
    // A live number comes from a short piece, so the second method must agree with it. A full
    // recording is refused only when the second method clearly points to another rate.
    const S2 = res.second, doubt = o.mustBeThereNow ? S2.at < o.liveAgreeMin || S2.at < o.liveAgree * S2.top : S2.top >= o.vetoMin && S2.at < o.vetoShare * S2.top;
    res.hrOk = res.score >= need && res.snr >= o.minSnr && res.coverage >= o.hrCoverage && !machine && !doubt;
    res.hrvOk = res.hrOk && res.score >= o.hrvScore && res.beatQ >= o.hrvQ && res.coverage >= o.hrvCoverage && H.n >= o.hrvBeats && res.duration >= o.hrvSeconds && res.jumps <= o.hrvJumps;
    res.hrv = H; res.ok = res.hrOk;
    // The carried-on stretch may be blurred. If it spoils the reading, judge only the part where the
    // person was seen clearly; that part has to pass every check by itself.
    if (!res.hrOk && !machine && !o.present && !o.live && !o.mustBeThereNow && !o.clearOnly && res.presence.some(v => v.carried)) {
      const c = analyze(audio, probe, Object.assign({}, options, { clearOnly: true })); if (c.hrOk) return c;
    }
    if (!res.hrOk) reasons.push(machine ? 'machine-rhythm' : res.snr < o.minSnr ? 'no-motion' : 'weak-heartbeat');
    else if (!res.hrvOk) reasons.push((H.n < o.hrvBeats || res.duration < o.hrvSeconds) && res.beatQ >= o.hrvQ && res.coverage >= o.hrvCoverage ? 'few-beats' : 'hrv-quality');
    return res;
  }

  // ---------- constant reading ----------
  /** Is anybody there right now? Needs only 3 s of sound. Movement within reach is measured as
   *  the change between neighbouring tenths of a second, relative to the direct sound (dB). The
   *  slow drift of speaker and microphone hardly counts that way. Real Galaxy A71: empty room
   *  -76 at most, a person at 20 cm -73 or more, at 10 cm -67 or more. */
  const QUICK = { seconds: 3, on: -71.5, off: -74, weak: -65, overOn: 5, overOff: 3 }; // over: dB above this device's own noise
  function quickCheck(audio, probe) {
    const F = channelFrames(audio, probe), M = F.M, D = Math.max(2, Math.round(0.096 * F.rate));
    if (M < 6 * D) return { size: NaN, snrDb: NaN };
    const snrDb = linkQuality(F, probe).snrDb; if (!(snrDb > 10)) return { size: NaN, snrDb };
    repairTimeline(F, probe);
    const T = rangeTaps(F, probe, [0.1, 0.13, 0.16, 0.2, 0.24, 0.28, 0.32, 0.36, 0.4]);
    const e = T.taps.map(t => { const a = new Float64Array(M + 1), b = new Float64Array(M + 1); for (let i = 0; i < M; i++) { a[i + 1] = a[i] + t.zr[i]; b[i + 1] = b[i] + t.zi[i]; } let q = 0, n = 0; for (let i = D; i + D <= M; i++) { q += ((a[i + D] - 2 * a[i] + a[i - D]) / D) ** 2 + ((b[i + D] - 2 * b[i] + b[i - D]) / D) ** 2; n++; }
      // This device's own noise, from differences too fast for any body; white noise would give 1/3 of its power times 1/D
      const w = []; for (let i = 4; i < M; i++) w.push((t.zr[i] - 2 * t.zr[i - 2] + t.zr[i - 4]) ** 2 + (t.zi[i] - 2 * t.zi[i - 2] + t.zi[i - 4]) ** 2);
      return { e: q / n, noise: median(w) / Math.LN2 / 3 / D * 1.5 }; }), top = e.reduce((x, y) => y.e > x.e ? y : x);
    return { size: 10 * Math.log10(top.e / (T.direct * T.direct) + 1e-30), over: 10 * Math.log10(top.e / (top.noise + 1e-300)), snrDb };
  }

  /** Follows the heart rate over time (hidden Markov model over 45 to 125 bpm). Every piece says
   *  how well each rate fits; a heart cannot jump, so neighbouring pieces have to tell one story.
   *  The sharpness evidence counts only where both of its measures exceed chance at the same rate. */
  function makeTracker() {
    const G = EV_BPM.length; let p = new Float64Array(G).fill(1 / G);
    return {
      step(ev) {
        const n = new Float64Array(G); let s = 0;
        for (let i = 0; i < G; i++) for (let d = -8; d <= 8; d++) { const j = i + d; if (j >= 0 && j < G) n[j] += p[i] * Math.exp(-Math.abs(d) / 0.7); }
        for (const v of n) s += v; for (let i = 0; i < G; i++) n[i] = 0.98 * n[i] / s + 0.02 / G;
        if (ev) {
          const at = (c, i) => i >= 0 && i < G ? ev[c][i] : -1, m3 = (c, i) => Math.max(at(c, i - 1), at(c, i), at(c, i + 1));
          const own = (c, i) => m3(c, i) - 0.8 * Math.max(0, at(c, 2 * (EV_BPM[0] + i) - EV_BPM[0])); // half the true rate fits as well: do not count that
          const L = EV_BPM.map((_, i) => 6 * (m3(0, i) + 2 * Math.max(0, Math.min(own(1, i), own(2, i)) - 0.1))), mx = Math.max(...L);
          s = 0; for (let i = 0; i < G; i++) { n[i] *= Math.exp(L[i] - mx); s += n[i]; } for (let i = 0; i < G; i++) n[i] /= s;
        }
        p = n; let bi = 0, bv = -1; const mass = i => { let v = 0; for (let d = -5; d <= 5; d++) if (i + d >= 0 && i + d < G) v += p[i + d]; return v; };
        for (let i = 0; i < G; i++) { const v = mass(i); if (v > bv) { bv = v; bi = i; } }
        let a = 0; for (let d = -5; d <= 5; d++) if (bi + d >= 0 && bi + d < G) a += p[bi + d] * EV_BPM[bi + d];
        return { hr: a / bv, sure: bv };
      }
    };
  }

  /** Decides what a constant reading shows. Times in seconds of recorded sound.
   *  quick(t, check) every half second, heart(t, result) after each longer piece. */
  function makeLive() {
    // pulseHz: strict rhythm of this phone's own noise, once three pieces agree on it
    const S = { state: 'starting', hr: NaN, sure: 0, since: NaN, hrv: null, weak: false, pulseHz: 0 }, pulses = []; let told = false, missed = false, low = 0, high = 0, tr = null, slow = 0, mach = 0, steps = 0, sizes = [], hrvAt = -1e9;
    const clear = () => { S.hr = NaN; S.sure = 0; S.hrv = null; S.weak = S.faint = S.known = false; tr = makeTracker(); mach = steps = 0; sizes = []; };
    const arrive = t => { clear(); S.state = 'person'; S.since = t; }, leave = () => { clear(); S.state = 'nobody'; S.since = NaN; slow = 0; }; clear();
    S.quick = (t, q) => {
      if (!isFinite(q.size)) { if (++low >= 4) { leave(); S.state = 'no-sound'; } return S; }
      if (S.state === 'no-sound') S.state = 'starting';
      low = q.size < QUICK.off || q.over < QUICK.overOff ? low + (q.size < QUICK.off ? 1 : 0.67) : 0; high = q.size > QUICK.on && q.over > QUICK.overOn ? high + 1 : 0;
      if (S.state === 'person') { sizes.push(q.size); if (sizes.length > 40) sizes.shift(); if (low >= 2) leave(); else { const m = median(sizes); S.weak = sizes.length >= 10 && m < QUICK.weak; S.faint = m < QUICK.weak + 5; } }
      else if (high >= 2 && slow < 2) arrive(t - 1); else if (low >= 2) { S.state = 'nobody'; slow = 0; }
      S.maybe = S.state !== 'person' && high >= 2; // something moves, but the longer check said it is no person: ask that check again
      if (S.weak) S.hr = NaN;
      if (t - hrvAt > 40) S.hrv = null;
      return S;
    };
    S.heart = (t, r, since) => { // since: start of the stay this piece belongs to
      if (r.pulse && r.pulse.clear >= DEFAULTS.pulseMin) {
        pulses.push(r.pulse.hz); if (pulses.length > 30) pulses.shift(); let b = 0;
        for (const p of pulses) { const g = pulses.filter(q => Math.abs(q - p) < 0.03); if (g.length >= 3 && g.length > b) { b = g.length; S.pulseHz = median(g); } }
        if (S.pulseHz && !told) { told = true; if (missed) { tr = makeTracker(); steps = 0; S.hr = NaN; S.hrv = null; } } // earlier pieces still held the noise: start afresh
      }
      if (r.seen) { slow = r.seen === 'here' ? 0 : slow + (r.seen === 'left' ? 2 : 1); if (S.state === 'person' && slow >= 2) { const k = slow; leave(); slow = k; } }
      if (r.pulse && !(r.pulse.clear >= DEFAULTS.pulseMin) && !S.pulseHz) missed = true;
      if (S.maybe && r.seen === 'here' && r.surely) { arrive(t - 1); return S; }
      if (S.state !== 'person' || since !== S.since) return S;
      if (r.surely) S.known = true;
      mach = r.machine ? mach + 1 : Math.max(0, mach - 1);
      steps++;
      // Under 20 s the phone's own regular noise cannot be recognised reliably, so the sharpness measures wait
      const ev = r.evidence && !r.machine && r.snr >= DEFAULTS.minSnr ? r.duration >= 19.5 ? r.evidence : [r.evidence[0], r.evidence[1].map(() => 0), r.evidence[2].map(() => 0)] : null, h = tr.step(ev); S.sure = h.sure;
      S.hr = !S.weak && S.known && steps >= 3 && mach < 2 && h.sure >= (isFinite(S.hr) ? 0.7 : S.faint ? 0.93 : 0.85) ? h.hr : NaN;
      if (!isFinite(S.hr) || (S.hrv && Math.abs(S.hrv.hr - S.hr) > 8)) S.hrv = null;
      return S;
    };
    S.variability = (t, r, since) => { // a longer piece; every check for HRV stays as strict as in a full recording
      if (S.state === 'person' && since === S.since && r.hrvOk && isFinite(S.hr) && Math.abs(r.hr - S.hr) <= 5) { S.hrv = { rmssd: r.hrv.rmssd, sdnn: r.hrv.sdnn, hr: r.hr }; hrvAt = t; }
      return S;
    };
    return S;
  }

  // ---------- comparison with a reference device ----------
  /** Aligns two beat-interval lists by lag (no shared clock needed), then scores. */
  function compareIbi(est, ok, ref) {
    const cum = a => { const c = [0]; for (const v of a) c.push(c[c.length - 1] + v); return c; };
    if (est.length < 10 || ref.length < 10) return null;
    const E = cum(est), R = cum(ref); let best = null;
    const near = v => { let l = 0, h = R.length - 1; while (h - l > 1) { const m = (l + h) >> 1; if (R[m] <= v) l = m; else h = m; } return v - R[l] < R[h] - v ? l : h; };
    const score = off => { let s = 0, n = 0; for (let i = 0; i < E.length; i++) { const v = E[i] + off; if (v < -300 || v > R[R.length - 1] + 300) continue; s += Math.min(200, Math.abs(R[near(v)] - v)); n++; } return n >= 0.6 * Math.min(E.length, R.length) ? s / n : Infinity; };
    for (let off = -E[E.length - 1] * 0.4; off <= R[R.length - 1] - E[E.length - 1] * 0.6; off += 20) { const s = score(off); if (!best || s < best.s) best = { s, off }; }
    if (!best || !isFinite(best.s)) return null;
    for (let off = best.off - 20, c = best.off; off <= c + 20; off += 2) { const s = score(off); if (s < best.s) best = { s, off }; }
    const err = [], pairs = [];
    for (let i = 0; i < est.length; i++) {
      if (ok && !ok[i]) continue;
      const a = near(E[i] + best.off), b = near(E[i + 1] + best.off);
      if (b !== a + 1 || Math.abs(R[a] - E[i] - best.off) > 250 || Math.abs(R[b] - E[i + 1] - best.off) > 250) continue;
      err.push(Math.abs(est[i] - ref[a])); pairs.push([est[i], ref[a]]);
    }
    if (err.length < 5) return null;
    return { matched: err.length, medianAbsMs: median(err), p90AbsMs: quantile(err, 0.9), meanAbsMs: mean(err), alignMs: best.s, offsetMs: best.off, pairs, est: hrv(est, ok), ref: hrv(ref) };
  }

  return { VERSION, N, C_AIR, DEFAULTS, makeProbe, channelFrames, repairTimeline, linkQuality, rangeTaps, quickCheck, machinePulse, QUICK, makeTracker, makeLive, analyze, hrv, compareIbi, bandpass, fft, circleFit, median, quantile };
});
