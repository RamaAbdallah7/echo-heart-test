/* Session files: one ZIP with the raw ultrasonic audio (WAV) and labels (JSON). */
(function (root, factory) { if (typeof module === 'object' && module.exports) module.exports = factory(); else root.SessionFile = factory(); })(typeof self !== 'undefined' ? self : this, function () {
  'use strict';
  const enc = new TextEncoder(), dec = new TextDecoder();
  /** 16-bit mono WAV. meta (JSON) travels inside the file as a comment chunk. */
  function wavEncode(x, fs, meta) {
    let note = enc.encode(JSON.stringify(meta || {})); if (note.length % 2) { const n = new Uint8Array(note.length + 1); n.set(note); n[note.length] = 32; note = n; }
    const info = 12 + note.length, size = 44 + 8 + info + x.length * 2 - 0, b = new ArrayBuffer(size), v = new DataView(b), u = new Uint8Array(b);
    const S = (o, s) => { for (let i = 0; i < s.length; i++) u[o + i] = s.charCodeAt(i); };
    S(0, 'RIFF'); v.setUint32(4, size - 8, true); S(8, 'WAVEfmt '); v.setUint32(16, 16, true); v.setUint16(20, 1, true); v.setUint16(22, 1, true);
    v.setUint32(24, fs, true); v.setUint32(28, fs * 2, true); v.setUint16(32, 2, true); v.setUint16(34, 16, true);
    S(36, 'LIST'); v.setUint32(40, info, true); S(44, 'INFOICMT'); v.setUint32(52, note.length, true); u.set(note, 56);
    const d = 44 + info; S(d, 'data'); v.setUint32(d + 4, x.length * 2, true);
    for (let i = 0, o = d + 8; i < x.length; i++, o += 2) v.setInt16(o, Math.max(-32768, Math.min(32767, Math.round(x[i] * 32767))), true);
    return u;
  }
  function wavDecode(u) {
    const v = new DataView(u.buffer, u.byteOffset, u.byteLength), S = o => String.fromCharCode(u[o], u[o + 1], u[o + 2], u[o + 3]);
    if (u.length < 44 || S(0) !== 'RIFF' || S(8) !== 'WAVE') throw new Error('Not a WAV file');
    let o = 12, f = null, meta = null, data = null;
    while (o + 8 <= u.length) {
      const id = S(o), n = v.getUint32(o + 4, true), p = o + 8;
      if (id === 'fmt ') f = { tag: v.getUint16(p, true), ch: v.getUint16(p + 2, true), fs: v.getUint32(p + 4, true), bits: v.getUint16(p + 14, true) };
      else if (id === 'LIST' && S(p) === 'INFO' && S(p + 4) === 'ICMT') { try { meta = JSON.parse(dec.decode(u.subarray(p + 12, p + 12 + v.getUint32(p + 8, true))).replace(/\0+$/, '')); } catch (e) { meta = null; } }
      else if (id === 'data') { data = [p, Math.min(n, u.length - p)]; }
      o = p + n + (n & 1);
    }
    if (!f || !data) throw new Error('WAV file is incomplete');
    const by = f.bits / 8, N = Math.floor(data[1] / (by * f.ch)), x = new Float32Array(N);
    const isF = f.tag === 3 || (f.tag === 65534 && f.bits === 32);
    if (!(f.bits === 16 || f.bits === 24 || f.bits === 32)) throw new Error('Unsupported WAV format');
    for (let i = 0, q = data[0]; i < N; i++, q += by * f.ch) x[i] = f.bits === 16 ? v.getInt16(q, true) / 32768 : f.bits === 24 ? ((v.getUint8(q) | (v.getUint8(q + 1) << 8) | (v.getInt8(q + 2) << 16)) / 8388608) : isF ? v.getFloat32(q, true) : v.getInt32(q, true) / 2147483648;
    return { audio: x, fs: f.fs, meta };
  }
  let table = null;
  function crc32(u) { if (!table) { table = new Uint32Array(256); for (let i = 0; i < 256; i++) { let c = i; for (let k = 0; k < 8; k++) c = c & 1 ? 0xEDB88320 ^ (c >>> 1) : c >>> 1; table[i] = c >>> 0; } } let c = 0xFFFFFFFF; for (let i = 0; i < u.length; i++) c = table[(c ^ u[i]) & 255] ^ (c >>> 8); return (c ^ 0xFFFFFFFF) >>> 0; }
  /** Uncompressed ZIP. files: [{name, data:Uint8Array}] */
  function zip(files, when) {
    const d = when || new Date(), time = (d.getHours() << 11) | (d.getMinutes() << 5) | (d.getSeconds() >> 1), date = ((d.getFullYear() - 1980) << 9) | ((d.getMonth() + 1) << 5) | d.getDate();
    const parts = [], cen = []; let off = 0;
    for (const f of files) {
      const n = enc.encode(f.name), crc = crc32(f.data), h = new Uint8Array(30 + n.length), v = new DataView(h.buffer);
      const body = (w, o) => { w.setUint16(o, 20, true); w.setUint16(o + 2, 0x800, true); w.setUint16(o + 4, 0, true); w.setUint16(o + 6, time, true); w.setUint16(o + 8, date, true); w.setUint32(o + 10, crc, true); w.setUint32(o + 14, f.data.length, true); w.setUint32(o + 18, f.data.length, true); w.setUint16(o + 22, n.length, true); };
      v.setUint32(0, 0x04034b50, true); body(v, 4); h.set(n, 30); parts.push(h, f.data);
      const c = new Uint8Array(46 + n.length), w = new DataView(c.buffer); w.setUint32(0, 0x02014b50, true); w.setUint16(4, 20, true); body(w, 6); w.setUint32(42, off, true); c.set(n, 46); cen.push(c);
      off += h.length + f.data.length;
    }
    const cs = cen.reduce((a, c) => a + c.length, 0), e = new Uint8Array(22), v = new DataView(e.buffer); v.setUint32(0, 0x06054b50, true); v.setUint16(8, files.length, true); v.setUint16(10, files.length, true); v.setUint32(12, cs, true); v.setUint32(16, off, true);
    return new Blob([...parts, ...cen, e], { type: 'application/zip' });
  }
  /** Reads files made by zip() above. */
  function unzip(u) {
    const v = new DataView(u.buffer, u.byteOffset, u.byteLength), out = {}; let o = 0;
    while (o + 30 <= u.length && v.getUint32(o, true) === 0x04034b50) {
      const m = v.getUint16(o + 8, true), n = v.getUint32(o + 18, true), a = v.getUint16(o + 26, true), b = v.getUint16(o + 28, true), s = o + 30 + a + b;
      if (m !== 0) throw new Error('This ZIP was re-compressed. Open the WAV inside it instead.');
      out[dec.decode(u.subarray(o + 30, o + 30 + a))] = u.subarray(s, s + n); o = s + n;
    }
    return out;
  }
  function parseIntervals(text) { // one RR per line/comma, ms or s; takes the last number on each line
    const v = [];
    for (const line of String(text).split(/[\n\r;]+/)) {
      const nums = (line.match(/\d+(?:\.\d+)?/g) || []).map(Number), multi = nums.length > 3 && nums.every(x => (x > 250 && x < 2500) || (x > 0.25 && x < 2.5));
      for (const x of multi ? nums : nums.slice(-1)) { const ms = x < 5 ? x * 1000 : x; if (ms >= 250 && ms <= 2500) v.push(ms); }
    }
    return v;
  }
  return { wavEncode, wavDecode, zip, unzip, crc32, parseIntervals };
});
