/* Passes raw microphone samples to the page in 2048-sample blocks. */
class EchoRecorder extends AudioWorkletProcessor {
  constructor() { super(); this.buf = new Float32Array(2048); this.n = 0; }
  process(inputs) {
    const ch = inputs[0] && inputs[0][0];
    const len = ch ? ch.length : 128;
    for (let i = 0; i < len; i++) { this.buf[this.n++] = ch ? ch[i] : 0; if (this.n === 2048) { this.port.postMessage(this.buf, [this.buf.buffer]); this.buf = new Float32Array(2048); this.n = 0; } }
    return true;
  }
}
registerProcessor('echo-recorder', EchoRecorder);
