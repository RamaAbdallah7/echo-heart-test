/* Runs the analysis off the main thread so audio capture is never disturbed. */
importScripts('echo-core.js?v=0.5.2');
onmessage = e => {
  const { id, audio, probe, options } = e.data;
  try { postMessage({ id, res: EchoCore.analyze(audio, EchoCore.makeProbe(probe), options) }); }
  catch (err) { postMessage({ id, error: String(err && err.message || err) }); }
};
