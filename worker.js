/* Runs the analysis off the main thread so audio capture is never disturbed. */
importScripts('echo-core.js?v=0.6.1');
onmessage = e => {
  const { id, audio, probe, options, quick } = e.data;
  try { postMessage({ id, res: quick ? EchoCore.quickCheck(audio, EchoCore.makeProbe(probe)) : EchoCore.analyze(audio, EchoCore.makeProbe(probe), options) }); }
  catch (err) { postMessage({ id, error: String(err && err.message || err) }); }
};
