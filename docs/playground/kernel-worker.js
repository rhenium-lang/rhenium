/* Rhenium playground — isolated proof-kernel Worker (the trusted computing base).
 *
 * Hosts wasm/rhenium_kernel.{js,wasm} ONLY. This Worker has its own Wasm instance and its own
 * linear memory; it shares nothing with the prover in sandbox-worker.js. Certificates arrive as
 * structured-clone copies of raw bytes and leave as a JSON verdict. No SharedArrayBuffer, no
 * MessageChannel to the other Worker, no source text.
 *
 * Protocol (main -> worker): { id, op: 'verify', cert: ArrayBuffer|Uint8Array, flags }
 *          (worker -> main): { type: 'ready', initMs, abi, resources }
 *                            { type: 'fatal', error }
 *                            { id, ok: true, ms, rc, json } | { id, ok: false, error, fatal }
 */
'use strict';

const ABI_VERSION = 1;

let mod = null;
let aborted = null;
let useBigInt = false;
const decoder = new TextDecoder('utf-8');

function describe(err) {
  if (err && typeof err === 'object' && 'message' in err) return String(err.name || 'Error') + ': ' + String(err.message);
  return String(err);
}

function call(name, ...args) {
  const fn = mod['_' + name];
  if (typeof fn !== 'function') throw new Error('missing Wasm export _' + name);
  let out;
  if (useBigInt) {
    out = fn(...args.map((a) => BigInt(a)));
  } else {
    try {
      out = fn(...args);
    } catch (err) {
      if (!(err instanceof TypeError) || !/bigint/i.test(String(err.message))) throw err;
      useBigInt = true;
      out = fn(...args.map((a) => BigInt(a)));
    }
  }
  return Number(out);
}

function heap() {
  const h = mod.HEAPU8;
  if (!h) throw new Error('Wasm module does not export HEAPU8');
  return h;
}

function verify(msg) {
  let cert = msg.cert;
  if (cert instanceof ArrayBuffer) cert = new Uint8Array(cert);
  if (!(cert instanceof Uint8Array)) throw new Error('expected certificate bytes');

  const ptr = call('rhk_input', cert.length) >>> 0;
  if (cert.length > 0 && ptr === 0) throw new Error('rhk_input(' + cert.length + ') returned a null buffer');
  const h = heap(); // re-read after rhk_input: memory may have grown
  if (ptr + cert.length > h.length) throw new Error('rhk_input returned an out-of-range buffer');
  h.set(cert, ptr);

  const rc = call('rhk_verify', msg.flags >>> 0) | 0;

  const off = call('rhk_output_offset') >>> 0;
  const len = call('rhk_output_size') >>> 0;
  const out = heap();
  if (off + len > out.length) throw new Error('kernel output is out of range');
  return { rc, json: decoder.decode(out.slice(off, off + len)) };
}

function resourceSizes() {
  try {
    return performance.getEntriesByType('resource').map((e) => ({
      name: e.name,
      transferSize: e.transferSize || 0,
      encodedBodySize: e.encodedBodySize || 0,
      decodedBodySize: e.decodedBodySize || 0,
    }));
  } catch (_) {
    return [];
  }
}

self.onmessage = (ev) => {
  const msg = ev.data || {};
  const id = msg.id;
  if (!mod || aborted) {
    self.postMessage({ id, ok: false, fatal: true, error: aborted ? 'Wasm aborted: ' + aborted : 'kernel not initialised' });
    return;
  }
  if (msg.op !== 'verify') {
    self.postMessage({ id, ok: false, fatal: false, error: 'unknown op ' + msg.op });
    return;
  }
  const t0 = performance.now();
  try {
    const result = verify(msg);
    result.id = id;
    result.ok = true;
    result.ms = performance.now() - t0;
    self.postMessage(result);
  } catch (err) {
    self.postMessage({ id, ok: false, fatal: true, error: describe(err) });
  }
};

(async () => {
  const t0 = performance.now();
  try {
    importScripts('./wasm/rhenium_kernel.js');
    if (typeof createRheniumKernel !== 'function') throw new Error('createRheniumKernel is not defined by wasm/rhenium_kernel.js');
    const instance = await createRheniumKernel({
      locateFile: (p) => './wasm/' + p,
      print: () => {},
      printErr: () => {},
      onAbort: (what) => { aborted = String(what); },
    });
    mod = instance;
    const abi = call('rhk_abi_version');
    if (abi !== ABI_VERSION) {
      mod = null;
      throw new Error('kernel ABI ' + abi + ' != expected ' + ABI_VERSION);
    }
    self.postMessage({ type: 'ready', initMs: performance.now() - t0, abi, resources: resourceSizes() });
  } catch (err) {
    mod = null;
    self.postMessage({ type: 'fatal', error: describe(err) });
  }
})();
