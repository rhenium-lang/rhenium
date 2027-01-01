/* Rhenium playground — prover sandbox Worker.
 *
 * Hosts wasm/rhenium_sandbox.{js,wasm}: the Rhenium frontend, the self-hosted SMT prover, the
 * formatter, the LSP session and the source-bound certificate replay. It never loads the
 * isolated kernel; that lives in kernel-worker.js with its own Wasm instance and memory.
 *
 * Protocol (main -> worker): { id, op, ...payload }
 *          (worker -> main): { type: 'ready', initMs, abi, resources }
 *                            { type: 'fatal', error }
 *                            { id, ok: true, ms, ...result } | { id, ok: false, error, fatal }
 */
'use strict';

const SLOT_JSON = 0;
const SLOT_TEXT = 1;
const SLOT_BINARY = 2;
const SLOT_EXPLAIN_TEXT = 3;
const ABI_VERSION = 1;

let mod = null;
let aborted = null;
let useBigInt = false; // flipped once if this build's exports want BigInt (i64) arguments
const encoder = new TextEncoder();
const decoder = new TextDecoder('utf-8');

function describe(err) {
  if (err && typeof err === 'object' && 'message' in err) return String(err.name || 'Error') + ': ' + String(err.message);
  return String(err);
}

/** Call an export with numeric arguments, tolerating builds whose size_t arguments are BigInt. */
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
      // A BigInt conversion TypeError is raised before any Wasm code runs, so a retry is safe.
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

/** Copy the request bytes into the module's input buffer. */
function writeInput(chunks) {
  let total = 0;
  for (const c of chunks) total += c.length;
  const ptr = call('rh1_input', total) >>> 0;
  if (total > 0 && ptr === 0) throw new Error('rh1_input(' + total + ') returned a null buffer');
  const h = heap(); // re-read AFTER rh1_input: memory may have grown and detached the old view
  if (ptr + total > h.length) throw new Error('rh1_input returned an out-of-range buffer');
  let at = ptr;
  for (const c of chunks) {
    h.set(c, at);
    at += c.length;
  }
  return total;
}

function outBytes(slot) {
  const off = call('rh1_output_offset', slot) >>> 0;
  const len = call('rh1_output_size', slot) >>> 0;
  if (len === 0) return new Uint8Array(0);
  const h = heap();
  if (off + len > h.length) throw new Error('output slot ' + slot + ' is out of range');
  return h.slice(off, off + len); // copy out: the next call reuses the buffer
}

function outText(slot) {
  return decoder.decode(outBytes(slot));
}

function toBytes(v) {
  if (v instanceof Uint8Array) return v;
  if (v instanceof ArrayBuffer) return new Uint8Array(v);
  throw new Error('expected binary payload');
}

const ops = {
  check(msg) {
    writeInput([encoder.encode(String(msg.source))]);
    const rc = call('rh1_check', msg.flags >>> 0, msg.rlimit >>> 0) | 0;
    const cert = outBytes(SLOT_BINARY);
    return {
      result: {
        rc,
        json: outText(SLOT_JSON),
        ir: outText(SLOT_TEXT),
        cert: cert.buffer,
        explainText: outText(SLOT_EXPLAIN_TEXT),
      },
      transfer: [cert.buffer],
    };
  },

  format(msg) {
    writeInput([encoder.encode(String(msg.source))]);
    const rc = call('rh1_format', msg.width >>> 0) | 0;
    return { result: { rc, json: outText(SLOT_JSON), text: outText(SLOT_TEXT) } };
  },

  /** Run a batch of JSON-RPC messages (no Content-Length framing); returns every outgoing message. */
  lsp(msg) {
    const out = [];
    for (const m of msg.messages) {
      writeInput([encoder.encode(JSON.stringify(m))]);
      const rc = call('rh1_lsp') | 0;
      const text = outText(SLOT_JSON);
      if (rc < 0) throw new Error('rh1_lsp failed with ' + rc);
      if (!text) continue;
      const parsed = JSON.parse(text);
      if (Array.isArray(parsed)) out.push(...parsed);
      else if (parsed) out.push(parsed);
    }
    return { result: { out } };
  },

  lspReset() {
    call('rh1_lsp_reset');
    return { result: {} };
  },

  replay(msg) {
    const src = encoder.encode(String(msg.source));
    const cert = toBytes(msg.cert);
    writeInput([src, cert]);
    const rc = call('rh1_replay', src.length, msg.flags >>> 0) | 0;
    return { result: { rc, json: outText(SLOT_JSON) } };
  },

  tamper(msg) {
    writeInput([toBytes(msg.cert)]);
    const rc = call('rh1_tamper_witness_resign') | 0;
    const cert = outBytes(SLOT_BINARY);
    return { result: { rc, json: outText(SLOT_JSON), cert: cert.buffer }, transfer: [cert.buffer] };
  },
};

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
    self.postMessage({ id, ok: false, fatal: true, error: aborted ? 'Wasm aborted: ' + aborted : 'sandbox not initialised' });
    return;
  }
  const op = ops[msg.op];
  if (!op) {
    self.postMessage({ id, ok: false, fatal: false, error: 'unknown op ' + msg.op });
    return;
  }
  const t0 = performance.now();
  try {
    const { result, transfer } = op(msg);
    result.id = id;
    result.ok = true;
    result.ms = performance.now() - t0;
    self.postMessage(result, transfer || []);
  } catch (err) {
    // A trap, OOM or abort leaves the instance in an unknown state: tell the page to replace us.
    self.postMessage({ id, ok: false, fatal: true, error: describe(err) });
  }
};

(async () => {
  const t0 = performance.now();
  try {
    importScripts('./wasm/rhenium_sandbox.js');
    if (typeof createRheniumSandbox !== 'function') throw new Error('createRheniumSandbox is not defined by wasm/rhenium_sandbox.js');
    const instance = await createRheniumSandbox({
      locateFile: (p) => './wasm/' + p,
      print: () => {},
      printErr: () => {},
      onAbort: (what) => { aborted = String(what); },
    });
    mod = instance;
    const abi = call('rh1_abi_version');
    if (abi !== ABI_VERSION) {
      mod = null;
      throw new Error('sandbox ABI ' + abi + ' != expected ' + ABI_VERSION);
    }
    self.postMessage({ type: 'ready', initMs: performance.now() - t0, abi, resources: resourceSizes() });
  } catch (err) {
    mod = null;
    self.postMessage({ type: 'fatal', error: describe(err) });
  }
})();
