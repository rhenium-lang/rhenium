/* Rhenium Playground — main-thread controller (vanilla ES2020, no dependencies, no network
 * requests beyond this site).
 *
 * Two classic Workers, two Wasm instances:
 *   sandbox-worker.js  -> wasm/rhenium_sandbox  frontend + self-hosted SMT + fmt + LSP + replay
 *   kernel-worker.js   -> wasm/rhenium_kernel   isolated proof kernel (TCB), zero shared memory
 *
 * Rule of the house: fail closed. A verdict is only ever shown as PROVED when the sandbox
 * returned exit 0 AND its JSON says ok + proved + kernel_verified. Anything else — a trap, a
 * timeout, unparsable output — is an ERROR, never a pass.
 */
(() => {
  'use strict';

  // ───────────────────────────── constants ─────────────────────────────

  const RH_STRICT = 1; // kernel-only elementary witnesses are always enforced
  const RH_EXPLAIN = 2;
  const RH_IR = 4;
  const RH_CERT = 8;
  const SMT_RLIMIT = 250000;
  const DEBOUNCE_MS = 260;
  const CALL_TIMEOUT_MS = 15000;
  const INIT_TIMEOUT_MS = 60000;
  const FORMAT_WIDTH = 120; // rhenium-fmt default line length
  const HEX_MAX_BYTES = 32768;
  const DEFAULT_FILE = 'playground.rhn';
  const DOC_URI = 'file:///playground.rhn';
  const INDENT = '    ';

  const ARTIFACTS = {
    sandbox: ['rhenium_sandbox.wasm', 'rhenium_sandbox.js'],
    kernel: ['rhenium_kernel.wasm', 'rhenium_kernel.js'],
  };

  // ───────────────────────────── presets ─────────────────────────────
  // P0 parity: read_be32 (x1_0 / x1_2) and secret_mac (x2_early / x2_ct) match
  // docs/landing/snippets.jsonl verbatim; gcd matches examples/gcd.rhn verbatim so
  // the browser reproduces FIG. 03's 190-byte gcd.rhcert byte-for-byte.

  const PRESETS = [
    {
      id: 'read_be32',
      file: 'frame.rhn',
      buggy: [
        'module net.frame;',
        '',
        'pub u32 read_be32(const u8[] pkt, usize off)',
        'requires off + 4 <= pkt.len',
        '{',
        '    u32 b0 = u32(pkt[off]);',
        '    u32 b1 = u32(pkt[off + 1]);',
        '    u32 b2 = u32(pkt[off + 2]);',
        '    u32 b3 = u32(pkt[off + 3]);',
        '    return (b0 << 24) | (b1 << 16) | (b2 << 8) | b3;',
        '}',
        '',
      ].join('\n'),
      fixed: [
        'module net.frame;',
        '',
        'pub u32 read_be32(const u8[] pkt, usize off)',
        'requires pkt.len >= 4',
        'requires off <= pkt.len - 4',
        '{',
        '    u32 b0 = u32(pkt[off]);',
        '    u32 b1 = u32(pkt[off + 1]);',
        '    u32 b2 = u32(pkt[off + 2]);',
        '    u32 b3 = u32(pkt[off + 3]);',
        '    return (b0 << 24) | (b1 << 16) | (b2 << 8) | b3;',
        '}',
        '',
      ].join('\n'),
      buggyNote: 'The bounds check itself can overflow: <code>off + 4</code> wraps for a huge <code>off</code>, so the contract admits out-of-bounds reads. The prover finds the exact wrapping value at <code>frame.rhn:4:10</code>.',
      fixedNote: 'Fixed: <code>requires pkt.len &gt;= 4</code> and <code>requires off &lt;= pkt.len - 4</code> cannot wrap. Every index and shift is discharged.',
    },
    {
      id: 'secret_mac',
      file: 'mac.rhn',
      buggy: [
        'module crypto.mac;',
        '',
        'pub u8 tag_equal(',
        '    const secret u8[] a,',
        '    const secret u8[] b)',
        'requires a.len == 16 && b.len == 16',
        '{',
        '    for (usize i = 0; i < 16; i++)',
        '    decreases 16 - i {',
        '        if (a[i] != b[i]) { return 0; }',
        '    }',
        '    return 1;',
        '}',
        '',
      ].join('\n'),
      fixed: [
        'module crypto.mac;',
        '',
        'pub u8 tag_equal(',
        '    const secret u8[] a,',
        '    const secret u8[] b)',
        'requires a.len == 16 && b.len == 16',
        '{',
        '    secret u8 diff = 0;',
        '    for (usize i = 0; i < 16; i++)',
        '    decreases 16 - i {',
        '        diff |= a[i] ^ b[i];',
        '    }',
        '    secret u8 eq = ct_select(diff == 0, 1, 0);',
        '    return declassify(eq);',
        '}',
        '',
      ].join('\n'),
      buggyNote: 'An early-exit compare branches on <code>secret</code> bytes at <code>mac.rhn:10:13</code>, so its running time leaks how many tag bytes matched. The type checker refuses the branch before any proof runs.',
      fixedNote: 'Fixed: accumulate the difference without branching, select with <code>ct_select</code>, and release one bit with an explicit <code>declassify</code>.',
    },
    {
      id: 'binary_search',
      file: 'binary_search.rhn',
      buggy: null,
      source: [
        'module examples.binary_search;',
        'isize binary_search(const u8[] values, u8 needle)',
        'requires values.len <= usize(isize.max)',
        'ensures result >= -1',
        'ensures result < isize(values.len)',
        'ensures result < 0 || values[usize(result)] == needle',
        'reads values',
        '{',
        '    usize first = 0;',
        '    usize last = values.len;',
        '    while (first < last)',
        '    invariant first <= last && last <= values.len',
        '    decreases last - first {',
        '        const usize middle = first + (last - first) / 2;',
        '        const u8 candidate = values[middle];',
        '        if (candidate == needle) {',
        '            return isize(middle);',
        '        }',
        '        if (candidate < needle) {',
        '            first = middle + 1;',
        '        } else {',
        '            last = middle;',
        '        }',
        '    }',
        '    return -1;',
        '}',
        '',
        'const u8[8] sorted = b"\\x03\\x08\\x0d\\x15\\x22\\x37\\x59\\x90";',
        'i32 main() {',
        '    const isize index = binary_search(sorted, 0x22);',
        '    assert index >= -1 && index < 8;',
        '    if (index >= 0) {',
        '        assert sorted[usize(index)] == 0x22;',
        '    }',
        '    return index == 4 ? 4 : 1;',
        '}',
        '',
      ].join('\n'),
      note: 'Postconditions and termination: the loop invariant keeps both cursors in bounds, <code>decreases last - first</code> proves the loop ends, and three <code>ensures</code> clauses bind the result. Try weakening the invariant.',
    },
    {
      id: 'gcd',
      file: 'gcd.rhn',
      buggy: null,
      source: [
        '//! Euclidean greatest common divisor demonstrating checked remainder and mutable locals.',
        '// SPDX-License-Identifier: Apache-2.0 OR MIT',
        'module examples.gcd;',
        '/// Computes the greatest common divisor of `first` and `second`.',
        '/// The loop condition `right != 0` statically discharges the division-by-zero obligation.',
        'u64 gcd(u64 first, u64 second) {',
        '    u64 left = first;',
        '    u64 right = second;',
        '    while (right != 0) {',
        '        const u64 remainder = left % right;',
        '        left = right;',
        '        right = remainder;',
        '    }',
        '    return left;',
        '}',
        '',
        'i32 main() {',
        '    if (gcd(48, 18) != 6) {',
        '        return 1;',
        '    }',
        '    if (gcd(17, 0) != 17) {',
        '        return 2;',
        '    }',
        '    if (gcd(0, 0) != 0) {',
        '        return 3;',
        '    }',
        '    if (gcd(1071, 462) != 21) {',
        '        return 4;',
        '    }',
        '    return 0;',
        '}',
        '',
      ].join('\n'),
      note: 'Exact <code>examples/gcd.rhn</code>: the loop guard <code>right != 0</code> discharges the division-by-zero obligation and reproduces FIG. 03\'s 190-byte <code>gcd.rhcert</code> byte-for-byte. Change the guard to <code>left != 0</code> to break it.',
    },
    {
      id: 'adler32',
      file: 'adler32.rhn',
      buggy: null,
      source: [
        'module checksum.adler32;',
        '',
        'const u32 MOD_ADLER = 65521;',
        '',
        'pub u32 adler32(const u8[] data)',
        '{',
        '    u32 a = 1;',
        '    u32 b = 0;',
        '    for (usize i = 0; i < data.len; i++)',
        '    invariant i <= data.len',
        '    invariant a < MOD_ADLER',
        '    invariant b < MOD_ADLER',
        '    decreases data.len - i {',
        '        a = (a + u32(data[i])) % MOD_ADLER;',
        '        b = (b + a) % MOD_ADLER;',
        '    }',
        '    return (b << 16) | a;',
        '}',
        '',
      ].join('\n'),
      note: 'Bounds and overflow in a rolling hash: the two <code>&lt; MOD_ADLER</code> invariants let the prover show that neither sum nor the final <code>b &lt;&lt; 16</code> can overflow a <code>u32</code>. Delete one to see which obligation it carried.',
    },
  ];
  for (const p of PRESETS) {
    if (!p.source) p.source = p.buggy;
  }

  const VALID_TABS = new Set(['proof', 'cert', 'ir']);
  const PRESET_ALIASES = { tag_equal: 'secret_mac' };

  // ───────────────────────────── small helpers ─────────────────────────────

  const $ = (sel, root = document) => root.querySelector(sel);
  const $$ = (sel, root = document) => Array.from(root.querySelectorAll(sel));
  const ESC = { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' };
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ESC[c]);
  const norm = (s) => String(s).replace(/\r\n?/g, '\n').replace(/\s+$/, '');
  const num = (v) => (typeof v === 'number' && isFinite(v) ? v : 0);
  const fmtInt = (n) => Math.round(num(n)).toLocaleString('en-US');
  const errText = (e) => (e && e.message ? e.message : String(e));

  function fmtMs(ms) {
    if (typeof ms !== 'number' || !isFinite(ms)) return '—';
    if (ms < 10) return ms.toFixed(2) + ' ms';
    if (ms < 100) return ms.toFixed(1) + ' ms';
    return Math.round(ms).toLocaleString('en-US') + ' ms';
  }

  function fmtBytes(n) {
    if (n < 1024) return n + ' B';
    if (n < 1024 * 1024) return (n / 1024).toFixed(n < 10240 ? 2 : 1) + ' KiB';
    return (n / (1024 * 1024)).toFixed(2) + ' MiB';
  }

  function hex(bytes) {
    let s = '';
    for (let i = 0; i < bytes.length; i++) s += (bytes[i] < 16 ? '0' : '') + bytes[i].toString(16);
    return s;
  }

  function shortHash(h) {
    return typeof h === 'string' && h.length > 20 ? h.slice(0, 16) + '…' : String(h || '—');
  }

  function parseJson(text, what) {
    try {
      const v = JSON.parse(text);
      if (v === null || typeof v !== 'object') throw new Error('not an object');
      return v;
    } catch (e) {
      throw new Error(what + ' returned unparsable JSON (' + errText(e) + ')');
    }
  }

  function debounce(fn, ms) {
    let t = 0;
    const d = (...args) => {
      clearTimeout(t);
      t = setTimeout(() => fn(...args), ms);
    };
    d.cancel = () => clearTimeout(t);
    return d;
  }

  function bump(el) {
    el.classList.remove('hit');
    void el.offsetWidth;
    el.classList.add('hit');
  }

  // ───────────────────────────── worker RPC ─────────────────────────────

  class RpcWorker {
    constructor(name, url, hooks) {
      this.name = name;
      this.url = url;
      this.hooks = hooks;
      this.pending = new Map();
      this.nextId = 1;
      this.queue = Promise.resolve();
      this.generation = 0;
      this.everReady = false;
      this.info = null;
      this.error = null;
      this.spawn();
    }

    spawn() {
      const gen = ++this.generation;
      this.state = this.everReady ? 'restarting' : 'booting';
      this.error = null;
      this.ready = new Promise((resolve, reject) => {
        this.resolveReady = resolve;
        this.rejectReady = reject;
      });
      this.ready.catch(() => {});
      let w;
      try {
        w = new Worker(this.url);
      } catch (e) {
        this.worker = null;
        this.failInit(errText(e));
        return;
      }
      this.worker = w;
      this.initTimer = setTimeout(() => {
        if (gen === this.generation && this.state !== 'ready') this.failInit('initialisation exceeded ' + INIT_TIMEOUT_MS / 1000 + ' s');
      }, INIT_TIMEOUT_MS);
      w.onmessage = (ev) => {
        if (gen === this.generation) this.onMessage(ev.data || {});
      };
      w.onerror = (ev) => {
        if (ev && ev.preventDefault) ev.preventDefault();
        if (gen === this.generation) this.onCrash((ev && ev.message) || 'uncaught worker error');
      };
      w.onmessageerror = () => {
        if (gen === this.generation) this.onCrash('undeliverable worker message');
      };
      this.hooks.onState(this);
    }

    onMessage(m) {
      if (m.type === 'ready') {
        clearTimeout(this.initTimer);
        this.state = 'ready';
        this.everReady = true;
        this.info = m;
        this.resolveReady(m);
        this.hooks.onState(this);
        this.hooks.onReady(this, m);
        return;
      }
      if (m.type === 'fatal') {
        this.failInit(m.error || 'initialisation failed');
        return;
      }
      const p = this.pending.get(m.id);
      if (!p) return;
      this.pending.delete(m.id);
      clearTimeout(p.timer);
      if (m.ok) {
        p.resolve(m);
        return;
      }
      p.reject(new Error(m.error || 'worker call failed'));
      if (m.fatal) this.restart(m.error || 'Wasm trap');
    }

    kill() {
      clearTimeout(this.initTimer);
      if (this.worker) {
        this.worker.onmessage = null;
        this.worker.onerror = null;
        this.worker.onmessageerror = null;
        try {
          this.worker.terminate();
        } catch (_) { /* already gone */ }
        this.worker = null;
      }
    }

    rejectAll(err) {
      for (const p of this.pending.values()) {
        clearTimeout(p.timer);
        p.reject(err);
      }
      this.pending.clear();
    }

    failInit(message) {
      this.kill();
      this.state = 'failed';
      this.error = message;
      const err = new Error(this.name + ' Wasm unavailable: ' + message);
      this.rejectReady(err);
      this.rejectAll(err);
      this.hooks.onState(this);
    }

    onCrash(message) {
      if (this.state === 'ready') this.restart(message);
      else this.failInit(message);
    }

    restart(reason) {
      this.kill();
      this.rejectAll(new Error(this.name + ' worker restarted: ' + reason));
      this.spawn();
    }

    retry() {
      if (this.state === 'failed') this.spawn();
    }

    call(op, payload, transfer) {
      const run = async () => {
        await this.ready;
        return new Promise((resolve, reject) => {
          const id = this.nextId++;
          const timer = setTimeout(() => {
            if (!this.pending.has(id)) return;
            this.pending.delete(id);
            const secs = CALL_TIMEOUT_MS / 1000;
            reject(new Error(this.name + ' worker exceeded ' + secs + ' s on `' + op + '`; terminated and restarted'));
            this.restart('`' + op + '` exceeded ' + secs + ' s');
          }, CALL_TIMEOUT_MS);
          this.pending.set(id, { resolve, reject, timer });
          try {
            this.worker.postMessage(Object.assign({ id, op }, payload), transfer || []);
          } catch (e) {
            clearTimeout(timer);
            this.pending.delete(id);
            reject(e);
          }
        });
      };
      const p = this.queue.then(run, run);
      this.queue = p.catch(() => {});
      return p;
    }
  }

  // ───────────────────────────── DOM handles ─────────────────────────────

  const dom = {
    input: $('#editor-input'),
    code: $('#editor-code'),
    highlight: $('#editor-highlight'),
    gutter: $('#editor-gutter'),
    pop: $('#lsp-hover-pop'),
    fileName: $('#file-name'),
    cursorPos: $('#cursor-pos'),
    lspBar: $('#lsp-hover-bar'),
    lspPos: $('#lsp-hover-pos'),
    lspText: $('#lsp-hover-text'),
    formatStatus: $('#format-status'),
    presetNote: $('#preset-note'),
    applyFix: $('[data-apply-fix]'),
    restoreBug: $('[data-restore-bug]'),
    btnFormat: $('[data-btn-format]'),
    btnCheck: $('[data-btn-check]'),
    ready: $('#wasm-ready'),
    readyText: $('#wasm-ready-text'),
    tabsBar: $('#instrument-tabs'),
    stamp: $('[data-status-stamp]'),
    statusLine: $('#status-line'),
    retry: $('[data-retry-wasm]'),
    diagPanel: $('#diagnostics-panel'),
    diagCount: $('#diag-count'),
    explainPanel: $('#explain-panel'),
    explainCount: $('#explain-count'),
    explainText: $('#explain-text'),
    reproProof: $('#repro-proof'),
    reproCert: $('#repro-cert'),
    certVerdict: $('[data-cert-verdict]'),
    certLine: $('#cert-line'),
    certStale: $('#cert-stale'),
    gates: $('#gates'),
    tamperState: $('#tamper-state'),
    tamperNote: $('#tamper-note'),
    tamperReset: $('[data-tamper-reset]'),
    tamperByte: $('[data-tamper-byte]'),
    tamperMath: $('[data-tamper-math]'),
    replaySource: $('[data-replay-source]'),
    certBytes: $('#cert-bytes'),
    certSha: $('#cert-sha'),
    certIrHash: $('#cert-irhash'),
    certIssued: $('#cert-issued'),
    certHex: $('#cert-hex'),
    certHexNote: $('#cert-hex-note'),
    certDownload: $('[data-cert-download]'),
    certAdopt: $('[data-cert-adopt]'),
    irOutput: $('#ir-output'),
    irCounts: $('#ir-counts'),
    irCopy: $('[data-ir-copy]'),
    irCopyStatus: $('#ir-copy-status'),
    tm: {
      initSandbox: $('#tm-init-sandbox'),
      initKernel: $('#tm-init-kernel'),
      check: $('#tm-check'),
      smt: $('#tm-smt'),
      sizeSandbox: $('#tm-size-sandbox'),
      sizeKernel: $('#tm-size-kernel'),
    },
  };

  const state = {
    presetId: PRESETS[0].id,
    activeTab: 'proof',
    docVersion: 0,
    checkSeq: 0,
    checkCount: 0,
    checkBusy: false,
    checkQueued: null,
    checked: null,
    diags: [],
    diagsLive: false,
    lspGen: -1,
    lspText: null,
    lspVersion: 0,
    lspId: 0,
    lspChain: Promise.resolve(),
    hoverCache: new Map(),
    hoverSeq: 0,
    popKey: null,
    tabEscape: false,
    cert: null,
    lastCertVerdict: null, // { state, text, line } when not stale
    gateSeq: 0,
    gateRuns: 0,
    irText: '',
    sizes: {},
    metrics: { charW: 8.1, lineH: 21, padX: 14, padY: 12 },
  };

  // ───────────────────────────── URL contract ─────────────────────────────

  const presetById = (id) => PRESETS.find((p) => p.id === id) || PRESETS[0];
  const activeFile = () => presetById(state.presetId).file || DEFAULT_FILE;

  function parseInitialUrl() {
    let params;
    try {
      params = new URLSearchParams(window.location.search);
    } catch (_) {
      return { presetId: PRESETS[0].id, variant: null, tab: 'proof', explicitTab: false };
    }
    const rawEx = (params.get('example') || '').trim().toLowerCase();
    const mappedEx = PRESET_ALIASES[rawEx] || rawEx;
    const preset = PRESETS.find((p) => p.id === mappedEx) || PRESETS[0];

    const rawState = (params.get('state') || '').trim().toLowerCase();
    let variant = null;
    if (preset.buggy && preset.fixed) {
      if (rawState === 'fixed') variant = 'fixed';
      else if (rawState === 'buggy') variant = 'buggy';
    }

    const rawTab = (params.get('tab') || '').trim().toLowerCase();
    const explicitTab = VALID_TABS.has(rawTab);
    const tab = explicitTab ? rawTab : 'proof';

    return { presetId: preset.id, variant, tab, explicitTab };
  }

  function syncUrl() {
    if (!window.history || typeof window.history.replaceState !== 'function') return;
    const p = presetById(state.presetId);
    const cur = norm(dom.input.value);
    const qs = new URLSearchParams();
    if (p.id !== PRESETS[0].id) qs.set('example', p.id);
    if (p.buggy && p.fixed && cur === norm(p.fixed)) qs.set('state', 'fixed');
    if (state.activeTab !== 'proof') qs.set('tab', state.activeTab);
    const search = qs.toString();
    const next = window.location.pathname + (search ? '?' + search : '') + window.location.hash;
    const curr = window.location.pathname + window.location.search + window.location.hash;
    if (next !== curr) {
      try {
        window.history.replaceState(null, '', next);
      } catch (_) { /* file:// or restricted origin */ }
    }
  }

  // ───────────────────────────── highlighter ─────────────────────────────

  const KEYWORDS = new Set(('module import pub export extern inline const static out noalias secret wrapping ' +
    'return if else for while break continue struct enum assert true false result c').split(' '));
  const SPEC_WORDS = new Set(['requires', 'ensures', 'invariant', 'decreases', 'reads', 'writes', 'modifies']);
  const TYPE_RE = /^(?:[ui](?:8|16|32|64|128|size)(?:x\d+)?|f(?:32|64)(?:x\d+)?|bool|void|char|str)$/;
  const TOKEN_RE = /(\/\/[^\n]*|\/\*[\s\S]*?(?:\*\/|$))|(b?"(?:[^"\\\n]|\\.)*"?|'(?:[^'\\\n]|\\.)')|(\b0[xX][0-9a-fA-F_]+[a-zA-Z0-9_]*|\b0[bB][01_]+[a-zA-Z0-9_]*|\b\d[\d_]*(?:\.\d[\d_]*)?(?:[eE][+-]?\d+)?[a-zA-Z0-9_]*)|([A-Za-z_][A-Za-z0-9_]*)/g;
  const WORD_RE = /[A-Za-z_][A-Za-z0-9_]*/g;

  function tokenize(text) {
    const out = [];
    TOKEN_RE.lastIndex = 0;
    let m;
    while ((m = TOKEN_RE.exec(text)) !== null) {
      if (m[0].length === 0) {
        TOKEN_RE.lastIndex++;
        continue;
      }
      let c = '';
      if (m[1] !== undefined) c = 'tk-com';
      else if (m[2] !== undefined) c = 'tk-str';
      else if (m[3] !== undefined) c = 'tk-num';
      else {
        const w = m[4];
        if (SPEC_WORDS.has(w)) c = 'tk-spec';
        else if (TYPE_RE.test(w)) c = 'tk-type';
        else if (KEYWORDS.has(w) && !(w === 'c' && !/export\s+$/.test(text.slice(Math.max(0, m.index - 12), m.index)))) c = 'tk-kw';
        else if (text.charCodeAt(m.index + w.length) === 40) c = 'tk-fn';
      }
      if (c) out.push({ s: m.index, e: m.index + m[0].length, c });
    }
    return out;
  }

  function highlightHtml(text, ranges) {
    const toks = tokenize(text);
    let html = '';
    let pos = 0;
    let ri = 0;
    let open = false;
    const emit = (s, e, c) => {
      if (e <= s) return;
      const t = esc(text.slice(s, e));
      html += c ? '<span class="' + c + '">' + t + '</span>' : t;
    };
    const span = (s, e, c) => {
      while (s < e) {
        const r = ranges[ri];
        if (!r) {
          emit(s, e, c);
          return;
        }
        if (!open) {
          if (r.s >= e) {
            emit(s, e, c);
            return;
          }
          if (r.s > s) {
            emit(s, r.s, c);
            s = r.s;
          }
          html += '<span data-diag-squiggle="' + esc(r.sev) + '" data-diag-index="' + r.idx + '">';
          open = true;
        }
        const end = Math.min(e, r.e);
        emit(s, end, c);
        s = end;
        if (s >= r.e) {
          html += '</span>';
          open = false;
          ri++;
        }
      }
    };
    for (const t of toks) {
      if (t.s > pos) span(pos, t.s, '');
      span(t.s, t.e, t.c);
      pos = t.e;
    }
    if (pos < text.length) span(pos, text.length, '');
    if (open) html += '</span>';
    return html;
  }

  // ───────────────────────────── text geometry ─────────────────────────────

  function lineStartsOf(text) {
    const starts = [0];
    for (let i = text.indexOf('\n'); i !== -1; i = text.indexOf('\n', i + 1)) starts.push(i + 1);
    return starts;
  }

  function lineOfOffset(starts, off) {
    let lo = 0;
    let hi = starts.length - 1;
    while (lo < hi) {
      const mid = (lo + hi + 1) >> 1;
      if (starts[mid] <= off) lo = mid;
      else hi = mid - 1;
    }
    return lo;
  }

  function lineText(text, starts, line) {
    const s = starts[line];
    const e = line + 1 < starts.length ? starts[line + 1] - 1 : text.length;
    return text.slice(s, e);
  }

  function compilerPosToOffset(text, starts, line1, col1) {
    const line = Math.max(1, line1 | 0) - 1;
    if (line >= starts.length) return text.length;
    const lt = lineText(text, starts, line);
    let bytes = 0;
    let i = 0;
    const want = Math.max(0, (col1 | 0) - 1);
    while (i < lt.length && bytes < want) {
      const cp = lt.codePointAt(i);
      bytes += cp < 0x80 ? 1 : cp < 0x800 ? 2 : cp < 0x10000 ? 3 : 4;
      i += cp > 0xffff ? 2 : 1;
    }
    return starts[line] + i;
  }

  function visualToIndex(lt, vcol) {
    let v = 0;
    for (let i = 0; i < lt.length; i++) {
      const w = lt[i] === '\t' ? 4 - (v % 4) : 1;
      if (vcol < v + w) return i;
      v += w;
    }
    return -1;
  }

  function indexToVisual(lt, idx) {
    let v = 0;
    for (let i = 0; i < idx && i < lt.length; i++) v += lt[i] === '\t' ? 4 - (v % 4) : 1;
    return v;
  }

  function wordAt(lt, idx) {
    if (idx < 0) return null;
    WORD_RE.lastIndex = 0;
    let m;
    while ((m = WORD_RE.exec(lt)) !== null) {
      if (m.index <= idx && idx < m.index + m[0].length) return { s: m.index, e: m.index + m[0].length, text: m[0] };
      if (m.index > idx) break;
    }
    return null;
  }

  // ───────────────────────────── editor ─────────────────────────────

  function measureEditor() {
    const cs = getComputedStyle(dom.input);
    const probe = document.createElement('span');
    probe.textContent = 'MMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMMM';
    probe.style.cssText = 'position:absolute;visibility:hidden;white-space:pre;letter-spacing:0';
    probe.style.fontFamily = cs.fontFamily;
    probe.style.fontSize = cs.fontSize;
    probe.style.fontWeight = cs.fontWeight;
    dom.code.appendChild(probe);
    const w = probe.getBoundingClientRect().width / 50;
    dom.code.removeChild(probe);
    const m = state.metrics;
    if (w > 0) m.charW = w;
    m.lineH = parseFloat(cs.lineHeight) || m.lineH;
    m.padX = parseFloat(cs.paddingLeft) || 0;
    m.padY = parseFloat(cs.paddingTop) || 0;
  }

  function syncScroll() {
    const st = dom.input.scrollTop;
    const sl = dom.input.scrollLeft;
    dom.highlight.style.transform = 'translate(' + -sl + 'px,' + -st + 'px)';
    dom.gutter.style.transform = 'translateY(' + -st + 'px)';
  }

  function squiggleRanges(text) {
    if (!state.diagsLive) return [];
    const out = [];
    let last = 0;
    state.diags.forEach((g, idx) => {
      if (g.noSpan) return;
      let s = Math.min(g.s, text.length);
      let e = Math.min(Math.max(g.e, s), text.length);
      if (e === s) {
        if (s < text.length && text[s] !== '\n') e = s + 1;
        else if (s > 0) s -= 1;
      }
      if (s < last) s = last;
      if (e <= s) return;
      out.push({ s, e, sev: g.d.severity || 'error', idx });
      last = e;
    });
    return out;
  }

  let gutterKey = '';
  function renderEditor() {
    const text = dom.input.value;
    dom.highlight.innerHTML = highlightHtml(text, squiggleRanges(text)) + ' ';

    const starts = lineStartsOf(text);
    const marks = new Map();
    if (state.diagsLive) {
      for (const g of state.diags) {
        if (g.noSpan) continue;
        const ln = lineOfOffset(starts, Math.min(g.s, text.length));
        const sev = g.d.severity === 'error' || !g.d.severity ? 'is-fault' : 'is-warn';
        if (marks.get(ln) !== 'is-fault') marks.set(ln, sev);
      }
    }
    const key = starts.length + '|' + Array.from(marks).join(';');
    if (key !== gutterKey) {
      gutterKey = key;
      let g = '';
      for (let i = 0; i < starts.length; i++) {
        const cls = marks.get(i);
        g += cls ? '<div class="' + cls + '">' + (i + 1) + '</div>' : '<div>' + (i + 1) + '</div>';
      }
      dom.gutter.innerHTML = g;
    }
    syncScroll();
  }

  function caretInfo() {
    const text = dom.input.value;
    const off = dom.input.selectionStart || 0;
    const starts = lineStartsOf(text);
    const line = lineOfOffset(starts, off);
    return { text, starts, off, line, character: off - starts[line] };
  }

  function insertText(str) {
    dom.input.focus();
    let ok = false;
    try {
      ok = document.execCommand('insertText', false, str);
    } catch (_) {
      ok = false;
    }
    if (!ok) {
      const s = dom.input.selectionStart;
      dom.input.setRangeText(str, s, dom.input.selectionEnd, 'end');
      dom.input.dispatchEvent(new Event('input', { bubbles: true }));
    }
  }

  function indentSelection(outdent) {
    const el = dom.input;
    const text = el.value;
    const s = el.selectionStart;
    const e = el.selectionEnd;
    if (!outdent && s === e) {
      const col = s - (text.lastIndexOf('\n', s - 1) + 1);
      insertText(' '.repeat(INDENT.length - (col % INDENT.length)));
      return;
    }
    const blockStart = text.lastIndexOf('\n', s - 1) + 1;
    let blockEnd = text.indexOf('\n', e > s && text[e - 1] === '\n' ? e - 1 : e);
    if (blockEnd === -1) blockEnd = text.length;
    const lines = text.slice(blockStart, blockEnd).split('\n');
    let firstDelta = 0;
    let total = 0;
    const next = lines.map((ln, i) => {
      let out;
      if (outdent) {
        const m = /^(?: {1,4}|\t)/.exec(ln);
        out = m ? ln.slice(m[0].length) : ln;
      } else {
        out = ln.length ? INDENT + ln : ln;
      }
      const d = out.length - ln.length;
      if (i === 0) firstDelta = d;
      total += d;
      return out;
    });
    if (total === 0) return;
    el.setSelectionRange(blockStart, blockEnd);
    insertText(next.join('\n'));
    el.setSelectionRange(Math.max(blockStart, s + firstDelta), Math.max(blockStart, e + total));
  }

  function onEditorKeydown(ev) {
    if (ev.key === 'Escape') {
      hidePop();
      state.tabEscape = true;
      return;
    }
    if (ev.key === 'Tab' && !ev.ctrlKey && !ev.metaKey && !ev.altKey) {
      if (state.tabEscape) {
        state.tabEscape = false;
        return;
      }
      ev.preventDefault();
      indentSelection(ev.shiftKey);
      return;
    }
    if (ev.key !== 'Shift') state.tabEscape = false;
    if (ev.key === 'Enter' && !ev.ctrlKey && !ev.metaKey && !ev.altKey && !ev.shiftKey && !ev.isComposing) {
      const el = dom.input;
      const text = el.value;
      const s = el.selectionStart;
      const ls = text.lastIndexOf('\n', s - 1) + 1;
      const before = text.slice(ls, s);
      let indent = /^[ \t]*/.exec(before)[0];
      if (/\{\s*$/.test(before)) indent += INDENT;
      ev.preventDefault();
      insertText('\n' + indent);
    }
  }

  function setSource(text, mode = 'explicit') {
    dom.input.value = text;
    dom.input.setSelectionRange(0, 0);
    dom.input.scrollTop = 0;
    dom.input.scrollLeft = 0;
    onEdited(mode);
  }

  function onEdited(mode) {
    state.docVersion++;
    state.diagsLive = false;
    state.hoverCache.clear();
    hidePop();
    renderEditor();
    updatePresetUi();
    updateCursorReadout();
    updateCertFreshness();
    if (mode === 'explicit') {
      syncUrl();
      scheduleCheck.cancel();
      requestCheck('explicit');
    } else {
      setStamp('checking', 'CHECKING...');
      scheduleCheck();
    }
    scheduleCaretHover();
  }

  function updateCursorReadout() {
    const c = caretInfo();
    dom.cursorPos.textContent = 'L' + (c.line + 1) + ':C' + (c.character + 1);
    const rows = dom.gutter.children;
    const prev = dom.gutter.querySelector('.is-cursor');
    if (prev) prev.classList.remove('is-cursor');
    if (rows[c.line]) rows[c.line].classList.add('is-cursor');
  }

  function jumpTo(offset) {
    const el = dom.input;
    const off = Math.max(0, Math.min(offset, el.value.length));
    el.focus();
    el.setSelectionRange(off, off);
    const starts = lineStartsOf(el.value);
    const line = lineOfOffset(starts, off);
    const m = state.metrics;
    const y = m.padY + line * m.lineH;
    if (y < el.scrollTop + m.lineH || y > el.scrollTop + el.clientHeight - 2 * m.lineH) {
      el.scrollTop = Math.max(0, y - el.clientHeight / 2);
    }
    const x = m.padX + indexToVisual(lineText(el.value, starts, line), off - starts[line]) * m.charW;
    if (x < el.scrollLeft || x > el.scrollLeft + el.clientWidth - 4 * m.charW) {
      el.scrollLeft = Math.max(0, x - el.clientWidth / 2);
    }
    syncScroll();
    updateCursorReadout();
    scheduleCaretHover();
  }

  // ───────────────────────────── presets ─────────────────────────────

  function updatePresetUi() {
    const p = presetById(state.presetId);
    const cur = norm(dom.input.value);
    const onBug = !!p.buggy && cur === norm(p.buggy);
    const onFix = !!p.fixed && cur === norm(p.fixed);
    dom.fileName.textContent = p.file || DEFAULT_FILE;
    dom.applyFix.hidden = !onBug;
    dom.restoreBug.hidden = !onFix;
    for (const b of $$('button[data-preset]')) b.setAttribute('aria-pressed', String(b.dataset.preset === p.id));
    let note;
    if (onBug) note = p.buggyNote;
    else if (onFix) note = p.fixedNote;
    else if (!p.buggy && cur === norm(p.source)) note = p.note;
    else note = 'Edited listing. Every keystroke is re-checked after ' + DEBOUNCE_MS + ' ms; the certificate tab marks any earlier certificate stale until you press Verify.';
    if (dom.presetNote.dataset.note !== note) {
      dom.presetNote.dataset.note = note;
      dom.presetNote.innerHTML = note;
    }
    document.body.dataset.presetVariant = onBug ? 'buggy' : onFix ? 'fixed' : p.buggy ? 'edited' : cur === norm(p.source) ? 'stock' : 'edited';
    reproCommands();
  }

  function loadPreset(id, variant = null) {
    const p = presetById(id);
    state.presetId = p.id;
    document.body.dataset.preset = p.id;
    const text = variant === 'fixed' && p.fixed ? p.fixed : variant === 'buggy' && p.buggy ? p.buggy : p.source;
    setSource(text, 'explicit');
  }

  // ───────────────────────────── status stamp ─────────────────────────────

  function setStamp(st, text, line) {
    const changed = dom.stamp.dataset.state !== st;
    dom.stamp.dataset.state = st;
    dom.stamp.textContent = text;
    if (line !== undefined) dom.statusLine.textContent = line;
    if (changed && st !== 'checking') bump(dom.stamp);
  }

  function reproCommands() {
    const f = activeFile();
    const certName = f.replace(/\.rhn$/, '.rhcert');
    dom.reproProof.textContent = 'rheniumc --check --explain-proof ' + f;
    dom.reproCert.textContent = 'rheniumc --check --emit-certificate=' + certName + ' ' + f + ' && rhenium-verify-cert ' + certName;
  }

  // ───────────────────────────── check pipeline ─────────────────────────────

  const scheduleCheck = debounce(() => requestCheck('auto'), DEBOUNCE_MS);
  const workerState = (w) => (w ? w.state : 'failed');

  function requestCheck(reason) {
    if (state.checkBusy) {
      state.checkQueued = state.checkQueued === 'explicit' ? 'explicit' : reason;
      state.checkSeq++;
      return;
    }
    runCheck(reason);
  }

  async function runCheck(reason) {
    const seq = ++state.checkSeq;
    const source = dom.input.value;
    const flags = RH_STRICT | RH_EXPLAIN | RH_IR | RH_CERT;
    if (!sandbox) {
      showCheckFailure('Workers and WebAssembly are unavailable in this browser');
      return;
    }
    state.checkBusy = true;
    dom.btnCheck.classList.add('is-busy');
    if (sandbox.state === 'booting') setStamp('booting', 'LOADING WASM...', 'Fetching and compiling rhenium_sandbox.wasm.');
    else setStamp('checking', 'CHECKING...');

    const t0 = performance.now();
    let res = null;
    let json = null;
    let failure = null;
    try {
      res = await sandbox.call('check', { source, flags, rlimit: SMT_RLIMIT });
      json = parseJson(res.json, 'rh1_check');
    } catch (e) {
      failure = errText(e);
    }
    const roundTrip = performance.now() - t0;
    state.checkBusy = false;
    dom.btnCheck.classList.remove('is-busy');

    const stale = seq !== state.checkSeq || source !== dom.input.value;
    if (!stale) {
      state.checkCount++;
      if (failure) showCheckFailure(failure);
      else showCheckResult({ res, json, source, reason, roundTrip });
      dom.stamp.dataset.checkCount = String(state.checkCount);
    }
    if (state.checkQueued) {
      const next = state.checkQueued;
      state.checkQueued = null;
      runCheck(next);
    } else if (stale) {
      scheduleCheck();
    }
  }

  function showCheckFailure(message) {
    state.checked = null;
    state.diags = [];
    state.diagsLive = false;
    renderEditor();
    setStamp('error', 'ERROR · fail-closed', message);
    dom.diagPanel.dataset.diagCount = '0';
    dom.diagCount.textContent = '';
    dom.diagPanel.innerHTML = '<p class="empty bad">✕ No verdict. ' + esc(message) + '. Nothing is reported as proved.</p>';
    dom.explainPanel.dataset.explainStatus = 'none';
    dom.explainCount.textContent = '';
    dom.explainPanel.innerHTML = '<p class="empty">No proof breakdown: the check did not complete.</p>';
    dom.explainText.textContent = '(no output)';
    setIr('', 'No VerificationIR: the check did not complete.');
    dom.tm.check.textContent = '—';
    dom.tm.smt.textContent = '—';
    dom.retry.hidden = !sandbox || (sandbox.state !== 'failed' && kernel.state !== 'failed');
    updateCertFreshness();
  }

  function showCheckResult({ res, json, source, reason, roundTrip }) {
    const rc = res.rc;
    const proved = rc === 0 && json.ok === true && json.proved === true && json.kernel_verified === true;
    const rejected = rc === 1;
    state.checked = { source, json, rc, proved };

    const starts = lineStartsOf(source);
    const list = Array.isArray(json.diagnostics) ? json.diagnostics : [];
    state.diags = list
      .filter((d) => d && typeof d === 'object')
      .map((d) => {
        if (!d.span || !d.span.start) return { d, s: 0, e: 0, line: 1, col: 1, noSpan: true };
        const a = d.span.start;
        const b = d.span.end || a;
        const s = compilerPosToOffset(source, starts, a.line, a.column);
        const e = Math.max(s, compilerPosToOffset(source, starts, b.line, b.column));
        return { d, s, e, line: a.line, col: a.column };
      })
      .sort((x, y) => x.s - y.s || x.e - y.e);
    state.diagsLive = true;
    renderEditor();

    const bits = [];
    if (json.module) bits.push('module ' + json.module);
    bits.push('type ' + (json.type_checked ? '✓' : '✕'));
    bits.push('proof ' + (json.proved ? '✓' : '✕'));
    bits.push('kernel ' + (json.kernel_verified ? '✓' : '✕'));
    bits.push(fmtMs(res.ms));
    const line = bits.join(' · ');

    if (proved) setStamp('proved', 'PROVED · exit 0', line);
    else if (rejected) setStamp('rejected', 'REJECTED · exit 1', line);
    else if (rc < 0) setStamp('error', 'ERROR · fail-closed', 'rh1_check internal error ' + rc + '. Nothing is reported as proved.');
    else setStamp('error', 'ERROR · fail-closed', 'Inconsistent verdict (exit ' + rc + ', ok=' + json.ok + ', proved=' + json.proved + ', kernel_verified=' + json.kernel_verified + '). Treated as not proved.');
    dom.stamp.dataset.exit = String(rc);
    dom.retry.hidden = true;

    renderDiagnostics(json, source, proved);
    renderExplain(json, res.explainText);
    setIr(res.ir || '', json.type_checked === false
      ? 'No VerificationIR: the listing did not pass the type checker, so there is nothing for the prover to reason about.'
      : 'The sandbox returned no VerificationIR for this listing.');

    dom.tm.check.innerHTML = esc(fmtMs(res.ms)) + '<small>in Wasm · round-trip ' + esc(fmtMs(roundTrip)) + ' · exit ' + esc(rc) + '</small>';
    const st = json.statistics;
    if (st && typeof st === 'object') {
      dom.tm.smt.innerHTML = esc(fmtInt(st.smt_queries) + ' / ' + fmtInt(st.smt_proved) + ' / ' + fmtInt(st.smt_counterexamples)) +
        '<small>' + esc(fmtInt(st.functions_analyzed)) + ' fn · cache hits ' + esc(fmtInt(st.smt_cache_hits)) + ' · unknown ' + esc(fmtInt(st.smt_unknowns)) + '</small>';
    } else {
      dom.tm.smt.textContent = '—';
    }

    const cert = res.cert ? new Uint8Array(res.cert) : new Uint8Array(0);
    if (proved && cert.length > 0 && (reason === 'explicit' || !state.cert)) {
      adoptCertificate(cert, json, source);
    }
    updateCertFreshness();
  }

  // ───────────────────────────── diagnostics panel ─────────────────────────────

  function diagHeadline(d) {
    const a = (d.span && d.span.start) || null;
    const loc = activeFile() + (a ? ':' + a.line + ':' + a.column : '');
    const kind = (d.severity || 'error') + (d.phase ? '[' + d.phase + ']' : '');
    return { loc, kind, msg: d.message || '' };
  }

  function sourceExcerpt(source, g) {
    const starts = lineStartsOf(source);
    const line = lineOfOffset(starts, g.s);
    const lt = lineText(source, starts, line).replace(/\t/g, INDENT);
    const no = String(line + 1);
    const from = g.s - starts[line];
    const to = Math.max(from + 1, Math.min(g.e - starts[line], lt.length));
    const pad = ' '.repeat(no.length);
    return esc(' ' + no + ' | ' + lt) + '\n' + esc(' ' + pad + ' | ' + ' '.repeat(from)) +
      '<span class="caret">^' + '~'.repeat(Math.max(0, to - from - 1)) + '</span>';
  }

  function renderDiagnostics(json, source, proved) {
    const panel = dom.diagPanel;
    const n = state.diags.length;
    const formatted = Array.isArray(json.formatted_diagnostics) ? json.formatted_diagnostics : [];
    panel.dataset.diagCount = String(n || formatted.length);

    if (n === 0 && formatted.length === 0) {
      dom.diagCount.textContent = '0';
      if (proved) {
        const k = json.kernel || {};
        panel.innerHTML = '<p class="empty ok">✓ No diagnostics. ' + esc(fmtInt(k.total_obligations)) +
          ' obligation' + (num(k.total_obligations) === 1 ? '' : 's') + ' discharged and replayed by the proof kernel.</p>';
      } else {
        panel.innerHTML = '<p class="empty bad">✕ Not proved, and the sandbox reported no diagnostics. Treated as rejected.</p>';
      }
      return;
    }

    dom.diagCount.textContent = n + (n === 1 ? ' diagnostic' : ' diagnostics') + ' · click to jump';
    let html = '<ol>';
    state.diags.forEach((g, i) => {
      const d = g.d;
      const h = diagHeadline(d);
      const cex = d.counterexample && typeof d.counterexample === 'object' ? Object.entries(d.counterexample) : [];
      let detail = typeof d.detail === 'string' ? d.detail : '';
      if (cex.length) detail = detail.split('\n').filter((l) => !/^\s*counterexample:/.test(l)).join('\n');
      html += '<li class="diag" data-diag-index="' + i + '" data-severity="' + esc(d.severity || 'error') + '" data-phase="' + esc(d.phase || '') +
        '" data-line="' + esc(g.line) + '" data-column="' + esc(g.col) + '">';
      html += '<button type="button" class="diag-jump" data-diag-jump="' + i + '" title="Jump to line ' + esc(g.line) + ', column ' + esc(g.col) + '">' +
        '<span class="diag-loc">' + esc(h.loc) + ':</span> ' + esc(h.kind) + ': ' + esc(h.msg) + '</button>';
      if (!g.noSpan) html += '<pre class="diag-src">' + sourceExcerpt(source, g) + '</pre>';
      if (d.obligation) html += '<p class="diag-tag">obligation · ' + esc(d.obligation) + '</p>';
      if (detail.trim()) html += '<p class="diag-detail">= note: ' + esc(detail.trim()) + '</p>';
      if (cex.length) {
        html += '<table class="cex" data-counterexample><caption>SMT counterexample · concrete input that breaks the obligation</caption><tbody>';
        for (const [k, v] of cex) {
          html += '<tr data-cex-var="' + esc(k) + '"><th scope="row">' + esc(k) + '</th><td class="eq">=</td><td>' + esc(v) + '</td></tr>';
        }
        html += '</tbody></table>';
      }
      if (d.suggestion) html += '<p class="diag-help" data-suggestion><b>= help:</b> ' + esc(d.suggestion) + '</p>';
      html += '</li>';
    });
    if (n === 0) {
      for (const f of formatted) html += '<li class="diag"><p class="diag-detail">' + esc(f) + '</p></li>';
    }
    html += '</ol>';
    panel.innerHTML = html;
  }

  function onDiagClick(ev) {
    if (ev.target.closest('table') && String(window.getSelection())) return;
    const li = ev.target.closest('.diag[data-diag-index]');
    if (!li) return;
    const g = state.diags[Number(li.dataset.diagIndex)];
    if (!g) return;
    const text = dom.input.value;
    const off = state.checked && state.checked.source === text ? g.s : compilerPosToOffset(text, lineStartsOf(text), g.line, g.col);
    jumpTo(off);
  }

  // ───────────────────────────── --explain-proof ─────────────────────────────

  const WITNESS_COLS = [
    ['interval', 'int'],
    ['farkas', 'fark'],
    ['rup', 'rup'],
    ['float', 'flt'],
    ['enum', 'enum'],
    ['const', 'cst'],
    ['domain_step', 'trust'],
  ];

  function cell(v, cls) {
    const n = num(v);
    return '<td class="' + (n === 0 ? 'zero' : cls || '') + '">' + esc(fmtInt(n)) + '</td>';
  }

  function renderExplain(json, explainText) {
    const x = json.explain;
    dom.explainText.textContent = explainText && explainText.trim() ? explainText.replace(/\s+$/, '') : '(the sandbox returned no --explain-proof text for this listing)';
    if (!x || typeof x !== 'object') {
      dom.explainPanel.dataset.explainStatus = 'none';
      dom.explainCount.textContent = '';
      dom.explainPanel.innerHTML = '<p class="empty">No proof breakdown: ' +
        (json.type_checked === false ? 'the listing was rejected before proving started.' : 'the sandbox returned none.') + '</p>';
      return;
    }
    const t = x.totals || {};
    const tw = t.witnesses || {};
    const ts = t.smt || {};
    const fns = Array.isArray(x.functions) ? x.functions : [];
    const trusted = num(x.prover_trusted_steps);
    const provedOk = x.status === 'proved' && json.kernel_verified === true && num(t.obligations_proved) > 0;
    const kernelReplayedAll = provedOk && x.prover_trusted_steps === 0;

    dom.explainPanel.dataset.explainStatus = String(x.status || 'unknown');
    dom.explainCount.textContent = (x.status || '') + ' · ' + fns.length + (fns.length === 1 ? ' function' : ' functions');

    let html = '<dl class="readout">';
    html += '<div class="' + (num(t.obligations_proved) > 0 && x.status === 'proved' ? 'good' : '') + '"><dt>obligations proved</dt><dd data-explain="obligations_proved">' + esc(fmtInt(t.obligations_proved)) + '</dd></div>';
    html += '<div class="' + (num(t.obligations_rejected) > 0 ? 'bad' : '') + '"><dt>rejected</dt><dd data-explain="obligations_rejected">' + esc(fmtInt(t.obligations_rejected)) + '</dd></div>';
    html += '<div class="' + (num(t.obligations_unresolved) > 0 ? 'bad' : '') + '"><dt>unresolved</dt><dd data-explain="obligations_unresolved">' + esc(fmtInt(t.obligations_unresolved)) + '</dd></div>';
    html += '<div><dt>elementary verified</dt><dd data-explain="elementary_verified">' + esc(fmtInt(t.elementary_verified)) + '</dd></div>';
    html += '<div><dt>smt queries / proved</dt><dd>' + esc(fmtInt(ts.queries) + ' / ' + fmtInt(ts.proved)) + '</dd></div>';
    if (provedOk) {
      html += '<div class="trusted" data-trusted-steps="' + esc(trusted) + '" data-zero="' + (kernelReplayedAll ? 'true' : 'false') + '"><dt>prover_trusted_steps</dt><dd>' + esc(fmtInt(trusted)) + '</dd>' +
        '<small>' + (kernelReplayedAll ? 'every obligation replayed by the kernel' : 'trusted prover steps present') + '</small></div>';
    } else {
      html += '<div class="trusted" data-trusted-steps="' + esc(trusted) + '" data-zero="na"><dt>prover_trusted_steps</dt><dd>—</dd>' +
        '<small>not applicable — check rejected</small></div>';
    }
    html += '</dl>';

    html += '<div class="tablewrap"><table class="xp"><thead>' +
      '<tr class="grp"><th></th><th colspan="3">obligations</th><th colspan="' + WITNESS_COLS.length + '">kernel witnesses</th><th colspan="2">smt</th></tr>' +
      '<tr><th scope="col">function</th><th scope="col" title="Proved">ok</th><th scope="col" title="Rejected">rej</th><th scope="col" title="Unresolved">unr</th>';
    for (const [key, label] of WITNESS_COLS) html += '<th scope="col" title="' + esc(key) + '">' + esc(label) + '</th>';
    html += '<th scope="col" title="SMT queries">qry</th><th scope="col" title="SMT proved">ok</th></tr></thead><tbody>';
    for (const f of fns) {
      const w = f.witnesses || {};
      const s = f.smt || {};
      html += '<tr data-explain-fn="' + esc(f.name) + '"><td class="fn">' + esc(f.name) + (f.uses_secret_types ? '<span class="sec">secret</span>' : '') + '</td>';
      html += cell(f.obligations_proved, 'good') + cell(f.obligations_rejected, 'bad') + cell(f.obligations_unresolved, 'bad');
      for (const [k] of WITNESS_COLS) html += cell(w[k]);
      html += cell(s.queries) + cell(s.proved) + '</tr>';
    }
    if (fns.length === 0) html += '<tr><td colspan="' + (6 + WITNESS_COLS.length) + '">no functions analysed</td></tr>';
    html += '</tbody><tfoot><tr><td>total</td>' + cell(t.obligations_proved) + cell(t.obligations_rejected) + cell(t.obligations_unresolved);
    for (const [k] of WITNESS_COLS) html += cell(tw[k]);
    html += cell(ts.queries) + cell(ts.proved) + '</tr></tfoot></table></div>';

    const cats = [];
    for (const f of fns) {
      const entries = f.categories && typeof f.categories === 'object' ? Object.entries(f.categories).filter(([, v]) => num(v) > 0) : [];
      if (entries.length) cats.push('<b>' + esc(f.name) + '</b> ' + entries.map(([k, v]) => esc(k) + ' ' + esc(fmtInt(v))).join(' · '));
    }
    if (cats.length) html += '<p class="kline">obligation categories — ' + cats.join(' &nbsp;|&nbsp; ') + '</p>';

    const k = json.kernel;
    if (k && typeof k === 'object') {
      html += '<p class="kline" data-kernel-ok="' + esc(k.ok === true) + '"><b>proof kernel ' + (k.ok === true ? '✓ ok' : '✕ not ok') + '</b> · ' +
        esc(fmtInt(k.total_obligations)) + ' obligations · elementary ' + esc(fmtInt(k.elementary_verified)) +
        ' · rejected ' + esc(fmtInt(k.rejected_obligations)) +
        ' · domain_step ' + esc(fmtInt(k.domain_step_accepted)) + '/' + esc(fmtInt(k.domain_step_present)) + '</p>';
      const kd = Array.isArray(k.diagnostics) ? k.diagnostics : [];
      if (kd.length) html += '<p class="kline">' + kd.slice(0, 6).map((d) => esc(typeof d === 'string' ? d : d.message || JSON.stringify(d))).join('<br>') + '</p>';
    }
    dom.explainPanel.innerHTML = html;
  }

  // ───────────────────────────── VerificationIR tab ─────────────────────────────

  function setIr(text, emptyMessage) {
    state.irText = text;
    const has = text.length > 0;
    dom.irOutput.textContent = has ? text : '(' + emptyMessage + ')';
    dom.irOutput.dataset.empty = String(!has);
    const bytes = has ? new TextEncoder().encode(text).length : 0;
    const lines = has ? text.replace(/\n$/, '').split('\n').length : 0;
    dom.irCounts.dataset.irBytes = String(bytes);
    dom.irCounts.dataset.irLines = String(lines);
    dom.irCounts.textContent = fmtInt(lines) + (lines === 1 ? ' line' : ' lines') + ' · ' + fmtInt(bytes) + ' bytes';
    dom.irCopy.disabled = !has;
    dom.irCopyStatus.textContent = '';
  }

  async function copyIr() {
    const text = state.irText;
    if (!text) return;
    let ok = false;
    try {
      if (navigator.clipboard && navigator.clipboard.writeText) {
        await navigator.clipboard.writeText(text);
        ok = true;
      }
    } catch (_) {
      ok = false;
    }
    if (!ok) {
      const ta = document.createElement('textarea');
      ta.value = text;
      ta.setAttribute('readonly', '');
      ta.style.cssText = 'position:fixed;left:-9999px;top:0';
      document.body.appendChild(ta);
      ta.select();
      try {
        ok = document.execCommand('copy');
      } catch (_) {
        ok = false;
      }
      document.body.removeChild(ta);
      dom.irCopy.focus();
    }
    dom.irCopyStatus.textContent = ok ? 'copied ' + fmtInt(text.length) + ' chars' : 'copy blocked by browser';
  }

  // ───────────────────────────── certificate + gates ─────────────────────────────

  const GATE_WORD = { idle: 'IDLE', running: 'RUNNING', pass: 'PASS', fail: 'REJECTED', blocked: 'BLOCKED', error: 'ERROR' };
  const GATE_MARK = { idle: '—', running: '…', pass: '✓', fail: '✕', blocked: '—', error: '!' };

  function setGate(n, st, detail) {
    const li = $('[data-gate="' + n + '"]', dom.gates);
    const changed = li.dataset.gateState !== st;
    li.dataset.gateState = st;
    $('.gate-mark', li).textContent = GATE_MARK[st];
    $('[data-gate-word]', li).textContent = GATE_WORD[st];
    $('[data-gate-detail]', li).textContent = detail;
    if (changed && (st === 'pass' || st === 'fail' || st === 'error')) bump(li);
  }

  function setCertVerdict(st, text, line, remember = true) {
    const changed = dom.certVerdict.dataset.state !== st;
    dom.certVerdict.dataset.state = st;
    dom.certVerdict.textContent = text;
    if (line !== undefined) dom.certLine.textContent = line;
    if (remember) state.lastCertVerdict = { state: st, text, line: dom.certLine.textContent };
    if (changed && st !== 'running') bump(dom.certVerdict);
  }

  function setLabEnabled(on) {
    for (const b of [dom.tamperReset, dom.tamperByte, dom.tamperMath, dom.replaySource, dom.certDownload]) b.disabled = !on;
  }

  function cleanSummary(s) {
    return String(s || '').replace(/\(v\d+,\s*/g, '(');
  }

  function adoptCertificate(bytes, json, source) {
    const summary = cleanSummary(json.cert_summary);
    state.cert = {
      pristine: bytes,
      working: bytes,
      source,
      module: json.module || 'playground',
      sha: json.cert_sha256 || '',
      workingSha: json.cert_sha256 || '',
      irHash: json.ir_hash || '',
      summary,
      checkNo: state.checkCount,
      tamper: 'valid',
      flip: null,
    };
    setLabEnabled(true);
    dom.tamperNote.dataset.state = '';
    dom.tamperNote.textContent = 'Fresh certificate from check #' + state.checkCount + (summary ? '. ' + summary : '.');
    renderCert();
    runGates({ scenario: 'issued', source, sourceLabel: 'the listing it was issued for' });
  }

  /** Immediately badge held certificates as stale whenever the editor text diverges from the issued source. */
  function updateCertFreshness() {
    const c = state.cert;
    if (!c) {
      dom.certAdopt.hidden = true;
      dom.certStale.hidden = true;
      dom.certStale.dataset.certStale = 'false';
      return;
    }
    const cur = state.checked;
    const same = dom.input.value === c.source;
    let msg = '';
    if (same) msg = 'matches the current listing';
    else if (cur && cur.proved && cur.json.ir_hash && cur.json.ir_hash !== c.irHash) msg = 'editor now proves a different VerificationIR (' + shortHash(cur.json.ir_hash) + ')';
    else if (cur && cur.proved) msg = 'listing edited since issue; VerificationIR hash unchanged';
    else msg = 'listing edited since issue and does not currently prove';

    dom.certIssued.textContent = 'check #' + c.checkNo + ' · module ' + c.module + ' · ' + msg;
    dom.certIssued.dataset.fresh = String(same);
    dom.certAdopt.hidden = same || !(cur && cur.proved);

    const isStale = !same;
    dom.certStale.hidden = !isStale;
    dom.certStale.dataset.certStale = String(isStale);

    // Never leave a green VERIFIED stamp appearing to certify modified code.
    if (isStale && state.lastCertVerdict && state.lastCertVerdict.state === 'accepted') {
      dom.certVerdict.dataset.state = 'stale';
      dom.certVerdict.textContent = 'STALE · PREVIOUS LISTING';
      dom.certLine.textContent = 'Editor modified since this certificate was issued.';
    } else if (!isStale && state.lastCertVerdict && dom.certVerdict.dataset.state === 'stale') {
      dom.certVerdict.dataset.state = state.lastCertVerdict.state;
      dom.certVerdict.textContent = state.lastCertVerdict.text;
      dom.certLine.textContent = state.lastCertVerdict.line;
    }
  }

  function renderCert() {
    const c = state.cert;
    if (!c) return;
    const w = c.working;
    const tampered = c.tamper !== 'valid';
    dom.certBytes.textContent = fmtInt(w.length) + ' bytes · RCRT binary' +
      (tampered && w.length !== c.pristine.length ? ' (was ' + fmtInt(c.pristine.length) + ')' : '');
    dom.certSha.dataset.changed = String(tampered && !!c.workingSha && c.workingSha !== c.sha);
    dom.certSha.innerHTML = esc(c.workingSha || 'n/a') + (tampered && c.sha ? '<span class="was">was ' + esc(c.sha) + '</span>' : '');
    dom.certIrHash.textContent = c.irHash || '—';
    dom.tamperState.dataset.tamperState = c.tamper;
    dom.tamperState.textContent = c.tamper === 'valid' ? 'original bytes' : c.tamper === 'byte' ? 'tampered · 1 byte flipped' : 'tampered · witness forged, footer resealed';
    renderHex(w, c.pristine);
    updateCertFreshness();
  }

  function renderHex(bytes, pristine) {
    const n = Math.min(bytes.length, HEX_MAX_BYTES);
    const isMagic = bytes.length >= 4 && bytes[0] === 0x52 && bytes[1] === 0x43 && bytes[2] === 0x52 && bytes[3] === 0x54;
    let html = '';
    let firstDiffRow = -1;
    let diffs = 0;
    for (let row = 0; row < n; row += 16) {
      let hx = '';
      let as = '';
      for (let i = row; i < row + 16; i++) {
        if (i >= n) {
          hx += '   ';
        } else {
          const b = bytes[i];
          const h = (b < 16 ? '0' : '') + b.toString(16);
          const ch = b >= 0x20 && b < 0x7f ? esc(String.fromCharCode(b)) : '.';
          const diff = i >= pristine.length || pristine[i] !== b;
          if (diff) {
            diffs++;
            if (firstDiffRow < 0) firstDiffRow = row / 16;
            hx += '<span class="t" data-tampered="' + i + '">' + h + '</span> ';
            as += '<span class="t">' + ch + '</span>';
          } else if (isMagic && i < 4) {
            hx += '<span class="m">' + h + '</span> ';
            as += '<span class="m">' + ch + '</span>';
          } else {
            hx += h + ' ';
            as += ch;
          }
        }
        if (i === row + 7) hx += ' ';
      }
      html += '<span class="o">' + row.toString(16).padStart(8, '0') + '</span>  ' + hx + ' <span class="a">|</span>' + as + '<span class="a">|</span>\n';
    }
    if (bytes.length > n) html += '<span class="o">… ' + esc(fmtInt(bytes.length - n)) + ' more bytes not rendered (download for the full file)</span>\n';
    dom.certHex.innerHTML = html || 'empty certificate';
    dom.certHex.dataset.certLen = String(bytes.length);
    dom.certHex.dataset.tamperedBytes = String(diffs);
    dom.certHexNote.textContent = diffs ? diffs + (diffs === 1 ? ' byte differs' : ' bytes differ') + ' from the original certificate (underlined)' : isMagic ? 'magic RCRT' : '';
    if (firstDiffRow >= 0) {
      const rows = Math.ceil(n / 16) || 1;
      dom.certHex.scrollTop = Math.max(0, (dom.certHex.scrollHeight / rows) * (firstDiffRow - 3));
    } else {
      dom.certHex.scrollTop = 0;
    }
  }

  async function sha256Hex(bytes) {
    try {
      if (window.crypto && window.crypto.subtle) return hex(new Uint8Array(await window.crypto.subtle.digest('SHA-256', bytes)));
    } catch (_) { /* insecure context */ }
    return '';
  }

  function kernelDiagText(j) {
    const parts = [];
    if (j.error) parts.push(String(j.error));
    const d = Array.isArray(j.diagnostics) ? j.diagnostics : [];
    for (const x of d.slice(0, 3)) parts.push(typeof x === 'string' ? x : x.message || JSON.stringify(x));
    if (d.length > 3) parts.push('… ' + (d.length - 3) + ' more');
    return parts.join('\n');
  }

  async function runGates({ scenario, source, sourceLabel }) {
    const c = state.cert;
    if (!c) return;
    const seq = ++state.gateSeq;
    const cert = c.working;
    const flags = RH_STRICT;
    dom.gates.dataset.scenario = scenario;
    dom.gates.dataset.gateBusy = 'true';
    setCertVerdict('running', 'VERIFYING...', 'Sending ' + fmtInt(cert.length) + ' bytes to the isolated kernel Worker.');
    setGate(1, 'running', 'Checking RCRT header and SHA-256 footer…');
    setGate(2, 'running', 'Replaying witnesses in rhenium_kernel.wasm…');
    setGate(3, 'running', 'Re-deriving VerificationIR from ' + sourceLabel + '…');

    const [kr, rr] = await Promise.allSettled([
      kernel.call('verify', { cert: cert.slice(), flags }).then((res) => ({ res, j: parseJson(res.json, 'rhk_verify') })),
      sandbox.call('replay', { source, cert: cert.slice(), flags }).then((res) => ({ res, j: parseJson(res.json, 'rh1_replay') })),
    ]);
    if (seq !== state.gateSeq || c !== state.cert) return;

    let g1 = 'error';
    let g2 = 'blocked';
    let g3 = 'blocked';
    let kernelSummary = '';

    if (kr.status === 'rejected') {
      setGate(1, 'error', 'Isolated kernel Worker failed: ' + errText(kr.reason) + '\nFail-closed: the certificate is not accepted.');
      setGate(2, 'error', 'No verdict from the isolated kernel.');
    } else {
      const { res, j } = kr.value;
      kernelSummary = cleanSummary(j.summary);
      const extra = kernelDiagText(j);
      g1 = j.integrity_ok === true ? 'pass' : 'fail';
      setGate(1, g1, (g1 === 'pass'
        ? 'RCRT header valid · ' + fmtInt(cert.length) + ' bytes · SHA-256 footer matches'
        : 'Integrity check failed: the bytes do not match their SHA-256 footer (or the RCRT header is invalid).' + (extra ? '\n' + extra : '')));
      if (g1 !== 'pass') {
        setGate(2, 'blocked', 'Not replayed: Gate 1 rejected the bytes, so no witness is trusted enough to read.');
      } else {
        g2 = j.standalone_ok === true && res.rc === 0 ? 'pass' : 'fail';
        const counts = fmtInt(j.elementary_verified) + '/' + fmtInt(j.total_obligations) + ' obligations replayed · rejected ' + fmtInt(j.rejected_obligations) +
          ' · interval ' + fmtInt(j.interval_verified) + ' · Farkas ' + fmtInt(j.farkas_verified) + ' · RUP ' + fmtInt(j.rup_verified) +
          ' · float ' + fmtInt(j.float_verified) + ' · enum ' + fmtInt(j.enum_verified) + ' · const ' + fmtInt(j.constant_verified) +
          ' · domain_step ' + fmtInt(j.domain_step_accepted) + '/' + fmtInt(j.domain_step_present);
        setGate(2, g2, (g2 === 'pass' ? '' : 'The kernel re-checked the mathematics and a witness does not prove its obligation.\n') + counts +
          '\nkernel-only replay · module ' + (j.module || '?') + ' · ' + fmtMs(res.ms) + ' in the kernel Worker' +
          (g2 !== 'pass' && extra ? '\n' + extra : ''));
      }
    }

    if (g1 === 'pass' && g2 === 'pass') {
      if (rr.status === 'rejected') {
        g3 = 'error';
        setGate(3, 'error', 'Source-bound replay failed: ' + errText(rr.reason) + '\nFail-closed: the certificate is not bound to this source.');
      } else {
        const { res, j } = rr.value;
        g3 = j.source_bound_ok === true && j.ir_hash_matches !== false && j.ok === true && res.rc >= 0 ? 'pass' : 'fail';
        const hashes = 'cert ir_hash   ' + (j.cert_ir_hash || '—') + '\nsource ir_hash ' + (j.source_ir_hash || '—');
        setGate(3, g3, (g3 === 'pass'
          ? 'The certificate covers every obligation of ' + sourceLabel + '.'
          : j.ir_hash_matches === false
            ? 'ir_hash mismatch: this certificate proves a different program than ' + sourceLabel + '.'
            : 'The certificate is not bound to ' + sourceLabel + '.') + '\n' + hashes + (j.summary ? '\n' + cleanSummary(j.summary) : ''));
      }
    } else {
      setGate(3, 'blocked', 'Not run: an earlier gate did not pass.');
    }

    const states = [g1, g2, g3];
    const firstBad = states.findIndex((s) => s !== 'pass') + 1;
    if (firstBad === 0) setCertVerdict('accepted', 'VERIFIED · 3/3 gates', kernelSummary || 'All three gates passed.');
    else if (states[firstBad - 1] === 'error') setCertVerdict('error', 'ERROR · fail-closed', 'Gate ' + firstBad + ' could not be evaluated; the certificate is not accepted.');
    else setCertVerdict('rejected', 'REJECTED · GATE ' + firstBad, kernelSummary || 'Gate ' + firstBad + ' rejected the certificate.');

    const observed = 'Observed: ' + states.map((s, i) => 'Gate ' + (i + 1) + ' ' + GATE_WORD[s]).join(' · ') + '.';
    dom.tamperNote.dataset.state = firstBad === 0 ? '' : 'fault';
    dom.tamperNote.textContent = (c.note ? c.note + ' ' : '') + observed;
    state.gateRuns++;
    dom.gates.dataset.gateRun = String(state.gateRuns);
    dom.gates.dataset.gateResult = states.join(',');
    dom.gates.dataset.gateBusy = 'false';
    updateCertFreshness();
  }

  function tamperReset() {
    const c = state.cert;
    if (!c) return;
    c.working = c.pristine;
    c.workingSha = c.sha;
    c.tamper = 'valid';
    c.flip = null;
    c.note = 'Restored the original certificate bytes.';
    renderCert();
    runGates({ scenario: 'reset', source: c.source, sourceLabel: 'the listing it was issued for' });
  }

  async function tamperByte() {
    const c = state.cert;
    if (!c || c.pristine.length === 0) return;
    const bytes = c.pristine.slice();
    const at = Math.min(bytes.length - 1, Math.max(0, bytes.length >> 1));
    const before = bytes[at];
    bytes[at] = before ^ 0x01;
    c.working = bytes;
    c.tamper = 'byte';
    c.flip = at;
    c.workingSha = '';
    c.note = 'Flipped bit 0 of byte 0x' + at.toString(16).padStart(4, '0') + ' in JavaScript (0x' + before.toString(16).padStart(2, '0') +
      ' → 0x' + bytes[at].toString(16).padStart(2, '0') + '); the SHA-256 footer was left alone.';
    renderCert();
    const gates = runGates({ scenario: 'byte', source: c.source, sourceLabel: 'the listing it was issued for' });
    const digest = await sha256Hex(bytes);
    if (state.cert === c && c.working === bytes) {
      c.workingSha = digest ? digest + ' (WebCrypto digest of the tampered file)' : 'n/a (WebCrypto unavailable)';
      renderCert();
    }
    await gates;
  }

  async function tamperMath() {
    const c = state.cert;
    if (!c) return;
    dom.tamperNote.dataset.state = '';
    dom.tamperNote.textContent = 'Asking the sandbox to forge one witness and reseal the SHA-256 footer…';
    let res;
    let j;
    try {
      res = await sandbox.call('tamper', { cert: c.pristine.slice() });
      j = parseJson(res.json, 'rh1_tamper_witness_resign');
      if (state.cert !== c) return;
      const out = new Uint8Array(res.cert || new ArrayBuffer(0));
      if (res.rc !== 0 || j.ok !== true || out.length === 0) throw new Error(j.description || j.error || 'no witness in this certificate could be mutated');
      c.working = out;
      c.tamper = 'math';
      c.flip = null;
      c.workingSha = j.cert_sha256 || '';
      c.note = 'Forgery: ' + (j.description || 'one witness changed') + '. The SHA-256 footer was resealed, so Gate 1 passes and Gate 2 must catch the invalid proof.';
    } catch (e) {
      if (state.cert !== c) return;
      dom.tamperNote.dataset.state = 'fault';
      dom.tamperNote.textContent = 'Could not build the resealed forgery: ' + errText(e) + '. The held certificate is unchanged.';
      return;
    }
    renderCert();
    await runGates({ scenario: 'math', source: c.source, sourceLabel: 'the listing it was issued for' });
  }

  function replayCurrent() {
    const c = state.cert;
    if (!c) return;
    const source = dom.input.value;
    const base = c.tamper === 'valid' ? '' : 'Certificate bytes are still tampered (' + c.tamper + '). ';
    c.note = base + (source === c.source
      ? 'Replayed against the current editor, which is the listing the certificate was issued for.'
      : 'Replayed against the current editor, which has been edited since the certificate was issued.');
    return runGates({ scenario: 'replay-editor', source, sourceLabel: 'the current editor listing' });
  }

  function downloadCert() {
    const c = state.cert;
    if (!c) return;
    const name = String(c.module).replace(/[^A-Za-z0-9._-]+/g, '_') + (c.tamper === 'valid' ? '' : '.tampered-' + c.tamper) + '.rhcert';
    const url = URL.createObjectURL(new Blob([c.working], { type: 'application/octet-stream' }));
    const a = document.createElement('a');
    a.href = url;
    a.download = name;
    document.body.appendChild(a);
    a.click();
    document.body.removeChild(a);
    setTimeout(() => URL.revokeObjectURL(url), 2000);
  }

  // ───────────────────────────── formatter ─────────────────────────────

  function setFormatStatus(text, st) {
    dom.formatStatus.dataset.state = st || '';
    dom.formatStatus.textContent = text;
  }

  async function runFormat() {
    const source = dom.input.value;
    dom.btnFormat.classList.add('is-busy');
    setFormatStatus('rhenium-fmt: running…');
    try {
      const res = await sandbox.call('format', { source, width: FORMAT_WIDTH });
      const j = parseJson(res.json, 'rh1_format');
      if (dom.input.value !== source) {
        setFormatStatus('rhenium-fmt: listing changed while formatting; not applied');
        return;
      }
      if (res.rc !== 0 || j.ok !== true) {
        const d = Array.isArray(j.diagnostics) && j.diagnostics.length ? j.diagnostics[0] : null;
        const why = d ? (typeof d === 'string' ? d : (d.span && d.span.start ? d.span.start.line + ':' + d.span.start.column + ': ' : '') + (d.message || '')) : 'the listing does not parse';
        setFormatStatus('rhenium-fmt: not applied — ' + why, 'error');
        return;
      }
      if (j.changed && typeof res.text === 'string' && res.text !== source) {
        const caret = caretInfo();
        dom.input.focus();
        dom.input.select();
        insertText(res.text);
        if (dom.input.value !== res.text) {
          dom.input.value = res.text;
          onEdited('explicit');
        }
        const starts = lineStartsOf(res.text);
        const line = Math.min(caret.line, starts.length - 1);
        const off = starts[line] + Math.min(caret.character, lineText(res.text, starts, line).length);
        dom.input.setSelectionRange(off, off);
        updateCursorReadout();
        setFormatStatus('rhenium-fmt: reformatted in ' + fmtMs(res.ms));
      } else {
        setFormatStatus('rhenium-fmt: already formatted (' + fmtMs(res.ms) + ')');
      }
    } catch (e) {
      setFormatStatus('rhenium-fmt: ' + errText(e), 'error');
    } finally {
      dom.btnFormat.classList.remove('is-busy');
    }
  }

  // ───────────────────────────── LSP (rhenium-lsp in Wasm) ─────────────────────────────

  function lspExclusive(fn) {
    const p = state.lspChain.then(fn, fn);
    state.lspChain = p.catch(() => {});
    return p;
  }

  async function lspSync() {
    const gen = sandbox.generation;
    const text = dom.input.value;
    const messages = [];
    let version = state.lspVersion;
    if (state.lspGen !== gen) {
      version = 1;
      messages.push({
        jsonrpc: '2.0',
        id: ++state.lspId,
        method: 'initialize',
        params: {
          processId: null,
          clientInfo: { name: 'rhenium-playground' },
          rootUri: null,
          capabilities: {
            general: { positionEncodings: ['utf-16'] },
            textDocument: { hover: { contentFormat: ['markdown', 'plaintext'] }, publishDiagnostics: {} },
          },
        },
      });
      messages.push({ jsonrpc: '2.0', method: 'initialized', params: {} });
      messages.push({ jsonrpc: '2.0', method: 'textDocument/didOpen', params: { textDocument: { uri: DOC_URI, languageId: 'rhenium', version, text } } });
    } else if (state.lspText !== text) {
      version += 1;
      messages.push({ jsonrpc: '2.0', method: 'textDocument/didChange', params: { textDocument: { uri: DOC_URI, version }, contentChanges: [{ text }] } });
    }
    if (messages.length === 0) return;
    try {
      await sandbox.call('lsp', { messages });
    } catch (e) {
      state.lspGen = -1;
      if (sandbox.state === 'ready' && sandbox.generation === gen) sandbox.call('lspReset', {}).catch(() => {});
      throw e;
    }
    state.lspGen = gen;
    state.lspText = text;
    state.lspVersion = version;
  }

  function hoverMarkdown(contents) {
    if (contents === null || contents === undefined) return '';
    if (typeof contents === 'string') return contents;
    if (Array.isArray(contents)) return contents.map(hoverMarkdown).filter(Boolean).join('\n\n');
    if (typeof contents === 'object') {
      if (typeof contents.language === 'string') return '```' + contents.language + '\n' + (contents.value || '') + '\n```';
      if (contents.kind === 'plaintext') return '```\n' + (contents.value || '') + '\n```';
      return String(contents.value || '');
    }
    return '';
  }

  function lspHover(line, character) {
    const key = state.docVersion + ':' + line + ':' + character;
    if (state.hoverCache.has(key)) return Promise.resolve(state.hoverCache.get(key));
    return lspExclusive(async () => {
      await lspSync();
      const id = ++state.lspId;
      const res = await sandbox.call('lsp', {
        messages: [{ jsonrpc: '2.0', id, method: 'textDocument/hover', params: { textDocument: { uri: DOC_URI }, position: { line, character } } }],
      });
      const reply = (res.out || []).find((m) => m && m.id === id);
      const md = reply && !reply.error && reply.result ? hoverMarkdown(reply.result.contents).trim() : '';
      if (state.hoverCache.size > 400) state.hoverCache.clear();
      state.hoverCache.set(key, md);
      return md;
    });
  }

  function inlineMd(s) {
    return esc(s)
      .replace(/`([^`]+)`/g, '<code>$1</code>')
      .replace(/\*\*([^*]+)\*\*/g, '<b>$1</b>')
      .replace(/\[([^\]]+)\]\([^)]*\)/g, '$1');
  }

  function mdToHtml(md) {
    const parts = md.split(/^```/m);
    let html = '';
    parts.forEach((part, i) => {
      if (i % 2 === 1) {
        const nl = part.indexOf('\n');
        const body = (nl === -1 ? part : part.slice(nl + 1)).replace(/\n$/, '');
        html += '<pre>' + highlightHtml(body, []) + '</pre>';
        return;
      }
      for (const para of part.split(/\n\s*\n/)) {
        const t = para.trim();
        if (!t) continue;
        if (/^(?:-{3,}|\*{3,}|_{3,})$/.test(t)) html += '<hr>';
        else html += '<p>' + inlineMd(t).replace(/\n/g, '<br>') + '</p>';
      }
    });
    return html;
  }

  function mdToLine(md) {
    const fence = /```[^\n]*\n([\s\S]*?)```/.exec(md);
    const sig = fence
      ? fence[1].trim().replace(/\s*\n\s*/g, ' ').replace(/\(\s+/g, '(').replace(/\s+\)/g, ')')
      : '';
    const rest = md.replace(/```[\s\S]*?```/g, ' ').replace(/[`*_]/g, '').replace(/^-{3,}$/gm, ' ').replace(/\s+/g, ' ').trim();
    return sig && rest ? sig + ' — ' + rest : sig || rest;
  }

  function hidePop() {
    state.popKey = null;
    state.hoverSeq++;
    if (!dom.pop.hidden) dom.pop.hidden = true;
  }

  function showPop(md, line, lt, word) {
    const m = state.metrics;
    dom.pop.innerHTML = mdToHtml(md);
    dom.pop.hidden = false;
    const cw = dom.code.clientWidth;
    const ch = dom.code.clientHeight;
    const pw = dom.pop.offsetWidth;
    const ph = dom.pop.offsetHeight;
    let left = m.padX + indexToVisual(lt, word.s) * m.charW - dom.input.scrollLeft;
    left = Math.max(6, Math.min(left, cw - pw - 18));
    let top = m.padY + (line + 1) * m.lineH - dom.input.scrollTop + 3;
    if (top + ph > ch - 6) {
      const above = m.padY + line * m.lineH - dom.input.scrollTop - ph - 3;
      if (above >= 2) top = above;
    }
    dom.pop.style.left = left + 'px';
    dom.pop.style.top = Math.max(2, top) + 'px';
  }

  const onEditorPointer = debounce((clientX, clientY) => {
    if (workerState(sandbox) !== 'ready') return;
    const m = state.metrics;
    const rect = dom.input.getBoundingClientRect();
    const x = clientX - rect.left - m.padX + dom.input.scrollLeft;
    const y = clientY - rect.top - m.padY + dom.input.scrollTop;
    const text = dom.input.value;
    const starts = lineStartsOf(text);
    const line = Math.floor(y / m.lineH);
    if (x < 0 || y < 0 || line >= starts.length) {
      hidePop();
      return;
    }
    const lt = lineText(text, starts, line);
    const word = wordAt(lt, visualToIndex(lt, Math.floor(x / m.charW)));
    if (!word) {
      hidePop();
      return;
    }
    const key = state.docVersion + ':' + line + ':' + word.s;
    if (key === state.popKey) return;
    state.popKey = key;
    const seq = ++state.hoverSeq;
    lspHover(line, word.s).then(
      (md) => {
        if (seq !== state.hoverSeq || state.popKey !== key) return;
        if (md) showPop(md, line, lt, word);
        else dom.pop.hidden = true;
      },
      () => {
        if (seq === state.hoverSeq) dom.pop.hidden = true;
      },
    );
  }, 130);

  let caretHoverSeq = 0;
  const scheduleCaretHover = debounce(() => {
    const c = caretInfo();
    const seq = ++caretHoverSeq;
    dom.lspPos.textContent = 'L' + (c.line + 1) + ':C' + (c.character + 1);
    const ws = workerState(sandbox);
    if (ws !== 'ready') {
      dom.lspBar.dataset.lspState = ws === 'failed' ? 'error' : 'idle';
      dom.lspText.textContent = ws === 'failed' ? 'rhenium-lsp unavailable (Wasm did not load)' : 'waiting for rhenium-lsp…';
      return;
    }
    const lt = lineText(c.text, c.starts, c.line);
    const word = wordAt(lt, c.character) || wordAt(lt, c.character - 1);
    if (!word) {
      dom.lspBar.dataset.lspState = 'empty';
      dom.lspBar.dataset.lspSymbol = '';
      dom.lspText.textContent = 'no symbol at cursor';
      dom.lspText.title = '';
      return;
    }
    lspHover(c.line, word.s).then(
      (md) => {
        if (seq !== caretHoverSeq) return;
        dom.lspBar.dataset.lspSymbol = word.text;
        if (md) {
          const line = mdToLine(md);
          dom.lspBar.dataset.lspState = 'ok';
          dom.lspText.textContent = line;
          dom.lspText.title = line;
        } else {
          dom.lspBar.dataset.lspState = 'empty';
          dom.lspText.textContent = 'no hover information for `' + word.text + '`';
          dom.lspText.title = '';
        }
      },
      (e) => {
        if (seq !== caretHoverSeq) return;
        dom.lspBar.dataset.lspState = 'error';
        dom.lspText.textContent = 'rhenium-lsp: ' + errText(e);
      },
    );
  }, 110);

  // ───────────────────────────── readiness + telemetry ─────────────────────────────

  function updateReady() {
    const s = sandbox ? sandbox.state : 'booting';
    const k = kernel ? kernel.state : 'booting';
    let st;
    let text;
    if (s === 'failed' || k === 'failed') {
      st = 'failed';
      text = 'Wasm error';
    } else if (s === 'restarting' || k === 'restarting') {
      st = 'restarting';
      text = 'Restarting…';
    } else if (s === 'ready' && k === 'ready') {
      st = 'ready';
      text = 'Wasm ready';
    } else {
      st = 'booting';
      text = 'Loading Wasm…';
    }
    dom.ready.dataset.readyState = st;
    dom.readyText.textContent = text;
    document.body.dataset.appState = st;
    dom.retry.hidden = st !== 'failed';
  }

  const coldInit = { sandbox: undefined, kernel: undefined };

  function pickResource(resources, file) {
    for (const r of resources || []) {
      const path = String(r.name).split(/[?#]/)[0];
      if (path.endsWith('/' + file) && (r.decodedBodySize > 0 || r.encodedBodySize > 0)) {
        return { bytes: r.decodedBodySize || r.encodedBodySize, wire: r.encodedBodySize || 0, via: 'Resource Timing' };
      }
    }
    return null;
  }

  async function headSize(file) {
    try {
      const r = await fetch('./wasm/' + file, { method: 'HEAD', cache: 'no-store' });
      if (!r.ok) return null;
      const len = Number(r.headers.get('content-length'));
      if (!isFinite(len) || len <= 0) return null;
      const enc = r.headers.get('content-encoding');
      return enc && enc !== 'identity' ? { bytes: 0, wire: len, via: 'HEAD Content-Length (' + enc + ')' } : { bytes: len, wire: len, via: 'HEAD Content-Length' };
    } catch (_) {
      return null;
    }
  }

  async function refreshSizes(which, resources) {
    const files = ARTIFACTS[which];
    const found = [];
    for (const f of files) {
      let s = pickResource(resources, f);
      if (!s) s = pickResource(performance.getEntriesByType ? performance.getEntriesByType('resource') : [], f);
      if (!s) s = await headSize(f);
      found.push(s);
      if (s) state.sizes[f] = s;
    }
    const el = which === 'sandbox' ? dom.tm.sizeSandbox : dom.tm.sizeKernel;
    const one = (s) => (!s ? 'n/a' : s.bytes > 0 ? fmtBytes(s.bytes) : fmtBytes(s.wire) + ' wire');
    if (!found[0] && !found[1]) {
      el.dataset.state = 'na';
      el.textContent = 'n/a';
      el.title = 'Artifact not reachable, or the server did not report a size.';
      return;
    }
    el.dataset.state = 'ok';
    const exact = found.map((s, i) => {
      if (!s) return files[i].split('.').pop() + ' n/a';
      const ext = files[i].split('.').pop();
      const b = s.bytes > 0 ? fmtInt(s.bytes) + ' B' : fmtInt(s.wire) + ' B compressed';
      return ext + ' ' + b + (s.bytes > 0 && s.wire > 0 && s.wire !== s.bytes ? ' (' + fmtInt(s.wire) + ' B on the wire)' : '');
    });
    el.innerHTML = esc(one(found[0]) + ' + ' + one(found[1])) + '<small>' + esc(exact.join(' · ')) + '</small>';
    el.title = 'Measured via ' + Array.from(new Set(found.filter(Boolean).map((s) => s.via))).join(' / ');
  }

  // ───────────────────────────── workers ─────────────────────────────

  let sandbox = null;
  let kernel = null;

  const hooks = {
    onState(w) {
      if (!sandbox || !kernel) return;
      updateReady();
      if (w.state === 'failed') {
        const el = w === sandbox ? dom.tm.initSandbox : dom.tm.initKernel;
        el.dataset.state = 'na';
        el.textContent = 'failed';
        refreshSizes(w === sandbox ? 'sandbox' : 'kernel', []);
        if (w === sandbox) scheduleCaretHover();
      }
    },
    onReady(w, info) {
      const which = w === sandbox || w.name === 'sandbox' ? 'sandbox' : 'kernel';
      if (coldInit[which] === undefined) coldInit[which] = info.initMs;
      const el = which === 'sandbox' ? dom.tm.initSandbox : dom.tm.initKernel;
      el.dataset.state = 'ok';
      el.innerHTML = esc(fmtMs(coldInit[which])) + '<small>ABI ' + esc(info.abi) + (w.generation > 1 ? ' · restarted ×' + (w.generation - 1) + ', last init ' + esc(fmtMs(info.initMs)) : ' · fetch + compile + instantiate') + '</small>';
      if (sandbox && kernel) updateReady();
      refreshSizes(which, info.resources);
      if (which === 'sandbox') {
        state.lspGen = -1;
        state.hoverCache.clear();
        scheduleCaretHover();
      } else if (state.cert && dom.gates.dataset.gateBusy !== 'true' && dom.certVerdict.dataset.state === 'error') {
        runGates({ scenario: 'retry', source: state.cert.source, sourceLabel: 'the listing it was issued for' });
      }
    },
  };

  // ───────────────────────────── tabs ─────────────────────────────

  function selectTab(name, focus, updateHistory = true) {
    const target = VALID_TABS.has(name) ? name : 'proof';
    state.activeTab = target;
    for (const t of $$('[role="tab"][data-tab]')) {
      const on = t.dataset.tab === target;
      t.setAttribute('aria-selected', String(on));
      t.tabIndex = on ? 0 : -1;
      if (on && focus) t.focus();
    }
    for (const p of $$('[data-panel]')) p.hidden = p.dataset.panel !== target;
    document.body.dataset.activeTab = target;
    if (updateHistory) syncUrl();
  }

  function onTabKey(ev) {
    const tabs = $$('[role="tab"][data-tab]');
    const i = tabs.indexOf(ev.target.closest('[role="tab"]'));
    if (i < 0) return;
    let j = -1;
    if (ev.key === 'ArrowRight') j = (i + 1) % tabs.length;
    else if (ev.key === 'ArrowLeft') j = (i - 1 + tabs.length) % tabs.length;
    else if (ev.key === 'Home') j = 0;
    else if (ev.key === 'End') j = tabs.length - 1;
    if (j < 0) return;
    ev.preventDefault();
    selectTab(tabs[j].dataset.tab, true, true);
  }

  // ───────────────────────────── wiring ─────────────────────────────

  function init() {
    if (!dom.input) return;
    if (typeof Worker === 'undefined' || typeof WebAssembly === 'undefined') {
      dom.ready.dataset.readyState = 'failed';
      dom.readyText.textContent = 'Wasm unavailable';
      setStamp('error', 'ERROR · fail-closed', 'Workers and WebAssembly are required; nothing can be checked in this browser.');
    }

    // Parse & whitelist ?example=<id>&state=<buggy|fixed>&tab=<proof|cert|ir> BEFORE first paint/check.
    const initial = parseInitialUrl();
    state.presetId = initial.presetId;

    measureEditor();
    selectTab(initial.tab, false, false);

    // editor
    dom.input.addEventListener('input', () => onEdited('auto'));
    dom.input.addEventListener('scroll', () => {
      syncScroll();
      hidePop();
    }, { passive: true });
    dom.input.addEventListener('keydown', onEditorKeydown);
    for (const evName of ['keyup', 'click', 'focus', 'select']) {
      dom.input.addEventListener(evName, () => {
        updateCursorReadout();
        scheduleCaretHover();
      });
    }
    document.addEventListener('selectionchange', () => {
      if (document.activeElement === dom.input) {
        updateCursorReadout();
        scheduleCaretHover();
      }
    });
    dom.input.addEventListener('mousemove', (ev) => onEditorPointer(ev.clientX, ev.clientY));
    dom.input.addEventListener('mouseleave', () => {
      onEditorPointer.cancel();
      hidePop();
    });
    dom.input.addEventListener('blur', hidePop);
    dom.input.addEventListener('mousedown', hidePop);

    // presets + keys
    for (const b of $$('button[data-preset]')) b.addEventListener('click', () => loadPreset(b.dataset.preset));
    dom.applyFix.addEventListener('click', () => {
      const p = presetById(state.presetId);
      if (p.fixed) {
        setSource(p.fixed, 'explicit');
        dom.restoreBug.focus();
      }
    });
    dom.restoreBug.addEventListener('click', () => {
      const p = presetById(state.presetId);
      if (p.buggy) {
        setSource(p.buggy, 'explicit');
        dom.applyFix.focus();
      }
    });
    dom.btnCheck.addEventListener('click', () => {
      scheduleCheck.cancel();
      requestCheck('explicit');
    });
    dom.btnFormat.addEventListener('click', runFormat);
    dom.retry.addEventListener('click', () => {
      sandbox.retry();
      kernel.retry();
      if (!state.checkBusy) requestCheck('explicit');
    });
    document.addEventListener('keydown', (ev) => {
      if (ev.key === 'Enter' && (ev.ctrlKey || ev.metaKey)) {
        ev.preventDefault();
        scheduleCheck.cancel();
        requestCheck('explicit');
      } else if (ev.key === 'Escape') {
        hidePop();
      }
    });

    // instruments
    for (const t of $$('[role="tab"][data-tab]')) {
      t.addEventListener('click', () => selectTab(t.dataset.tab, false, true));
      t.addEventListener('keydown', onTabKey);
    }
    dom.diagPanel.addEventListener('click', onDiagClick);
    dom.irCopy.addEventListener('click', copyIr);
    dom.tamperReset.addEventListener('click', tamperReset);
    dom.tamperByte.addEventListener('click', tamperByte);
    dom.tamperMath.addEventListener('click', tamperMath);
    dom.replaySource.addEventListener('click', replayCurrent);
    dom.certDownload.addEventListener('click', downloadCert);
    dom.certAdopt.addEventListener('click', () => {
      scheduleCheck.cancel();
      requestCheck('explicit');
    });

    const remeasure = () => {
      measureEditor();
      syncScroll();
    };
    window.addEventListener('resize', debounce(remeasure, 120));
    if (document.fonts && document.fonts.ready) document.fonts.ready.then(remeasure).catch(() => {});

    // First paint: initial preset + variant, highlighted, without stealing focus into <textarea>.
    const first = presetById(state.presetId);
    const initialSource = initial.variant === 'fixed' && first.fixed ? first.fixed
      : initial.variant === 'buggy' && first.buggy ? first.buggy : first.source;
    document.body.dataset.preset = first.id;
    dom.input.value = initialSource;
    state.docVersion = 1;
    renderEditor();
    updatePresetUi();
    updateCursorReadout();
    syncUrl();

    if (initial.explicitTab && window.matchMedia && window.matchMedia('(max-width: 1040px)').matches && dom.tabsBar) {
      dom.tabsBar.scrollIntoView({ behavior: 'auto', block: 'start' });
    }

    if (typeof Worker === 'undefined' || typeof WebAssembly === 'undefined') return;
    sandbox = new RpcWorker('sandbox', './sandbox-worker.js', hooks);
    kernel = new RpcWorker('kernel', './kernel-worker.js', hooks);
    updateReady();
    if (sandbox.state === 'failed') hooks.onState(sandbox);
    if (kernel.state === 'failed') hooks.onState(kernel);
    requestCheck('explicit');
    scheduleCaretHover();

    window.rheniumPlayground = {
      presets: PRESETS.map((p) => ({ id: p.id, file: p.file, hasFix: !!p.fixed })),
      snapshot: () => ({
        preset: state.presetId,
        tab: state.activeTab,
        checkCount: state.checkCount,
        stamp: dom.stamp.dataset.state,
        diagnostics: state.diags.length,
        sandbox: sandbox.state,
        kernel: kernel.state,
        certificate: state.cert ? {
          bytes: state.cert.working.length,
          tamper: state.cert.tamper,
          irHash: state.cert.irHash,
          stale: dom.input.value !== state.cert.source,
        } : null,
        gates: dom.gates.dataset.gateResult || '',
      }),
    };
  }

  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init);
  else init();
})();
