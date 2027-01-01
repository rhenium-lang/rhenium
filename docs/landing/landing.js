/* Rhenium landing — interactive engine.
 * Vanilla ES2020, zero dependencies, one same-origin fetch (assets/landing-lsp.jsonl).
 *   · rhenium-lsp hover cards, error-squiggle diagnostics and quick fixes on every Rhenium listing
 *   · WebAudio precision synth (muted by default, explicit toggle, degrades if unavailable)
 *   · Bezier patch-cable engine (code tokens → instruments)
 *   · Exhibits 01–05, TERMINAL | AGENT switchers, WCAG 2.2.2 pauseable hero loop, <dialog> launch film
 * Every number, diagnostic, byte and instruction shown comes from the real toolchain; the moving
 * parts (tape, oscilloscope, packet) animate those facts.
 */
(() => {
  "use strict";

  /* ═════════ utilities ═════════ */
  const $ = (sel, root = document) => root.querySelector(sel);
  const $$ = (sel, root = document) => Array.from(root.querySelectorAll(sel));
  const mq = window.matchMedia ? window.matchMedia("(prefers-reduced-motion: reduce)") : null;
  const reduced = () => Boolean(mq && mq.matches);
  const esc = s => String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
  const wait = ms => new Promise(res => setTimeout(res, reduced() ? Math.min(ms, 30) : ms));
  const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));
  const hex2 = n => n.toString(16).padStart(2, "0");
  const SVGNS = "http://www.w3.org/2000/svg";
  const svgEl = (tag, attrs = {}) => {
    const el = document.createElementNS(SVGNS, tag);
    for (const k in attrs) el.setAttribute(k, attrs[k]);
    return el;
  };

  const liveEl = $("[data-live-announce]");
  function announce(msg) {
    if (!liveEl) return;
    liveEl.textContent = "";
    requestAnimationFrame(() => { liveEl.textContent = msg; });
  }

  function setPressed(btns, pred) {
    btns.forEach(b => b.setAttribute("aria-pressed", String(Boolean(pred(b)))));
  }

  function thunk(stampEl, text, kind) {
    if (!stampEl) return;
    stampEl.textContent = text;
    stampEl.className = "stamp " + kind;
    void stampEl.offsetWidth;
    stampEl.classList.add("thunk");
  }

  /* Arrow-key roving for every role="group" of buttons, including ones rendered later. */
  document.addEventListener("keydown", ev => {
    if (!["ArrowLeft", "ArrowRight", "Home", "End"].includes(ev.key)) return;
    const t = ev.target;
    if (!t || t.tagName !== "BUTTON" || !t.closest) return;
    const group = t.closest('[role="group"]');
    if (!group) return;
    const btns = $$("button:not([disabled])", group);
    const idx = btns.indexOf(t);
    if (idx < 0 || btns.length < 2) return;
    ev.preventDefault();
    let next = idx;
    if (ev.key === "ArrowRight") next = (idx + 1) % btns.length;
    else if (ev.key === "ArrowLeft") next = (idx - 1 + btns.length) % btns.length;
    else if (ev.key === "Home") next = 0;
    else next = btns.length - 1;
    btns[next].focus();
    btns[next].click();
  });

  function copyText(text, btn, idleLabel) {
    const done = (label, ok) => {
      btn.textContent = label;
      btn.classList.toggle("copied", ok);
      announce(ok ? "Copied to clipboard" : "Clipboard unavailable; select the text manually");
      setTimeout(() => { btn.textContent = idleLabel; btn.classList.remove("copied"); }, 1600);
    };
    if (ok_clipboard()) {
      navigator.clipboard.writeText(text).then(() => done("Copied", true)).catch(() => done("Copy failed", false));
      return;
    }
    try {
      const ta = document.createElement("textarea");
      ta.value = text;
      ta.style.position = "fixed";
      ta.style.opacity = "0";
      document.body.appendChild(ta);
      ta.select();
      const ok = document.execCommand("copy");
      document.body.removeChild(ta);
      done(ok ? "Copied" : "Copy failed", ok);
    } catch {
      done("Copy failed", false);
    }
  }
  function ok_clipboard() { return Boolean(navigator.clipboard && window.isSecureContext); }

  function whenVisible(el, cb) {
    if (!("IntersectionObserver" in window)) { cb(true); return; }
    new IntersectionObserver(es => cb(Boolean(es[0] && es[0].isIntersecting)), { threshold: 0.05 }).observe(el);
  }

  /* ═════════ WebAudio precision sound engine (muted by default) ═════════ */
  const Sound = (() => {
    let ctx = null, master = null, noiseBuf = null, on = false;
    const AC = window.AudioContext || window.webkitAudioContext;

    function ensure() {
      if (ctx) return true;
      if (!AC) return false;
      try {
        ctx = new AC();
        master = ctx.createGain();
        master.gain.value = 0.42;
        master.connect(ctx.destination);
        noiseBuf = ctx.createBuffer(1, Math.floor(ctx.sampleRate * 0.6), ctx.sampleRate);
        const d = noiseBuf.getChannelData(0);
        for (let i = 0; i < d.length; i++) d[i] = Math.random() * 2 - 1;
        return true;
      } catch {
        ctx = null;
        return false;
      }
    }
    const live = () => on && ctx && ctx.state !== "closed";

    function noise(t, dur, { type = "bandpass", freq = 1800, q = 1.2, gain = 0.5, sweepTo = 0 } = {}) {
      const src = ctx.createBufferSource();
      src.buffer = noiseBuf;
      const f = ctx.createBiquadFilter();
      f.type = type;
      f.frequency.setValueAtTime(freq, t);
      if (sweepTo) f.frequency.exponentialRampToValueAtTime(sweepTo, t + dur);
      f.Q.value = q;
      const g = ctx.createGain();
      g.gain.setValueAtTime(gain, t);
      g.gain.exponentialRampToValueAtTime(0.0008, t + dur);
      src.connect(f); f.connect(g); g.connect(master);
      src.start(t, Math.random() * 0.3);
      src.stop(t + dur + 0.02);
    }
    function tone(t, dur, { type = "sine", freq = 440, to = 0, gain = 0.3, attack = 0.002 } = {}) {
      const o = ctx.createOscillator();
      o.type = type;
      o.frequency.setValueAtTime(freq, t);
      if (to) o.frequency.exponentialRampToValueAtTime(to, t + dur);
      const g = ctx.createGain();
      g.gain.setValueAtTime(0.0001, t);
      g.gain.exponentialRampToValueAtTime(gain, t + attack);
      g.gain.exponentialRampToValueAtTime(0.0008, t + dur);
      o.connect(g); g.connect(master);
      o.start(t);
      o.stop(t + dur + 0.02);
    }
    const play = fn => (...a) => { if (!live()) return; try { fn(ctx.currentTime + 0.005, ...a); } catch { /* audio is optional */ } };

    const api = {
      available: Boolean(AC),
      isOn: () => on,
      toggle() {
        if (!on) {
          if (!ensure()) return false;
          if (ctx.state === "suspended") ctx.resume().catch(() => {});
          on = true;
          api.relay();
        } else {
          on = false;
        }
        return on;
      },
      /* odometer drum detent: filtered noise tick + woody resonance */
      click: play((t, delay = 0, pitch = 1) => {
        noise(t + delay, 0.022, { type: "highpass", freq: 2600, q: 0.7, gain: 0.22 });
        tone(t + delay, 0.05, { type: "triangle", freq: 920 * pitch, to: 420 * pitch, gain: 0.11 });
      }),
      /* crisp relay snap */
      relay: play(t => {
        noise(t, 0.016, { type: "highpass", freq: 3800, gain: 0.32 });
        tone(t, 0.035, { type: "square", freq: 1500, to: 380, gain: 0.07 });
        noise(t + 0.034, 0.02, { type: "bandpass", freq: 2200, q: 3, gain: 0.14 });
      }),
      /* fault short-circuit buzz */
      buzz: play(t => {
        tone(t, 0.3, { type: "sawtooth", freq: 58, gain: 0.26, attack: 0.004 });
        tone(t, 0.3, { type: "square", freq: 116.5, gain: 0.07, attack: 0.004 });
        noise(t, 0.28, { type: "bandpass", freq: 3400, q: 0.8, gain: 0.16 });
      }),
      /* oscilloscope probe ping — pitch carries the measured iteration count */
      ping: play((t, iters = 16) => {
        tone(t, 0.11, { type: "sine", freq: 300 * Math.pow(2, iters / 8), gain: 0.14 });
      }),
      /* heavy pneumatic latch */
      clunk: play(t => {
        tone(t, 0.2, { type: "sine", freq: 150, to: 48, gain: 0.55, attack: 0.003 });
        noise(t, 0.07, { type: "lowpass", freq: 900, gain: 0.35 });
        noise(t + 0.06, 0.16, { type: "bandpass", freq: 5200, q: 0.6, gain: 0.05, sweepTo: 1200 });
        tone(t + 0.02, 0.28, { type: "triangle", freq: 412, gain: 0.05 });
      }),
      /* blast-door slam */
      slam: play(t => {
        tone(t, 0.42, { type: "sine", freq: 92, to: 30, gain: 0.75, attack: 0.002 });
        noise(t, 0.2, { type: "lowpass", freq: 520, gain: 0.6 });
        tone(t + 0.01, 0.5, { type: "square", freq: 233, to: 220, gain: 0.035 });
        noise(t + 0.12, 0.3, { type: "bandpass", freq: 1400, q: 4, gain: 0.07 });
      }),
      /* PCB jumper snap */
      snap: play((t, up = false) => {
        noise(t, 0.012, { type: "highpass", freq: 5200, gain: 0.3 });
        tone(t, 0.045, { type: "triangle", freq: up ? 1250 : 1900, to: up ? 2100 : 980, gain: 0.12 });
      }),
      chime: play(t => {
        tone(t, 0.5, { type: "sine", freq: 784, gain: 0.12 });
        tone(t + 0.09, 0.6, { type: "sine", freq: 1174.7, gain: 0.1 });
      }),
    };
    return api;
  })();

  function initSoundToggle() {
    const btn = $("[data-sound-toggle]");
    if (!btn) return;
    const label = $("[data-sound-label]", btn) || btn;
    if (!Sound.available) {
      btn.disabled = true;
      label.textContent = "N/A";
      btn.title = "WebAudio is not available in this browser.";
      return;
    }
    btn.addEventListener("click", () => {
      const on = Sound.toggle();
      btn.setAttribute("aria-pressed", String(on));
      label.textContent = on ? "On" : "Off";
      announce(on ? "Instrument sounds on" : "Instrument sounds off");
    });
  }

  /* ═════════ tiny syntax highlighter (Rhenium + C) ═════════
   * Source lines may carry two inline markers:
   *   ⟦e|text⟧      → compiler-error squiggle
   *   ⟦a:id|text⟧   → cable anchor named `id`
   */
  const KW = new Set("module pub requires ensures const secret return for decreases invariant if else export noalias wrapping unsafe while typedef enum extern struct".split(" "));
  const TY = new Set("u8 u16 u32 u64 i64 usize void int bool uint8_t uint32_t int64_t size_t rhenium_checked_status_t".split(" "));
  const TOKEN = /(\/\/.*$|\/\*.*?(?:\*\/|$))|("(?:[^"\\]|\\.)*"|<[a-z_]+\.h>)|(#\s*[a-z]+)|\b(\d\w*)\b|([A-Za-z_]\w*)/g;

  function hlPlain(src, st) {
    let out = "", last = 0, m;
    TOKEN.lastIndex = 0;
    while ((m = TOKEN.exec(src))) {
      out += esc(src.slice(last, m.index));
      last = m.index + m[0].length;
      const tok = esc(m[0]);
      if (m[1]) out += `<span class="c">${tok}</span>`;
      else if (m[2]) out += `<span class="s">${tok}</span>`;
      else if (m[3]) out += `<span class="k">${tok}</span>`;
      else if (m[4]) out += `<span class="n">${tok}</span>`;
      else {
        const id = m[5];
        const isCallee = /^\s*\(/.test(src.slice(last));
        if (KW.has(id) || (id === "c" && st.prev === "export")) out += `<span class="k">${tok}</span>`;
        else if (TY.has(id)) out += `<span class="t">${tok}</span>`;
        else if (isCallee) out += `<span class="f">${tok}</span>`;
        else out += tok;
        st.prev = id;
      }
    }
    return out + esc(src.slice(last));
  }

  const MARK = /\u27e6(e|a:([\w-]+))\|([^\u27e7]*)\u27e7/g;
  function hlLine(src) {
    const st = { prev: "" };
    let out = "", last = 0, m;
    MARK.lastIndex = 0;
    while ((m = MARK.exec(src))) {
      out += hlPlain(src.slice(last, m.index), st);
      const inner = hlPlain(m[3], st);
      out += m[1] === "e" ? `<span class="e" data-anc="err">${inner}</span>` : `<span class="anc" data-anc="${m[2]}">${inner}</span>`;
      last = m.index + m[0].length;
    }
    return out + hlPlain(src.slice(last), st);
  }
  const stripMarks = src => src.replace(MARK, "$3");

  /* lines: Array<string | [string, cls]>; cls ∈ "ok" | "err" | "cm" (whole-line comment)
   * lsp:   { id } ties a Rhenium view to its rhenium-lsp snippet; { note } labels a non-Rhenium view */
  function renderCode(el, lines, selLines, lsp) {
    if (!el) return;
    el.innerHTML = lines.map((ln, i) => {
      const [src, cls = ""] = Array.isArray(ln) ? ln : [ln];
      const sel = selLines && selLines.includes(i + 1) ? " sel" : "";
      const body = cls === "cm" ? `<span class="c">${esc(src)}</span>` : hlLine(src);
      /* one socket per anchor, parked in the empty right-hand gutter (never on a glyph) */
      const ids = Array.from(new Set((body.match(/data-anc="([\w-]+)"/g) || []).map(m => m.slice(10, -1))));
      const ports = ids.map((id, k) => `<i class="port" data-port="${id}" style="--py:${(k - (ids.length - 1) / 2) * 10}px"></i>`).join("");
      return `<div class="cl ${cls === "cm" ? "" : cls}${sel}" data-ln="${i + 1}"><span class="ln">${i + 1}</span><span class="ct">${body}</span>${ports}</div>`;
    }).join("");
    Lsp.track(el, lines, lsp || null);
  }
  /* the patch-cable jack at the end of the source line that carries anchor `id` */
  const portOf = (codeEl, id) => () => $(`.port[data-port="${id}"]`, codeEl);
  const rawCode = lines => lines.map(ln => stripMarks(Array.isArray(ln) ? ln[0] : ln)).join("\n");

  /* ═════════ rhenium-lsp hover cards + diagnostics ═════════
   * assets/landing-lsp.jsonl is generated at build time by rhenium-lsp-annotate: one card per
   * hover result and, per snippet, [start, end, cardId] spans into its source. Spans are applied
   * only when the snippet is byte-identical to the code on screen. Every snippet is ASCII, so
   * UTF-8 byte offsets equal JS string indices.
   * Diagnostics below are the compiler's own output for the three rejected listings.
   */
  const Lsp = (() => {
    const SRC = "assets/landing-lsp.jsonl";
    const TOK = ".rhn-sym, .rhn-diag-tok";
    const DIAGS = {
      x1_0: {
        sev: "error[proof]", loc: "net/frame.rhn:4:10", msg: "cannot establish that '+' does not overflow",
        detail: "operand ranges: 0..18446744073709551615 and 4",
        ce: "off = 18446744073709551612", ceNote: "(2<sup>64</sup> − 4)",
        fixes: [["x1.snap", "Snap odometer to 2<sup>64</sup> − 4", ""], ["x1.fix", "Quick fix: use off &lt;= pkt.len - 4 →", "btn-primary"]],
      },
      x1_1: {
        sev: "error[proof]", loc: "net/frame.rhn:10:18", msg: "cannot establish that index is in bounds",
        ce: "off = 0, pkt.len = 4",
        fixes: [["x1.fix", "Quick fix: read pkt[off + 3] →", "btn-primary"]],
      },
      x2_early: {
        sev: "error[type]", loc: "crypto/mac.rhn:10:13", msg: "cannot branch on 'secret' condition in 'if'",
        note: "use constant-time 'ct_select(cond, a, b)' or 'vselect(mask, a, b)' instead",
        fixes: [["x2.fix", "Quick fix: switch to ct_select →", "btn-primary"]],
      },
    };
    const cards = new Map(), snippets = new Map(), tracked = new Map(), actions = new Map();
    const state = { tok: null, via: "", pinned: false, baseY: 0 };
    let ready = false, pop = null, hideT = 0, switchT = 0, placeRaf = 0, quiet = false;

    /* ── annotation ── */
    /* Wrap [ls, le) of `ct` in a hover span. Spans arrive right-to-left, so the recorded offset of
       every text node stays valid for whatever is still to its left. Highlight spans are kept. */
    function wrapLine(ct, spans) {
      const walker = document.createTreeWalker(ct, NodeFilter.SHOW_TEXT);
      const nodes = [];
      let pos = 0, node;
      while ((node = walker.nextNode())) { nodes.push([node, pos]); pos += node.data.length; }
      for (const [ls, le, cardId] of spans) {
        const hit = nodes.find(([nd, at]) => ls >= at && le <= at + nd.data.length);
        if (!hit) continue; /* a span that straddles two highlight tokens is skipped, never forced */
        const mid = hit[0].splitText(ls - hit[1]);
        mid.splitText(le - ls);
        const wrap = document.createElement("span");
        wrap.className = "rhn-sym";
        wrap.dataset.lspCard = String(cardId);
        wrap.tabIndex = -1;
        mid.parentNode.replaceChild(wrap, mid);
        wrap.appendChild(mid);
      }
    }

    function addSymbols(el, rec) {
      const snip = snippets.get(rec.id);
      if (!snip || snip.code !== rawCode(rec.lines)) return false;
      const rows = $$(".cl", el), src = snip.code.split("\n");
      if (rows.length !== src.length) return false;
      let base = 0;
      src.forEach((text, i) => {
        const ct = $(".ct", rows[i]), end = base + text.length;
        if (ct && ct.textContent === text) {
          const local = snip.spans
            .filter(sp => sp[0] >= base && sp[1] <= end && sp[1] > sp[0] && cards.has(sp[2]))
            .map(sp => [sp[0] - base, sp[1] - base, sp[2]])
            .sort((a, b) => b[0] - a[0]);
          if (local.length) wrapLine(ct, local);
        }
        base = end + 1;
      });
      return Boolean($(".rhn-sym", el));
    }

    function statusOf(el) {
      const col = el.closest ? el.closest(".codecol") : null;
      return col ? $("[data-lsp-status]", col) : null;
    }
    function syncStatus(el, rec) {
      const st = statusOf(el);
      if (!st) return;
      const live = Boolean(rec && rec.syms);
      st.classList.toggle("is-on", live);
      if (live) st.innerHTML = `<i class="lsp-dot" aria-hidden="true"></i><span>rhenium-lsp<span class="lsp-st-x"> · <span class="lsp-hov">hover</span><span class="lsp-tap">tap</span> symbols</span></span>`;
      else if (rec && rec.note) st.innerHTML = `<i class="lsp-dot" aria-hidden="true"></i><span>${esc(rec.note)}</span>`;
      st.hidden = !(live || (rec && rec.note));
    }

    function decorate(el) {
      const rec = tracked.get(el);
      if (!rec) return;
      if (rec.id) {
        if (DIAGS[rec.id] && !rec.diag) {
          rec.diag = true;
          $$("span.e", el).forEach(e => {
            e.classList.add("rhn-diag-tok");
            e.dataset.lspDiag = rec.id;
            e.tabIndex = -1;
          });
        }
        if (ready && !rec.syms) rec.syms = addSymbols(el, rec);
        const toks = $$(TOK, el);
        if (toks.length) {
          el.classList.add("has-lsp");
          const cur = toks.includes(document.activeElement) ? document.activeElement : toks[0];
          toks.forEach(t => { t.tabIndex = t === cur ? 0 : -1; });
        }
      }
      syncStatus(el, rec);
    }

    /* called by renderCode right after it rewrites `el` */
    function track(el, lines, lsp) {
      if (state.tok && !state.tok.isConnected) hide();
      el.classList.remove("has-lsp");
      tracked.set(el, { id: lsp && lsp.id ? lsp.id : "", note: lsp && lsp.note ? lsp.note : "", lines, diag: false, syms: false });
      decorate(el);
    }

    function load() {
      if (typeof fetch !== "function" || location.protocol === "file:") return;
      fetch(SRC, { credentials: "same-origin" })
        .then(r => (r.ok ? r.text() : Promise.reject(new Error("HTTP " + r.status))))
        .then(text => {
          text.split("\n").forEach(line => {
            if (!line.trim()) return;
            let rec;
            try { rec = JSON.parse(line); } catch { return; }
            if (!rec) return;
            if (rec.kind === "card" && typeof rec.sig === "string") cards.set(rec.id, { sig: rec.sig, doc: typeof rec.doc === "string" ? rec.doc : "" });
            else if (rec.kind === "snippet" && typeof rec.code === "string" && Array.isArray(rec.spans)) snippets.set(rec.id, { code: rec.code, spans: rec.spans });
          });
          ready = cards.size > 0 && snippets.size > 0;
          if (ready) tracked.forEach((rec, el) => decorate(el));
        })
        .catch(() => { /* hover cards are an enhancement: the listings and diagnostics stand without them */ });
    }

    /* ── popover ── */
    const inlineCode = s => esc(s).replace(/`([^`]+)`/g, "<code>$1</code>");
    function diagHtml(key) {
      const d = DIAGS[key];
      return `<section class="lsp-sec lsp-diag">
          <p class="lsp-dh"><span class="lsp-sev">${esc(d.sev)}</span><span class="lsp-loc">${esc(d.loc)}</span></p>
          <p class="lsp-msg">${esc(d.msg)}</p>
          ${d.detail ? `<p class="lsp-det">${esc(d.detail)}</p>` : ""}
          ${d.ce ? `<p class="lsp-ce"><span>Counterexample</span><b>${esc(d.ce)}</b>${d.ceNote ? ` <i>${d.ceNote}</i>` : ""}</p>` : ""}
          ${d.note ? `<p class="lsp-det">= note: ${esc(d.note)}</p>` : ""}
          <p class="lsp-fix">${d.fixes.map(f => `<button class="btn ${f[2]}" type="button" data-lsp-fix="${f[0]}">${f[1]}</button>`).join("")}</p>
        </section>`;
    }
    function symHtml(id) {
      const c = cards.get(id);
      return `<section class="lsp-sec lsp-card">
          <pre class="lsp-sig">${c.sig.split("\n").map(hlLine).join("\n")}</pre>
          ${c.doc ? `<p class="lsp-doc">${inlineCode(c.doc)}</p>` : ""}
          <p class="lsp-tag">rhenium-lsp</p>
        </section>`;
    }

    function ensurePop() {
      if (pop) return;
      pop = document.createElement("div");
      pop.className = "lsp-pop";
      pop.id = "lsp-pop";
      pop.setAttribute("role", "dialog");
      pop.setAttribute("aria-label", "rhenium-lsp details");
      pop.hidden = true;
      document.body.appendChild(pop);
      pop.addEventListener("pointerenter", () => { clearTimeout(hideT); clearTimeout(switchT); });
      pop.addEventListener("pointerleave", ev => { if (ev.pointerType !== "touch") scheduleHide(); });
      pop.addEventListener("click", onPopClick);
      pop.addEventListener("keydown", onPopKey);
    }

    /* below the token, flipped above when there is more room there; always inside the viewport */
    function place() {
      if (!pop || pop.hidden || !state.tok) return;
      const rects = state.tok.getClientRects();
      if (!rects.length) { hide(); return; }
      const first = rects[0], last = rects[rects.length - 1];
      const vw = Math.min(window.innerWidth, document.documentElement.clientWidth || window.innerWidth), vh = window.innerHeight;
      if (last.bottom < 0 || first.top > vh) { hide(); return; }
      pop.style.width = "";
      pop.style.maxHeight = "";
      pop.style.left = "0px";
      pop.style.top = "0px";
      const pw = Math.min(Math.ceil(pop.getBoundingClientRect().width) + 2, vw - 24);
      pop.style.width = pw + "px"; /* freeze the measured width so moving right cannot re-wrap it */
      let ph = pop.offsetHeight;
      const GAP = 6, below = vh - last.bottom - GAP - 8, above = first.top - GAP - 8;
      const up = ph > below && above > below;
      const room = Math.max(96, up ? above : below);
      if (ph > room) { pop.style.maxHeight = room + "px"; ph = room; }
      const left = clamp(first.left - 12, 12, Math.max(12, vw - pw - 12));
      const top = up ? first.top - GAP - ph : last.bottom + GAP;
      pop.style.left = Math.round(left) + "px";
      pop.style.top = Math.round(clamp(top, 8, Math.max(8, vh - ph - 8))) + "px";
    }

    function show(tok, via) {
      clearTimeout(hideT);
      clearTimeout(switchT);
      if (state.tok === tok && pop && !pop.hidden) return;
      const diagTok = tok.closest(".rhn-diag-tok");
      const diagKey = diagTok && DIAGS[diagTok.dataset.lspDiag] ? diagTok.dataset.lspDiag : "";
      const cardId = tok.classList.contains("rhn-sym") ? Number(tok.dataset.lspCard) : NaN;
      const html = (diagKey ? diagHtml(diagKey) : "") + (cards.has(cardId) ? symHtml(cardId) : "");
      if (!html) return;
      ensurePop();
      if (state.tok) release(state.tok);
      pop.innerHTML = html;
      pop.className = "lsp-pop" + (diagKey ? " is-diag" : "");
      pop.scrollTop = 0;
      pop.hidden = false;
      state.tok = tok;
      state.via = via;
      state.pinned = via === "click";
      state.baseY = window.scrollY;
      tok.classList.add("is-open");
      tok.setAttribute("aria-describedby", "lsp-pop");
      place();
    }
    function release(tok) {
      tok.classList.remove("is-open");
      tok.removeAttribute("aria-describedby");
    }
    function hide() {
      clearTimeout(hideT);
      clearTimeout(switchT);
      if (state.tok) release(state.tok);
      state.tok = null;
      state.pinned = false;
      if (pop) pop.hidden = true;
    }
    /* 160 ms of grace so the pointer can cross the gap from a token onto its card */
    function scheduleHide() {
      clearTimeout(hideT);
      hideT = setTimeout(() => {
        if (!state.tok || state.pinned) return;
        const act = document.activeElement;
        if (pop && pop.contains(act)) return;
        if (state.via === "focus" && act === state.tok) return;
        hide();
      }, 160);
    }
    /* focus a token without re-opening its card */
    function focusQuiet(tok) {
      quiet = true;
      try { tok.focus({ preventScroll: true }); } catch { /* focus is best-effort */ }
      quiet = false;
    }
    function tokOf(ev) {
      const t = ev.target;
      const tok = t && t.closest ? t.closest(TOK) : null;
      return tok && tok.closest(".code") ? tok : null;
    }

    function onPopClick(ev) {
      const b = ev.target.closest ? ev.target.closest("[data-lsp-fix]") : null;
      if (!b) return;
      const fn = actions.get(b.dataset.lspFix);
      const tok = state.tok, code = tok ? tok.closest(".code") : null;
      const hadFocus = pop.contains(document.activeElement);
      hide();
      if (!fn) return;
      let res = null;
      try { res = fn() || null; } catch (err) {
        if (window.console && console.warn) console.warn("[rhenium] quick fix failed:", err);
        return;
      }
      if (!res || !res.sounded) Sound.clunk();
      if (res && res.say) announce(res.say);
      /* the fix usually re-renders the listing: keep keyboard focus inside it */
      if (hadFocus && code) {
        const next = tok.isConnected ? tok : $$(TOK, code).find(t => t.tabIndex === 0);
        if (next) focusQuiet(next);
      }
    }
    /* Tab past either end of the card's buttons returns to the token it describes */
    function onPopKey(ev) {
      if (ev.key !== "Tab" || !state.tok) return;
      const btns = $$("button", pop);
      if (!btns.length) return;
      const edge = ev.shiftKey ? btns[0] : btns[btns.length - 1];
      if (document.activeElement !== edge) return;
      ev.preventDefault();
      focusQuiet(state.tok);
    }

    function bind() {
      document.addEventListener("pointerover", ev => {
        if (ev.pointerType === "touch") return;
        const tok = tokOf(ev);
        if (!tok) return;
        clearTimeout(switchT);
        if (state.tok === tok) { clearTimeout(hideT); return; }
        if (!state.tok) { show(tok, "hover"); return; }
        if (state.pinned) return;
        /* a card is already open: wait a beat so crossing other tokens on the way to it does not swap it */
        switchT = setTimeout(() => show(tok, "hover"), 110);
      });
      document.addEventListener("pointerout", ev => {
        if (ev.pointerType === "touch" || !tokOf(ev)) return;
        clearTimeout(switchT);
        const to = ev.relatedTarget;
        if (to && pop && pop.contains(to)) return;
        if (to && state.tok && state.tok.contains(to)) return;
        scheduleHide();
      });
      document.addEventListener("click", ev => {
        if (pop && pop.contains(ev.target)) return;
        const tok = tokOf(ev);
        if (!tok) { if (state.tok) hide(); return; }
        if (state.tok === tok && state.pinned) { hide(); return; }
        show(tok, "click");
        clearTimeout(hideT);
        state.via = "click";
        state.pinned = true;
      });
      document.addEventListener("focusin", ev => {
        const tok = tokOf(ev);
        if (tok) {
          $$(TOK, tok.closest(".code")).forEach(t => { t.tabIndex = t === tok ? 0 : -1; });
          if (!quiet) show(tok, "focus");
          return;
        }
        if (pop && pop.contains(ev.target)) return;
        if (state.tok && state.via !== "hover") hide();
      });
      document.addEventListener("keydown", ev => {
        if (ev.key === "Escape") {
          if (!state.tok || !pop || pop.hidden) return;
          const tok = state.tok, inPop = pop.contains(document.activeElement);
          hide();
          if (inPop) focusQuiet(tok);
          return;
        }
        if (ev.altKey || ev.ctrlKey || ev.metaKey) return;
        const tok = tokOf(ev);
        if (!tok || ev.target !== tok) return;
        if (["ArrowLeft", "ArrowRight", "Home", "End"].includes(ev.key)) {
          const toks = $$(TOK, tok.closest(".code")), i = toks.indexOf(tok);
          const j = ev.key === "ArrowRight" ? Math.min(i + 1, toks.length - 1) : ev.key === "ArrowLeft" ? Math.max(i - 1, 0) : ev.key === "Home" ? 0 : toks.length - 1;
          ev.preventDefault();
          if (j !== i) toks[j].focus();
        } else if (ev.key === "Enter" || ev.key === " ") {
          /* Enter steps into the card's quick fixes; on a plain symbol it just (re)opens the card */
          ev.preventDefault();
          show(tok, "focus");
          const b = pop && !pop.hidden ? $("button", pop) : null;
          if (b) b.focus();
        }
      });
      const onScroll = ev => {
        if (!state.tok || !pop || pop.hidden) return;
        if (ev.target && ev.target.nodeType === 1 && pop.contains(ev.target)) return;
        if (state.via !== "focus" && Math.abs(window.scrollY - state.baseY) > 48) { hide(); return; }
        if (!placeRaf) placeRaf = requestAnimationFrame(() => { placeRaf = 0; place(); });
      };
      window.addEventListener("scroll", onScroll, { passive: true, capture: true });
      window.addEventListener("resize", hide);
    }

    return { track, load, bind, action: (id, fn) => actions.set(id, fn) };
  })();

  /* ═════════ Bezier patch-cable engine ═════════ */
  class Cables {
    constructor(stage, { wideOnly = false } = {}) {
      this.stage = stage;
      this.items = new Map();
      this.svg = svgEl("svg", { class: "cables" + (wideOnly ? " wide-only" : ""), "aria-hidden": "true", focusable: "false" });
      stage.appendChild(this.svg);
      this._raf = 0;
      const relayout = () => this.schedule();
      if ("ResizeObserver" in window) new ResizeObserver(relayout).observe(stage);
      window.addEventListener("resize", relayout);
      if (document.fonts && document.fonts.ready) document.fonts.ready.then(relayout).catch(() => {});
      window.addEventListener("load", relayout);
    }

    /* opts: { from: () => Element, to: () => Element, cls, loose, dead, fromSide, toSide } */
    set(id, opts) {
      let it = this.items.get(id);
      if (!it) {
        const g = svgEl("g", { class: "cg" });
        it = { g, path: svgEl("path", { class: "cable" }), flow: svgEl("path", { class: "cable-flow" }), c0: svgEl("circle", { class: "cap", r: 3.5 }), c1: svgEl("circle", { class: "cap", r: 5 }), u: opts.loose ? 1 : 0, anim: 0 };
        g.append(it.path, it.flow, it.c0, it.c1);
        this.svg.appendChild(g);
        this.items.set(id, it);
      }
      const wasLoose = Boolean(it.loose);
      Object.assign(it, { from: opts.from, to: opts.to, cls: opts.cls || "", loose: Boolean(opts.loose), dead: Boolean(opts.dead), fromSide: opts.fromSide, toSide: opts.toSide });
      it.g.setAttribute("class", `cg ${it.cls}${it.loose ? " is-loose" : ""}${it.dead ? " is-dead" : ""}`);
      if (wasLoose !== it.loose) this._animate(it, it.loose ? 1 : 0);
      this.schedule();
      return it;
    }
    remove(id) {
      const it = this.items.get(id);
      if (!it) return;
      cancelAnimationFrame(it.anim);
      it.g.remove();
      this.items.delete(id);
    }
    keep(ids) { for (const id of Array.from(this.items.keys())) if (!ids.includes(id)) this.remove(id); }

    _animate(it, target) {
      cancelAnimationFrame(it.anim);
      if (reduced()) { it.u = target; return; }
      const from = it.u, t0 = performance.now(), dur = 620;
      const back = x => { const c1 = 1.70158, c3 = c1 + 1; return 1 + c3 * Math.pow(x - 1, 3) + c1 * Math.pow(x - 1, 2); };
      const step = now => {
        const x = clamp((now - t0) / dur, 0, 1);
        it.u = from + (target - from) * back(x);
        this._draw(it);
        if (x < 1) it.anim = requestAnimationFrame(step);
      };
      it.anim = requestAnimationFrame(step);
    }

    schedule() {
      if (this._raf) return;
      this._raf = requestAnimationFrame(() => { this._raf = 0; this.layout(); });
    }
    layout() { this.items.forEach(it => this._draw(it)); }

    _draw(it) {
      const a = it.from && it.from(), b = it.to && it.to();
      const hide = () => { it.g.style.display = "none"; };
      if (!a || !b || !a.getBoundingClientRect) return hide();
      const S = this.stage.getBoundingClientRect();
      const ra = a.getBoundingClientRect(), rb = b.getBoundingClientRect();
      if ((!ra.width && !ra.height) || (!rb.width && !rb.height)) return hide();
      it.g.style.display = "";
      let fs = it.fromSide, ts = it.toSide;
      if (!fs || !ts) {
        if (rb.left >= ra.right - 2) { fs = fs || "r"; ts = ts || "l"; }
        else if (rb.top >= ra.bottom - 2) { fs = fs || "b"; ts = ts || "t"; }
        else if (rb.right <= ra.left + 2) { fs = fs || "l"; ts = ts || "r"; }
        else { fs = fs || "t"; ts = ts || "b"; }
      }
      const pt = (r, side) => {
        const cx = r.left + r.width / 2 - S.left, cy = r.top + r.height / 2 - S.top;
        if (side === "l") return [r.left - S.left, cy, -1, 0];
        if (side === "r") return [r.right - S.left, cy, 1, 0];
        if (side === "t") return [cx, r.top - S.top, 0, -1];
        if (side === "b") return [cx, r.bottom - S.top, 0, 1];
        return [cx, cy, 0, 0];
      };
      const [x0, y0, dx0, dy0] = pt(ra, fs);
      let [x1, y1, dx1, dy1] = pt(rb, ts);
      const dist = Math.hypot(x1 - x0, y1 - y0);
      let k = Math.max(30, dist * 0.45);
      /* keep every wire inside the channel between its two sockets */
      if (dx0 && dx1) k = Math.min(k, Math.max(18, Math.abs(x1 - x0) * 0.8));
      if (dy0 && dy1) k = Math.min(k, Math.max(10, Math.abs(y1 - y0) * 0.8));
      let c2x = x1 + dx1 * k, c2y = y1 + dy1 * k;
      const u = it.u;
      if (u !== 0) {
        /* unplugged: the free end backs out of the socket and droops under gravity */
        const ex = x1 + dx1 * 26 * u + (dx1 === 0 ? 26 * u : 0), ey = y1 + dy1 * 20 * u + 9 * u;
        c2x += (ex - x1) * 0.6; c2y += (ey - y1) * 0.2 - 6 * u;
        x1 = ex; y1 = ey;
      }
      const d = `M${x0.toFixed(1)},${y0.toFixed(1)} C${(x0 + dx0 * k).toFixed(1)},${(y0 + dy0 * k).toFixed(1)} ${c2x.toFixed(1)},${c2y.toFixed(1)} ${x1.toFixed(1)},${y1.toFixed(1)}`;
      it.path.setAttribute("d", d);
      it.flow.setAttribute("d", d);
      it.c0.setAttribute("cx", x0); it.c0.setAttribute("cy", y0);
      it.c1.setAttribute("cx", x1); it.c1.setAttribute("cy", y1);
    }

    /* Send a luminous pulse down one cable. Resolves when it arrives. */
    pulse(id, ms = 700) {
      const it = this.items.get(id);
      return new Promise(res => {
        if (!it || reduced() || it.g.style.display === "none" || getComputedStyle(it.g).display === "none" || typeof it.path.getTotalLength !== "function") { setTimeout(res, reduced() ? 0 : 120); return; }
        let len = 0;
        try { len = it.path.getTotalLength(); } catch { len = 0; }
        if (!len) { setTimeout(res, 120); return; }
        const dot = svgEl("circle", { class: "pulse-dot", r: 6 });
        this.svg.appendChild(dot);
        const t0 = performance.now();
        const step = now => {
          const x = clamp((now - t0) / ms, 0, 1);
          const e = x < 0.5 ? 2 * x * x : 1 - Math.pow(-2 * x + 2, 2) / 2;
          let p;
          try { p = it.path.getPointAtLength(len * e); } catch { p = null; }
          if (p) { dot.setAttribute("cx", p.x); dot.setAttribute("cy", p.y); }
          if (x < 1 && p) requestAnimationFrame(step);
          else { dot.remove(); res(); }
        };
        requestAnimationFrame(step);
      });
    }
  }

  /* ═════════ TERMINAL | AGENT install switchers (synced, Terminal default) ═════════ */
  function initInstallSwitchers() {
    const COMMANDS = {
      terminal: { prompt: "$", text: 'git clone https://github.com/rhenium-lang/rhenium && cd rhenium && make -j"$(nproc 2>/dev/null || sysctl -n hw.ncpu)" && ./build/bin/rheniumc --check examples/gcd.rhn' },
      agent: { prompt: "›", text: "Clone https://github.com/rhenium-lang/rhenium, read .agents/skills/rhenium/SKILL.md, build the compiler, and verify examples/gcd.rhn." },
    };
    const boxes = $$("[data-install-box]");
    if (!boxes.length) return;
    boxes.forEach(b => b.classList.add("is-live"));
    let mode = "terminal";
    try {
      const saved = localStorage.getItem("rhn.installMode");
      if (saved === "agent" || saved === "terminal") mode = saved;
    } catch { /* storage is optional */ }

    function renderAll() {
      const cfg = COMMANDS[mode];
      boxes.forEach(box => {
        setPressed($$("[data-inst-tab]", box), b => b.dataset.instTab === mode);
        const p = $("[data-inst-prompt]", box), c = $("[data-inst-code]", box);
        if (p) p.textContent = cfg.prompt;
        if (c) c.textContent = cfg.text;
      });
    }
    boxes.forEach(box => {
      $$("[data-inst-tab]", box).forEach(btn => btn.addEventListener("click", () => {
        if (mode === btn.dataset.instTab) return;
        mode = btn.dataset.instTab;
        try { localStorage.setItem("rhn.installMode", mode); } catch { /* optional */ }
        renderAll();
        Sound.relay();
        announce(mode === "agent" ? "Switched to coding agent prompt" : "Switched to terminal build command");
      }));
      const copyBtn = $("[data-inst-copy]", box);
      if (copyBtn) copyBtn.addEventListener("click", () => copyText(COMMANDS[mode].text, copyBtn, "Copy"));
    });
    renderAll();
  }

  /* ═════════ hero proof-to-assembly loop (pauseable, reduced-motion & Save-Data aware) + 60s film modal ═════════ */
  function initFilmPlayer() {
    const heroVideo = $("video[data-hero-loop]");
    const loopBtn = $("[data-loop-toggle]");
    const saveData = Boolean(navigator.connection && navigator.connection.saveData);
    let userPaused = reduced() || saveData;
    let inView = true;
    const modal = $("[data-film-modal]");
    const modalVideo = modal ? $("[data-modal-video]", modal) : null;

    function syncLoopBtn() {
      if (!loopBtn) return;
      loopBtn.setAttribute("aria-pressed", String(userPaused));
      loopBtn.textContent = userPaused ? "Play" : "Pause";
      loopBtn.setAttribute("aria-label", userPaused ? "Play background loop" : "Pause background loop");
    }
    function ensureSources() {
      if (!heroVideo || heroVideo.dataset.loaded) return;
      heroVideo.dataset.loaded = "1";
      $$("source[data-src]", heroVideo).forEach(s => { s.src = s.dataset.src; });
      heroVideo.load();
    }
    function updateLoop() {
      if (!heroVideo) return;
      if (userPaused || !inView || (modal && modal.open)) heroVideo.pause();
      else {
        ensureSources();
        const p = heroVideo.play();
        if (p && p.catch) p.catch(() => {});
      }
    }
    if (heroVideo) {
      updateLoop();
      whenVisible(heroVideo, v => { inView = v; updateLoop(); });
    }
    if (loopBtn) {
      syncLoopBtn();
      loopBtn.addEventListener("click", () => {
        userPaused = !userPaused;
        syncLoopBtn();
        updateLoop();
        announce(userPaused ? "Background loop paused" : "Background loop playing");
      });
    }
    if (!modal || !modalVideo) return;

    const FILM = "assets/media/rhenium-launch-60s.mp4";
    function playFilm() {
      if (modalVideo.getAttribute("src") !== FILM) {
        modalVideo.src = FILM;
        modalVideo.load();
      }
      const p = modalVideo.play();
      if (p && p.catch) p.catch(() => {});
    }
    function closeFilm() {
      modalVideo.pause();
      if (modal.open) modal.close();
      updateLoop();
    }
    $$("[data-open-film]").forEach(el => el.addEventListener("click", ev => {
      if (typeof modal.showModal !== "function") return; /* plain link fallback */
      ev.preventDefault();
      if (heroVideo) heroVideo.pause();
      modal.showModal();
      playFilm();
    }));
    const closeBtn = $("[data-film-close]", modal);
    if (closeBtn) closeBtn.addEventListener("click", closeFilm);
    modal.addEventListener("close", () => { modalVideo.pause(); updateLoop(); });
    modal.addEventListener("click", ev => {
      if (ev.target !== modal) return;
      const r = modal.getBoundingClientRect();
      if (ev.clientX < r.left || ev.clientX > r.right || ev.clientY < r.top || ev.clientY > r.bottom) closeFilm();
    });
  }

  /* ═════════ EXHIBIT 01 — 64-bit wraparound odometer & live memory tape ═════════ */
  class Odometer {
    constructor(el) {
      this.el = el;
      this.pos = [];
      this.strips = [];
      this.timer = 0;
      const glyphs = Array.from({ length: 48 }, (_, i) => `<span>${(i % 16).toString(16).toUpperCase()}</span>`).join("");
      el.innerHTML = Array.from({ length: 16 }, (_, i) => `<span class="wh${i && i % 4 === 0 ? " g" : ""}"><span class="wh-s snap">${glyphs}</span></span>`).join("");
      this.strips = $$(".wh-s", el);
      this.strips.forEach((s, i) => { this.pos[i] = 16; this._apply(i); });
    }
    _apply(i) { this.strips[i].style.transform = `translateY(${-this.pos[i] * 1.7}em)`; }
    _normalize() {
      clearTimeout(this.timer);
      this.timer = 0;
      this.strips.forEach((s, i) => {
        s.classList.add("snap");
        s.style.transitionDelay = "0s";
        this.pos[i] = 16 + (((this.pos[i] % 16) + 16) % 16);
        this._apply(i);
      });
      void this.el.offsetWidth;
    }
    /* hex: 16 uppercase hex digits. Returns the number of drums that turned. */
    set(hex, animate = true) {
      this._normalize();
      let turned = 0;
      for (let i = 0; i < 16; i++) {
        const d = parseInt(hex[i], 16);
        const base = this.pos[i] % 16;
        if (d === base) continue;
        const fwd = (d - base + 16) % 16;
        this.pos[i] += fwd <= 8 ? fwd : fwd - 16;
        const s = this.strips[i];
        if (animate && !reduced()) {
          s.classList.remove("snap");
          s.style.transitionDelay = `${(15 - i) * 16}ms`;
        }
        this._apply(i);
        turned++;
      }
      if (turned && animate) this.timer = setTimeout(() => this._normalize(), 900);
      this.el.setAttribute("aria-label", "0x" + hex.replace(/(.{4})(?=.)/g, "$1_"));
      return turned;
    }
  }

  function initExhibit01() {
    const root = $("[data-x1]");
    if (!root || typeof BigInt !== "function") return null;
    const stage = $("[data-x1-stage]", root), codeEl = $("[data-x1-code]", root), dieEl = $("[data-x1-die]", root);
    const diagEl = $("[data-x1-diag]", root), benchEl = $("[data-x1-bench]", root), stampEl = $("[data-x1-stamp]", root);
    const cmdEl = $("[data-x1-cmd]", root), copyBtn = $("[data-x1-copy]", root), tabs = $$("[data-x1-mode]", root);
    if (!stage || !codeEl || !dieEl || !benchEl) return null;
    codeEl.classList.add("wired");

    const M = 1n << 64n, CE = M - 4n;
    const SIG = "pub u32 read_be32(const u8[] \u27e6a:pkt|pkt\u27e7, usize \u27e6a:off|off\u27e7)";
    const BODY = n => [
      "{",
      "    u32 b0 = u32(pkt[off]);",
      "    u32 b1 = u32(pkt[off + 1]);",
      "    u32 b2 = u32(pkt[off + 2]);",
      n === 4 ? ["    u32 b3 = u32(\u27e6e|pkt[off + 4]\u27e7); // off-by-one", "err"] : "    u32 b3 = u32(pkt[off + 3]);",
      "    return (b0 << 24) | (b1 << 16) | (b2 << 8) | b3;",
      "}",
    ];
    const MODES = [
      {
        stamp: ["REJECTED · exit 1", "err"], len: 16, reads: [0, 1, 2, 3], limit: null,
        say: "Step 1 of 3: buggy guard, rejected",
        cmd: "rheniumc --check net/frame.rhn",
        lines: ["module net.frame;", "", SIG, ["requires \u27e6e|off + 4\u27e7 <= pkt.len", "err"], ...BODY(3)],
        diag: `<p class="diag-l">frame.rhn:4:10: error[proof]: cannot establish that '+' does not overflow</p>
          <p class="diag-n">inferred operand ranges are 0..18446744073709551615 and 4</p>
          <p class="diag-ce">SMT counterexample: <b>off = 18446744073709551612</b> (0xFFFF_FFFF_FFFF_FFFC = 2<sup>64</sup> − 4)</p>
          <p class="diag-s">Adding 4 wraps to 0 (mod 2<sup>64</sup>), so an unchecked guard would pass while the access is outside the slice. Try it on the tape below.</p>`,
      },
      {
        stamp: ["REJECTED · exit 1", "err"], len: 4, reads: [0, 1, 2, 4], limit: 0n,
        say: "Step 2 of 3: off-by-one read, rejected",
        cmd: "rheniumc --check net/frame.rhn",
        lines: ["module net.frame;", "", SIG, ["requires pkt.len >= 4", "ok"], ["requires off <= pkt.len - 4", "ok"], ...BODY(4)],
        diag: `<p class="diag-l">frame.rhn:10:18: error[proof]: cannot establish that index is in bounds</p>
          <p class="diag-ce">SMT counterexample: <b>off = 0, pkt.len = 4</b></p>
          <p class="diag-s">A 4-byte slice ends at index 3; <code>pkt[4]</code> reads one past the wall. The contract is right now — the body isn't.</p>`,
      },
      {
        stamp: ["PROVED · exit 0", "ok"], len: 16, reads: [0, 1, 2, 3], limit: 12n,
        say: "Step 3 of 3: proved, three instructions, six bytes",
        cmd: "rheniumc --check net/frame.rhn && rheniumc -O2 --target=x86_64-unknown-linux-gnu --emit-obj=frame.o net/frame.rhn",
        lines: ["module net.frame;", "", SIG, ["requires pkt.len >= 4", "ok"], ["requires \u27e6a:req|off <= pkt.len - 4\u27e7", "ok"], ...BODY(3)],
        diag: "",
      },
    ];

    let mode = 2, off = 0n, wasFault = false, unplugTimer = 0, ghostTimer = 0;
    const cables = new Cables(stage, { wideOnly: true });

    /* ── bench: odometers, guard lamp, tape ── */
    const cellsHtml = Array.from({ length: 24 }, (_, i) => `<span class="tc" data-p="${i - 4}"><i class="${(i - 4) % 4 ? "minor" : ""}">${i - 4}</i></span>`).join("");
    benchEl.innerHTML = `
      <div class="bench-top">
        <div class="odo-block">
          <div class="odo-row"><span class="odo-lbl">off</span><div class="odo" data-odo="off" role="img"></div><span class="odo-note" data-off-dec></span></div>
          <div class="odo-row"><span class="odo-lbl">off + 4</span><div class="odo" data-odo="sum" role="img"></div><span class="odo-note">mod 2<sup>64</sup></span></div>
        </div>
        <div class="guard" data-guard>
          <p class="lamprow" data-lamp="guard"><span class="lamp" aria-hidden="true"></span><span class="lamp-k" data-lk></span><b class="lamp-v" data-lv></b></p>
          <p class="lamprow" data-lamp="access"><span class="lamp" aria-hidden="true"></span><span class="lamp-k">Access</span><b class="lamp-v" data-lv></b></p>
          <p class="guard-eq" data-guard-t></p>
        </div>
      </div>
      <div class="btnrow x1-ctl">
        <button class="btn btn-primary" type="button" data-x1-snap>Snap to SMT counterexample (2<sup>64</sup> − 4)</button>
        <button class="btn" type="button" data-x1-step>Step +1</button>
        <button class="btn" type="button" data-x1-zero>Reset off = 0</button>
        <label class="sr-only" for="x1-range">Offset argument off</label>
        <span class="slider"><input id="x1-range" type="range" min="0" max="20" step="1" value="0">
          <span class="slider-scale" aria-hidden="true"><span>0..16</span><span class="brk">⋯ jump ⋯</span><span>2<sup>64</sup>−4..2<sup>64</sup>−1</span></span></span>
      </div>
      <div class="tape-wrap">
        <div class="tape" data-tape>${cellsHtml}<div class="head" data-head title="Drag me"><span class="head-l" data-head-l></span></div></div>
        <div class="tape-legend"><span class="z">◀ Outside slice</span><span data-tape-mid></span><span class="z">Outside slice ▶</span></div>
      </div>
      <p class="readout" data-readout aria-live="polite"></p>`;
    const odoOff = new Odometer($('[data-odo="off"]', benchEl)), odoSum = new Odometer($('[data-odo="sum"]', benchEl));
    const decEl = $("[data-off-dec]", benchEl), guardEl = $("[data-guard]", benchEl), guardT = $("[data-guard-t]", benchEl);
    const tape = $("[data-tape]", benchEl), head = $("[data-head]", benchEl), headL = $("[data-head-l]", benchEl);
    const cells = $$(".tc", tape), midEl = $("[data-tape-mid]", benchEl), readout = $("[data-readout]", benchEl);
    const range = $("#x1-range", benchEl), stepBtn = $("[data-x1-step]", benchEl);
    const lampG = $('[data-lamp="guard"]', benchEl), lampA = $('[data-lamp="access"]', benchEl);
    const setLamp = (row, state, text, key) => {
      row.className = "lamprow " + state;
      $("[data-lv]", row).textContent = text;
      if (key) $("[data-lk]", row).textContent = key;
    };

    const hex16 = v => v.toString(16).toUpperCase().padStart(16, "0");
    const posOf = v => (v <= 16n ? Number(v) : v >= CE ? Number(v - M) : 16);
    const offOfPos = p => (p < 0 ? M + BigInt(p) : BigInt(p));
    const sliderOf = v => (v <= 16n ? Number(v) : v >= CE ? Number(v - CE) + 17 : 16);
    const offOfSlider = s => (s <= 16 ? BigInt(s) : CE + BigInt(s - 17));

    function sparks(leftPct) {
      if (reduced()) return;
      for (let i = 0; i < 14; i++) {
        const sp = document.createElement("i");
        sp.className = "spark";
        sp.style.left = `calc(${leftPct}% + ${Math.random() * 30 - 15}px)`;
        sp.style.top = `${Math.random() * 40}px`;
        sp.style.setProperty("--dx", `${Math.random() * 120 - 60}px`);
        sp.style.setProperty("--dy", `${-20 - Math.random() * 70}px`);
        sp.style.animationDelay = `${Math.random() * 180}ms`;
        tape.appendChild(sp);
        setTimeout(() => sp.remove(), 1100);
      }
    }
    function shake() {
      tape.classList.remove("shake");
      void tape.offsetWidth;
      tape.classList.add("shake");
    }

    function renderBench(animate, note, rejected) {
      const cfg = MODES[mode], LEN = cfg.len;
      const sum = (off + 4n) % M;
      const wrapped = off >= CE;
      const far = off > 16n && !wrapped;
      const p = posOf(off);

      const turned = odoOff.set(hex16(off), animate) + odoSum.set(hex16(sum), animate);
      if (animate) for (let i = 0; i < Math.min(turned, 7); i++) Sound.click(i * 0.028, 1 + i * 0.04);
      odoSum.el.classList.toggle("wrapped", wrapped);
      decEl.innerHTML = `= ${off.toString()}${off === CE ? " (2<sup>64</sup> − 4)" : ""}`;
      range.value = String(sliderOf(off));
      range.setAttribute("aria-valuetext", `off = ${off.toString()}`);

      /* two separate lamps: did the guard / contract let the call through, and is the access inside the slice? */
      let state; /* ok | block | fooled | bad */
      if (mode === 0) {
        const pass = sum <= BigInt(LEN);
        state = !pass ? "block" : wrapped ? "fooled" : "ok";
        guardEl.className = "guard " + (state === "block" ? "block" : state === "fooled" ? "fooled" : "pass");
        setLamp(lampG, state === "block" ? "off" : state === "fooled" ? "warn" : "ok", state === "block" ? "BLOCKED" : state === "fooled" ? "PASSED (fooled!)" : "PASSED", "Guard");
        setLamp(lampA, state === "block" ? "off" : state === "fooled" ? "bad" : "ok", state === "block" ? "NOT EXECUTED" : state === "fooled" ? "OUTSIDE SLICE" : "IN BOUNDS");
        guardT.innerHTML = `unchecked guard <code>off + 4 &lt;= pkt.len</code> → <b>${sum.toString()} &lt;= ${LEN}</b>`;
      } else if (mode === 1) {
        state = "bad";
        guardEl.className = "guard pass";
        setLamp(lampG, "ok", "HOLDS", "Contract");
        setLamp(lampA, "bad", "OUTSIDE SLICE");
        guardT.innerHTML = `contract <code>off &lt;= pkt.len - 4</code> → <b>${off.toString()} &lt;= ${LEN - 4}</b> · the body reads <code>pkt[off + 4]</code>`;
      } else {
        state = rejected ? "block" : "ok";
        guardEl.className = "guard " + (rejected ? "held" : "pass");
        setLamp(lampG, rejected ? "warn" : "ok", rejected ? "CALLER REJECTED AT COMPILE TIME" : "PROVED", "Contract");
        setLamp(lampA, rejected ? "off" : "ok", rejected ? "NOT EXECUTED (clamped to valid)" : "IN BOUNDS");
        guardT.innerHTML = `contract <code>off &lt;= pkt.len - 4</code> → <b>${off.toString()} &lt;= ${LEN - 4}</b> · proved at every Rhenium call site`;
      }

      /* tape */
      midEl.textContent = `pkt[0 .. ${LEN})  ·  pkt.len = ${LEN}`;
      const touched = new Map();
      cfg.reads.forEach(k => {
        const c = p + k;
        const inBuf = c >= 0 && c < LEN && !far;
        let cls;
        if (state === "block") cls = "rd-ghost";
        else if (state === "fooled") cls = inBuf ? "rd-ghost" : "rd-bad";
        else cls = inBuf ? "rd-ok" : "rd-bad";
        touched.set(c, cls);
      });
      cells.forEach(c => {
        const cp = Number(c.dataset.p);
        const zone = cp < 0 || cp >= LEN;
        c.className = "tc" + (zone ? " zone" : "") + (cp === -1 || cp === LEN - 1 ? " edge" : "") + (touched.has(cp) ? " " + touched.get(cp) : "");
      });
      const span = Math.max(...cfg.reads) + 1;
      head.style.left = `${((p + 4) / 24) * 100}%`;
      head.style.width = `${(span / 24) * 100}%`;
      head.classList.toggle("at-l", p <= -2);
      head.classList.toggle("at-r", p >= 14);
      const fault = state === "fooled" || state === "bad";
      tape.classList.toggle("fault", fault);
      tape.classList.toggle("clamped", state === "ok");
      headL.textContent = state === "fooled" ? "outside slice" : state === "bad" ? "pkt[off + 4] ✕" : state === "block" ? "guard blocks" : mode === 2 ? "proved in bounds" : "in bounds";

      if (fault && (!wasFault || animate)) {
        const badCell = mode === 1 ? 4 : p;
        setTimeout(() => { sparks(((badCell + 4.5) / 24) * 100); shake(); Sound.buzz(); }, animate && !reduced() ? 430 : 0);
      }
      wasFault = fault;

      let msg;
      if (note) msg = note;
      else if (mode === 0 && state === "fooled") {
        msg = `<b class="bad">Wraparound.</b> <code>off + 4</code> rolls over mod 2<sup>64</sup> to <b>${sum.toString()}</b>, so the guard sees <code>${sum.toString()} &lt;= 16</code> and waves an out-of-bounds read straight through. ${off === CE ? "Rhenium's SMT solver hands you this exact input: <code>off = 18446744073709551612</code>." : "Same bug as the input Rhenium's SMT solver hands you: <code>off = 18446744073709551612</code>."}`;
      } else if (mode === 0 && state === "block") {
        msg = `Guard blocks: <code>off + 4</code> = ${sum.toString()} &gt; 16. For small offsets the bug looks completely innocent—snap to 2<sup>64</sup> − 4.`;
      } else if (mode === 0) {
        msg = `<b class="good">Guard passes and the read is in bounds.</b> Everything looks fine at <code>off = ${off.toString()}</code>. Drag the brass caliper, step, or snap to the input the prover found.`;
      } else if (mode === 1) {
        msg = `<b class="bad">One past the wall.</b> With the solver's counterexample <code>off = 0, pkt.len = 4</code>, bytes +0, +1, +2 sit inside the buffer and <code>pkt[off + 4]</code> punctures it (byte +3 is never read). Rhenium stops the build at <code>frame.rhn:10:18</code>.`;
      } else {
        msg = `<b class="good">Proved.</b> For every <code>off</code> the contract admits (0 ..= pkt.len − 4 = 12) the jaws clamp four in-bounds bytes. Nothing is checked when this runs: the obligation was discharged at compile time, and <code>pkt.len</code> (<code>rsi</code>) is never even read.`;
      }
      readout.innerHTML = msg;
    }

    function setOff(next, { animate = true, bounce = false } = {}) {
      const lim = MODES[mode].limit;
      next = ((next % M) + M) % M;
      let note = "";
      if (lim !== null && next > lim) {
        note = mode === 2
          ? `<b class="bad">Call site rejected.</b> A Rhenium caller passing <code>off = ${next.toString()}</code> can't prove <code>off &lt;= pkt.len - 4</code>, so that caller doesn't compile. The jaws never reach the red zone — there is no run time at which this could go wrong.`
          : `In the solver's counterexample <code>pkt.len = 4</code>, so the contract admits only <code>off = 0</code>. The bug is in the body, not the offset.`;
        next = lim;
        if (bounce) { shake(); Sound.relay(); }
      }
      if (next === off && !note) return;
      off = next;
      renderBench(animate, note, Boolean(note) && mode === 2);
    }

    /* the counterexample belongs to step 1: jump there first instead of bouncing off the contract */
    $("[data-x1-snap]", benchEl).addEventListener("click", () => {
      if (mode !== 0) setMode(0, true);
      setOff(CE, { bounce: true });
    });
    $("[data-x1-step]", benchEl).addEventListener("click", () => setOff(off + 1n, { bounce: true }));
    $("[data-x1-zero]", benchEl).addEventListener("click", () => setOff(0n));
    range.addEventListener("input", () => setOff(offOfSlider(Number(range.value)), { bounce: true }));

    /* drag the caliper / click a cell */
    let drag = null;
    const cellFromX = x => {
      const r = tape.getBoundingClientRect();
      return Math.floor(((x - r.left) / r.width) * 24) - 4;
    };
    head.addEventListener("pointerdown", ev => {
      if (ev.button) return;
      drag = { grab: cellFromX(ev.clientX) - posOf(off) };
      head.classList.add("dragging");
      try { head.setPointerCapture(ev.pointerId); } catch { /* optional */ }
      ev.preventDefault();
    });
    head.addEventListener("pointermove", ev => {
      if (!drag) return;
      const p = clamp(cellFromX(ev.clientX) - drag.grab, -4, 16);
      const next = offOfPos(p);
      if (next !== off) setOff(next, { animate: true });
    });
    const endDrag = () => { if (drag) { drag = null; head.classList.remove("dragging"); } };
    head.addEventListener("pointerup", endDrag);
    head.addEventListener("pointercancel", endDrag);
    tape.addEventListener("click", ev => {
      const c = ev.target.closest ? ev.target.closest(".tc") : null;
      if (!c) return;
      setOff(offOfPos(clamp(Number(c.dataset.p), -4, 16)), { bounce: true });
    });

    /* ── die, diagnostics, cables ── */
    function renderDie() {
      const proved = mode === 2;
      /* sockets sit on the die's left edge; register descriptions live inside the instrument */
      const pin = (reg, what, cls = "", extra = "") => `<div class="pin ${cls}"><i class="socket" data-sock="${reg}"></i><span class="pin-l"><b>${reg}</b><span>${what}</span>${extra}</span></div>`;
      dieEl.innerHTML = `<div class="die${proved ? "" : " is-dead"}">
          <p class="die-h"><span>read_be32 · x86-64 -O2</span><span>${proved ? "3 insns · 6 bytes" : "no object"}</span></p>
          <div class="die-body">
            <div class="die-pins" aria-label="System V ABI argument registers">
              ${pin("rdi", "pkt.ptr")}${pin("rsi", "pkt.len", proved ? "off" : "", proved ? "<em>never read</em>" : "")}${pin("rdx", "off")}
            </div>
            <div class="die-asm">
            ${proved ? `<div class="ghost" data-ghost>bounds check · pkt[off + 0..3]</div>
            <div class="ar"><span class="ao">0:</span><span class="am">mov</span><span class="aa">eax, DWORD PTR [<i>rdi</i>+<i>rdx</i>*1]</span><span class="ab">8b 04 17</span></div>
            <div class="ar"><span class="ao">3:</span><span class="am">bswap</span><span class="aa">eax</span><span class="ab">0f c8</span></div>
            <div class="ar"><span class="ao">5:</span><span class="am">ret</span><span class="aa"></span><span class="ab">c3</span></div>`
            : `<p class="die-dead">NO OBJECT EMITTED · exit 1<small>Rhenium refuses to lower unproved code. The tape below shows why.</small></p>`}
            </div>
          </div>
          ${proved ? `<p class="die-proof" data-proof><i class="socket ok" data-sock="proof"></i><span>✓ every index proved at compile time → 0 bounds checks</span></p>` : ""}
        </div>`;
    }

    function wire() {
      const anc = id => portOf(codeEl, id);
      const sock = id => () => $(`[data-sock="${id}"]`, dieEl);
      const proved = mode === 2;
      const io = { fromSide: "r", toSide: "l" };
      cables.set("rdi", { from: anc("pkt"), to: sock("rdi"), cls: "c-cobalt", dead: !proved, ...io });
      cables.set("rdx", { from: anc("off"), to: sock("rdx"), cls: "c-cobalt", dead: !proved, ...io });
      cables.set("rsi", { from: anc("pkt"), to: sock("rsi"), cls: "", dead: !proved, loose: false, ...io });
      clearTimeout(unplugTimer);
      clearTimeout(ghostTimer);
      if (proved) {
        cables.remove("err");
        cables.set("req", { from: anc("req"), to: sock("proof"), cls: "c-emerald", ...io });
        ghostTimer = setTimeout(() => { const g = $("[data-ghost]", dieEl); if (g) g.classList.add("gone"); }, reduced() ? 0 : 500);
        unplugTimer = setTimeout(() => {
          cables.set("rsi", { from: anc("pkt"), to: sock("rsi"), cls: "", loose: true, ...io });
          Sound.snap(true);
        }, reduced() ? 0 : 900);
      } else {
        cables.remove("req");
        cables.set("err", { from: anc("err"), to: () => diagEl, cls: "c-verm", ...io });
      }
    }

    function setMode(next, user) {
      mode = clamp(Number(next), 0, 2);
      const cfg = MODES[mode];
      setPressed(tabs, t => Number(t.dataset.x1Mode) === mode);
      renderCode(codeEl, cfg.lines, null, { id: "x1_" + mode });
      renderDie();
      diagEl.hidden = !cfg.diag;
      diagEl.className = "diag err";
      diagEl.innerHTML = cfg.diag;
      if (cmdEl) cmdEl.textContent = cfg.cmd;
      if (user) thunk(stampEl, cfg.stamp[0], cfg.stamp[1]);
      wire();
      wasFault = false;
      off = cfg.limit !== null && off > cfg.limit ? cfg.limit : off;
      if (mode === 1) off = 0n;
      /* step 2's counterexample pins off = 0, so the offset controls are parked */
      range.disabled = stepBtn.disabled = mode === 1;
      renderBench(Boolean(user));
      if (user) {
        if (mode === 2) Sound.clunk(); else Sound.relay();
        announce(cfg.say);
      }
    }

    /* quick fixes offered by the diagnostic hover cards */
    Lsp.action("x1.snap", () => {
      if (mode !== 0) setMode(0, true);
      setOff(CE, { bounce: true });
      try { benchEl.scrollIntoView({ block: "nearest", behavior: reduced() ? "auto" : "smooth" }); } catch { /* optional */ }
      return { say: "Odometer snapped to 2 to the 64th minus 4. The guard passes and the read lands outside the slice." };
    });
    Lsp.action("x1.fix", () => { setMode(2, true); return { sounded: true }; });

    tabs.forEach(t => t.addEventListener("click", () => setMode(t.dataset.x1Mode, true)));
    if (copyBtn) copyBtn.addEventListener("click", () => copyText(rawCode(MODES[mode].lines), copyBtn, "Copy .rhn"));
    setMode(2, false);
    return root;
  }

  /* ═════════ EXHIBIT 02 — constant-time oscilloscope ═════════
   * Nothing here is scripted: both loops below really run on every probe and the trace plots
   * the iteration count they return.
   */
  function initExhibit02() {
    const root = $("[data-x2]");
    if (!root) return null;
    const stage = $("[data-x2-stage]", root), codeEl = $("[data-x2-code]", root), diagEl = $("[data-x2-diag]", root), asmEl = $("[data-x2-asm]", root);
    const canvas = $("[data-x2-canvas]", root), jack = $("[data-x2-jack]", root), readEl = $("[data-x2-read]", root);
    const secretEl = $("[data-x2-secret]", root), guessEl = $("[data-x2-guess]", root), verdictEl = $("[data-x2-verdict]", root);
    const runBtn = $("[data-x2-run]", root), randBtn = $("[data-x2-rand]", root), stampEl = $("[data-x2-stamp]", root), cmdEl = $("[data-x2-cmd]", root);
    const tabs = $$("[data-x2-mode]", root);
    if (!stage || !codeEl || !canvas || !secretEl || !guessEl || !verdictEl) return null;
    codeEl.classList.add("wired");

    const HEAD = ["module crypto.mac;", "", "pub u8 tag_equal(", "    const secret u8[] a,", "    const secret u8[] b)", "requires a.len == 16 && b.len == 16", "{"];
    const SRC = {
      early: [...HEAD,
        "    for (usize i = 0; i < 16; i++)",
        "    decreases 16 - i {",
        ["        if (\u27e6e|a[i] != b[i]\u27e7) { return 0; }", "err"],
        "    }",
        "    return 1;",
        "}"],
      ct: [...HEAD,
        "    secret u8 diff = 0;",
        "    for (usize i = 0; i < 16; i++)",
        "    decreases 16 - i {",
        ["        \u27e6a:probe|diff |= a[i] ^ b[i]\u27e7;", "ok"],
        "    }",
        ["    secret u8 eq = ct_select(diff == 0, 1, 0);", "ok"],
        "    return declassify(eq);",
        "}"],
    };
    const ASM = [
      ["0:", "movdqu", "xmm0, XMMWORD PTR [rdi]", ""], ["4:", "movdqu", "xmm1, XMMWORD PTR [rdx]", ""], ["8:", "pcmpeqb", "xmm1, xmm0", ""],
      ["c:", "pmovmskb", "ecx, xmm1", ""], ["10:", "xor", "ecx, 0xffff", ""], ["16:", "xor", "eax, eax", ""],
      ["18:", "cmp", "ecx, 0x1", "; branchless mask"], ["1b:", "sbb", "eax, eax", ""], ["1d:", "and", "al, 0x1", ""], ["1f:", "ret", "", ""],
    ];
    const PROBES = 17; /* k = 0 … 16 matching prefix bytes */

    /* The two loops under test, transcribed line for line from the Rhenium sources shown. */
    function tagEqualEarlyExit(a, b) {
      let iters = 0;
      for (let i = 0; i < 16; i++) {
        iters++;
        if (a[i] !== b[i]) return { result: 0, iters };
      }
      return { result: 1, iters };
    }
    function tagEqualFixedWork(a, b) {
      let iters = 0, diff = 0;
      for (let i = 0; i < 16; i++) {
        iters++;
        diff |= a[i] ^ b[i];
      }
      return { result: diff === 0 ? 1 : 0, iters };
    }

    let mode = "early", tagA = [], hist = [], probes = 0, runId = 0, running = false, visible = false, rafId = 0;
    const cables = new Cables(stage, { wideOnly: true });
    const g2d = canvas.getContext ? canvas.getContext("2d") : null;
    const rndByte = () => Math.floor(Math.random() * 256);

    function randomTag() {
      const a = new Uint8Array(16);
      if (window.crypto && crypto.getRandomValues) crypto.getRandomValues(a);
      else for (let i = 0; i < 16; i++) a[i] = rndByte();
      return Array.from(a);
    }
    /* a candidate whose first k bytes equal tag a and whose byte k differs (k = 16: identical) */
    function candidate(k) {
      const b = tagA.slice();
      if (k < 16) {
        b[k] = tagA[k] ^ 0xff;
        for (let i = k + 1; i < 16; i++) b[i] = rndByte();
      }
      return b;
    }

    function buildTags() {
      secretEl.innerHTML = tagA.map((b, i) => `<button class="tb" type="button" data-i="${i}" aria-label="Byte ${i} of tag a (${hex2(b)}): probe a candidate that first differs here">${hex2(b)}</button>`).join("");
      guessEl.innerHTML = tagA.map(() => `<span class="tb">··</span>`).join("");
    }
    function showCandidate(b, k) {
      const ct = mode === "ct";
      b.forEach((v, i) => {
        const c = guessEl.children[i];
        if (!c) return;
        c.textContent = hex2(v);
        c.className = "tb " + (i < k ? "m" : i === k ? "x" : ct ? "v" : "d");
      });
      $$(".tb", secretEl).forEach((c, i) => c.classList.toggle("probe", i === k));
    }
    function setVerdict(html, kind = "") {
      verdictEl.innerHTML = html;
      verdictEl.className = "verdict " + kind;
    }
    function summary() {
      if (mode === "ct") setVerdict(`Flat at 16 iterations across all ${PROBES} probes · 10 insns · 32 B · 0 conditional branches · <code>declassify(eq)</code> releases only the final bit.`, "good");
      else setVerdict(`Early exit leaks match length: 1–16 iterations across ${PROBES} probes. Switch to <code>ct_select</code> to flatline at 16.`, "bad");
    }

    /* run one real comparison and plot the iteration count it reports */
    function probe(k, quiet) {
      const b = candidate(k);
      const res = (mode === "ct" ? tagEqualFixedWork : tagEqualEarlyExit)(tagA, b);
      hist.push({ it: res.iters, k });
      if (hist.length > PROBES) hist.shift();
      probes++;
      showCandidate(b, k);
      if (readEl) readEl.textContent = `k = ${k} · ${res.iters} iteration${res.iters === 1 ? "" : "s"}`;
      if (!quiet) Sound.ping(res.iters);
      paint();
      return res;
    }
    function clearTrace() {
      runId++;
      running = false;
      hist = [];
      probes = 0;
      if (runBtn) { runBtn.setAttribute("aria-disabled", "false"); runBtn.textContent = "▶ Run Probe"; }
    }
    /* first paint: the same 17 real probes, without animation, so the CRT is alive on load */
    function prefill() {
      clearTrace();
      buildTags();
      for (let k = 0; k < PROBES; k++) probe(k, true);
      summary();
    }
    async function runAll() {
      if (running) return;
      clearTrace();
      const my = runId;
      running = true;
      runBtn.setAttribute("aria-disabled", "true");
      runBtn.textContent = "Running…";
      paint();
      announce(mode === "ct" ? "Probing the ct_select version" : "Probing the early-exit version");
      for (let k = 0; k < PROBES; k++) {
        if (my !== runId) return;
        const res = probe(k, false);
        setVerdict(mode === "ct"
          ? `Prefix matches ${k} byte${k === 1 ? "" : "s"} → ${res.iters} iterations executed, like every other probe.`
          : `Prefix matches ${k} byte${k === 1 ? "" : "s"} → ${res.iters} iteration${res.iters === 1 ? "" : "s"} executed${k < 16 ? " (<i>k</i> + 1)" : " (full match)"}.`, mode === "ct" ? "good" : "bad");
        await wait(130);
      }
      if (my !== runId) return;
      running = false;
      runBtn.setAttribute("aria-disabled", "false");
      runBtn.textContent = "▶ Run Again";
      summary();
      if (mode === "ct") { Sound.chime(); announce("All seventeen probes executed sixteen iterations."); }
      else { Sound.relay(); announce("Iterations executed rose from one to sixteen as the matching prefix grew."); }
    }
    function probeOne(k) {
      if (running) return;
      const res = probe(k, false);
      setVerdict(mode === "ct"
        ? `Candidate first differs at byte ${k} → ${res.iters} iterations executed, the same as every other probe.`
        : `Candidate first differs at byte ${k}: prefix matches ${k} byte${k === 1 ? "" : "s"} → ${res.iters} iteration${res.iters === 1 ? "" : "s"} executed.`, mode === "ct" ? "good" : "bad");
    }

    /* ── phosphor CRT ── */
    function resize() {
      const r = canvas.getBoundingClientRect();
      if (!r.width) return;
      const ratio = r.width < 480 ? 0.72 : 400 / 720;
      canvas.style.aspectRatio = `1 / ${ratio}`;
      const dpr = Math.min(2, window.devicePixelRatio || 1);
      const w = Math.round(r.width * dpr), h = Math.round(r.width * ratio * dpr);
      if (canvas.width !== w || canvas.height !== h) { canvas.width = w; canvas.height = h; }
      paint();
    }
    function paint(now = performance.now()) {
      if (!g2d) return;
      /* s = device px per CSS px, so every label is a fixed, readable CSS size (≥ 11px) */
      const W = canvas.width, H = canvas.height, s = W / (canvas.clientWidth || 720);
      const L = 36 * s, R = W - 14 * s, T = 34 * s, B = H - 40 * s;
      const yOf = it => B - (it / 17) * (B - T);
      const ct = mode === "ct";
      const slot = (R - L) / PROBES;
      g2d.shadowBlur = 0;
      g2d.globalAlpha = 1;
      g2d.fillStyle = "#0c1412";
      g2d.fillRect(0, 0, W, H);

      /* graticule */
      g2d.lineWidth = 1;
      g2d.strokeStyle = "rgba(141,255,192,.11)";
      g2d.beginPath();
      for (let i = 0; i <= PROBES; i++) { const x = L + slot * i; g2d.moveTo(x, T); g2d.lineTo(x, B); }
      for (let it = 0; it <= 16; it += 2) { const y = yOf(it); g2d.moveTo(L, y); g2d.lineTo(R, y); }
      g2d.stroke();
      const font = px => `${Math.round(px * s)}px "IBM Plex Mono", monospace`;
      g2d.font = font(12);
      g2d.fillStyle = "#9bb0a8";
      g2d.textAlign = "right";
      for (const it of [1, 4, 8, 12, 16]) g2d.fillText(String(it), L - 8 * s, yOf(it) + 4 * s);
      g2d.textAlign = "left";
      g2d.fillText("iterations / probe", L, 21 * s);
      g2d.textAlign = "right";
      g2d.fillStyle = ct ? "#8dffc0" : "#ffb454";
      g2d.fillText(ct ? "FIXED WORK" : "EARLY EXIT", R, 21 * s);
      g2d.fillStyle = "#9bb0a8";
      g2d.fillText("k = matching prefix bytes", R, H - 8 * s);
      g2d.textAlign = "center";
      g2d.font = font(11);
      hist.forEach((h, i) => { if (slot >= 26 * s || h.k % 2 === 0) g2d.fillText(String(h.k), L + (i + 0.5) * slot, B + 15 * s); });
      g2d.font = font(12);

      /* fixed-work reference */
      g2d.setLineDash([5 * s, 5 * s]);
      g2d.strokeStyle = "rgba(141,255,192,.35)";
      g2d.beginPath(); g2d.moveTo(L, yOf(16)); g2d.lineTo(R, yOf(16)); g2d.stroke();
      g2d.setLineDash([]);

      if (!reduced() && visible) {
        const sx = L + (((now / 3200) % 1) * (R - L));
        const grad = g2d.createLinearGradient(sx - 60 * s, 0, sx, 0);
        grad.addColorStop(0, "rgba(141,255,192,0)");
        grad.addColorStop(1, "rgba(141,255,192,.07)");
        g2d.fillStyle = grad;
        g2d.fillRect(Math.max(L, sx - 60 * s), T, Math.min(60 * s, sx - L), B - T);
      }

      /* trace: one step per real probe */
      const color = ct ? "#8dffc0" : "#ffcf8a";
      g2d.strokeStyle = color;
      g2d.shadowColor = color;
      g2d.shadowBlur = 12 * s;
      g2d.lineWidth = 2.2 * s;
      g2d.lineJoin = "round";
      g2d.beginPath();
      if (!hist.length) { g2d.moveTo(L, yOf(0)); g2d.lineTo(R, yOf(0)); g2d.globalAlpha = 0.35; g2d.stroke(); g2d.globalAlpha = 1; }
      else {
        hist.forEach((h, i) => {
          const x = L + i * slot, y = yOf(h.it);
          if (i === 0) g2d.moveTo(x, y); else g2d.lineTo(x, y);
          g2d.lineTo(x + slot, y);
        });
        g2d.stroke();
        const last = hist[hist.length - 1];
        const pulse = reduced() ? 0 : Math.sin(now / 140);
        g2d.fillStyle = "#ffffff";
        g2d.shadowBlur = 18 * s;
        g2d.beginPath();
        g2d.arc(L + hist.length * slot, yOf(last.it), (3.2 + pulse) * s, 0, Math.PI * 2);
        g2d.fill();
      }
      g2d.shadowBlur = 0;
    }
    function loop(now) {
      rafId = 0;
      if (!visible) return;
      paint(now);
      rafId = requestAnimationFrame(loop);
    }
    whenVisible(canvas, v => {
      visible = v;
      if (v && !rafId && !reduced()) rafId = requestAnimationFrame(loop);
      if (v) resize();
    });
    window.addEventListener("resize", resize);

    function setMode(next, user) {
      mode = next === "ct" ? "ct" : "early";
      const ct = mode === "ct";
      setPressed(tabs, t => t.dataset.x2Mode === mode);
      renderCode(codeEl, SRC[mode], null, { id: ct ? "x2_ct" : "x2_early" });
      if (ct) {
        diagEl.className = "diag ok";
        diagEl.innerHTML = `<p class="diag-l">mac.rhn: proved · exit 0</p><p class="diag-s">No branch, index, division or shift count depends on a <code>secret</code> value. <code>declassify</code> marks the one deliberate release: the final yes/no.</p>`;
        asmEl.innerHTML = `<div class="listing"><p class="listing-h"><span>tag_equal · x86-64 -O2 · objdump</span><span>10 insns · 32 B · 0 conditional branches</span></p>${ASM.map(r => `<div class="ar"><span class="ao">${r[0]}</span><span class="am">${r[1]}</span><span class="aa">${r[2]}${r[3] ? ` <s>${r[3]}</s>` : ""}</span></div>`).join("")}</div>`;
        cables.set("probe", { from: portOf(codeEl, "probe"), to: () => jack, cls: "c-emerald", fromSide: "r", toSide: "l" });
      } else {
        diagEl.className = "diag err";
        diagEl.innerHTML = `<p class="diag-l">mac.rhn:10:13: error[type]: cannot branch on 'secret' condition in 'if'</p><p class="diag-n">= note: use constant-time 'ct_select(cond, a, b)' or 'vselect(mask, a, b)' instead</p>`;
        asmEl.innerHTML = "";
        cables.set("probe", { from: portOf(codeEl, "err"), to: () => jack, cls: "c-verm", fromSide: "r", toSide: "l" });
      }
      if (cmdEl) cmdEl.textContent = ct ? "rheniumc --check crypto/mac.rhn && rheniumc -O2 --target=x86_64-unknown-linux-gnu --emit-obj=ct.o crypto/mac.rhn" : "rheniumc --check crypto/mac.rhn";
      if (user) {
        thunk(stampEl, ct ? "PROVED · exit 0" : "REJECTED · exit 1", ct ? "ok" : "err");
        if (ct) Sound.clunk(); else Sound.relay();
        announce(ct ? "Proved: ten-instruction comparison with no conditional branches" : "Rejected: cannot branch on secret condition in if");
      }
      prefill();
      cables.schedule();
    }

    Lsp.action("x2.fix", () => { setMode("ct", true); return { sounded: true }; });
    tabs.forEach(t => t.addEventListener("click", () => setMode(t.dataset.x2Mode, true)));
    if (runBtn) runBtn.addEventListener("click", runAll);
    if (randBtn) randBtn.addEventListener("click", () => { tagA = randomTag(); prefill(); Sound.click(); announce("New tag generated"); });
    secretEl.addEventListener("click", ev => {
      const b = ev.target.closest ? ev.target.closest("button.tb") : null;
      if (b) probeOne(Number(b.dataset.i));
    });

    tagA = randomTag();
    setMode("early", false);
    resize();
    return root;
  }

  /* ═════════ EXHIBIT 03 — three-gate cryptographic proof vault ═════════ */
  function initExhibit03() {
    const root = $("[data-x3]");
    if (!root) return null;
    const stage = $("[data-x3-stage]", root), gates = $$("[data-gate]", root), stampEl = $("[data-x3-stamp]", root);
    const diagEl = $("[data-x3-diag]", root), cmdEl = $("[data-x3-cmd]", root), presets = $$("[data-x3-case]", root);
    const replayBtn = $("[data-x3-replay]", root), resealBtn = $("[data-x3-reseal]", root), irLine = $("[data-x3-irline]", root);
    if (!stage || gates.length !== 3) return null;

    /* Real bytes of examples/gcd.rhcert (190 B, RCRT v5). Only these 40 are shown; nothing else is invented. */
    const STRIPS = {
      hdr: { base: 0x00, vals: [0x52, 0x43, 0x52, 0x54, 0x05, 0, 0, 0, 0x98, 0xbb, 0x0d, 0xc9, 0x4e, 0x43, 0xbb, 0xc9], locked: 8 },
      wit: { base: 0x78, vals: [0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0], locked: 0 },
      sum: { base: 0x9e, vals: [0xeb, 0xdf, 0x55, 0xb1, 0x30, 0x8f, 0xc3, 0x09], locked: 0 },
    };
    const SEALS = { "126": "cc 8a 7b 90 b8 e2 a9 be", "8": "a8 fa 51 62 0c b6 54 04" }; /* resealed digests for presets 2 and 3 */
    const PRESETS = {
      orig: { mut: [], reseal: false },
      flip: { mut: [0x7c], reseal: false },
      witness: { mut: [0x7e], reseal: true },
      irhash: { mut: [0x08], reseal: true },
    };
    const inStrip = (o, s) => o >= STRIPS[s].base && o < STRIPS[s].base + STRIPS[s].vals.length;

    let mut = new Set(), reseal = false, runId = 0;
    const cables = new Cables(stage);

    /* machined vault doors */
    gates.forEach((g, i) => {
      const door = $("[data-gate-door]", g);
      if (!door) return;
      const rivets = Array.from({ length: 8 }, (_, k) => {
        const a = (k / 8) * Math.PI * 2 + Math.PI / 8;
        return `<circle class="gd-rivet" cx="${(80 + Math.cos(a) * 71).toFixed(1)}" cy="${(80 + Math.sin(a) * 71).toFixed(1)}" r="2.6"/>`;
      }).join("");
      const spokes = [0, 60, 120].map(a => `<line x1="80" y1="48" x2="80" y2="112" transform="rotate(${a} 80 80)"/>`).join("");
      door.innerHTML = `<svg viewBox="0 0 160 160" aria-hidden="true" focusable="false">
        <defs>
          <clipPath id="gclip${i}"><circle cx="80" cy="80" r="57"/></clipPath>
          <pattern id="ghatch${i}" width="12" height="12" patternUnits="userSpaceOnUse" patternTransform="rotate(45)"><rect width="12" height="12" fill="#c43b1d"/><line class="gd-hatch" x1="0" y1="0" x2="0" y2="12"/></pattern>
        </defs>
        <circle class="gd-ring" cx="80" cy="80" r="77"/><circle class="gd-ring2" cx="80" cy="80" r="65"/>${rivets}
        <rect class="gd-bolt bn" x="73" y="14" width="14" height="14" rx="1.5"/><rect class="gd-bolt bs" x="73" y="132" width="14" height="14" rx="1.5"/>
        <rect class="gd-bolt be" x="132" y="73" width="14" height="14" rx="1.5"/><rect class="gd-bolt bw" x="14" y="73" width="14" height="14" rx="1.5"/>
        <circle class="gd-door" cx="80" cy="80" r="57"/>
        <g class="gd-wheel"><circle cx="80" cy="80" r="32"/>${spokes}</g>
        <circle class="gd-door" cx="80" cy="80" r="16"/>
        <text class="gd-num" x="80" y="90.5" style="font-size:26px">${i + 1}</text>
        <g clip-path="url(#gclip${i})"><g class="gd-blast"><rect x="20" y="20" width="120" height="120" fill="url(#ghatch${i})"/><rect x="20" y="72" width="120" height="16" fill="#14171c"/><circle class="gd-plate" cx="80" cy="80" r="17"/><text class="gd-num on-blast" x="80" y="89" style="font-size:24px">${i + 1}</text></g></g>
        <circle class="gd-lamp" cx="138" cy="22" r="8"/>
      </svg>`;
    });
    const doorOf = i => () => $("[data-gate-door]", gates[i]);
    cables.set("c1", { from: doorOf(0), to: doorOf(1), cls: "c-conduit", fromSide: "r", toSide: "l" });
    cables.set("c2", { from: doorOf(1), to: doorOf(2), cls: "c-conduit", fromSide: "r", toSide: "l" });
    gates.forEach((g, i) => {
      const hexEl = $(".hex", g);
      if (hexEl) { const port = document.createElement("i"); port.className = "hport"; hexEl.appendChild(port); }
      cables.set("h" + i, { from: () => $(".hport", g), to: doorOf(i), cls: "c-cobalt", fromSide: "t", toSide: "b" });
    });

    /* which preset (if any) the current bytes correspond to */
    function presetKey() {
      return Object.keys(PRESETS).find(k => PRESETS[k].reseal === (mut.size ? reseal : PRESETS[k].reseal) && PRESETS[k].mut.length === mut.size && PRESETS[k].mut.every(o => mut.has(o)));
    }
    function bodyKey() {
      return Array.from(mut).filter(o => !inStrip(o, "sum")).sort((a, b) => a - b).join(",");
    }

    function renderHex() {
      const body = bodyKey();
      for (const name of ["hdr", "wit", "sum"]) {
        const el = $(`[data-hex="${name}"] .hex-b`, root);
        if (!el) continue;
        const st = STRIPS[name];
        if (name === "sum" && reseal && body) {
          const seal = SEALS[body];
          el.innerHTML = (seal ? seal.split(" ") : new Array(8).fill("··")).map(h => `<span class="hb seal">${h}</span>`).join("") +
            `<span class="hex-more">… resealed</span>`;
          continue;
        }
        el.innerHTML = st.vals.map((v, k) => {
          const o = st.base + k;
          if (k < st.locked) return `<span class="hb lock" title="format header (fixed in this demo)">${hex2(v)}</span>`;
          const m = mut.has(o);
          const stale = name === "sum" && body && !m ? " stale" : "";
          return `<button class="hb${m ? " mut" : ""}${stale}" type="button" data-off="${o}" aria-pressed="${m}" aria-label="Byte 0x${hex2(o)}: ${hex2(m ? v ^ 1 : v)}${m ? ", flipped from " + hex2(v) : ""}">${hex2(m ? v ^ 1 : v)}</button>`;
        }).join("") + (name === "sum" ? `<span class="hex-more">… +24 B${body ? " (stale)" : ""}</span>` : "");
      }
      if (irLine) irLine.textContent = Array.from(mut).some(o => inStrip(o, "hdr")) ? "ir_hash altered" : "ir_hash = sha256:98bb0dc9…20d01d69";
      const cur = presetKey();
      setPressed(presets, b => b.dataset.x3Case === cur);
      if (resealBtn) {
        resealBtn.setAttribute("aria-pressed", String(reseal));
        resealBtn.textContent = `Reseal SHA-256: ${reseal ? "On" : "Off"}`;
      }
      cables.schedule();
    }

    /* Gate outcomes follow the certificate format: any unsealed flip breaks the file SHA-256 (gate 1)
       and any changed ir_hash byte breaks module binding (gate 3). Gate 2 shows the kernel's verdict
       for the forged-witness preset; every other witness edit is handed to the real kernel offline. */
    function evaluate() {
      const all = Array.from(mut).sort((a, b) => a - b);
      const body = bodyKey(), key = presetKey();
      const wit = all.filter(o => inStrip(o, "wit")), ir = all.filter(o => inStrip(o, "hdr"));
      const bytes = list => `byte${list.length === 1 ? "" : "s"} ${list.map(o => "0x" + hex2(o)).join(", ")}`;
      if (!all.length) {
        return {
          g: [["pass", "✓ PASS · file intact (ebdf55b1…)"], ["pass", "✓ PASS · 1/1 elementary interval witness · standalone offline replay"], ["pass", "✓ PASS · 256-bit ir_hash matches module"]],
          stamp: ["VERIFIED · 2.7 ms", "ok"], diag: null,
          say: "Verified. All three gates pass with one of one elementary witness.",
        };
      }
      if (!reseal || !body) {
        return {
          g: [["fail", "✕ REJECTED · file checksum mismatch"], ["skip", "— not reached"], ["skip", "— not reached"]],
          stamp: ["REJECTED · GATE 1", "err"],
          diag: ["err", `<p class="diag-l">rhenium-verify-cert: proof certificate checksum mismatch (file corrupted or tampered)</p><p class="diag-s">Flipped ${bytes(all)}; the trailing SHA-256 no longer matches. The integrity gate stops the file before any witness is decoded.</p>`],
          say: "Rejected at gate 1, checksum mismatch.",
        };
      }
      const g1 = ["pass", `✓ PASS · resealed checksum matches${SEALS[body] ? ` (${SEALS[body].replace(/ /g, "").slice(0, 8)}…)` : ""}`];
      if (key === "witness") {
        return {
          g: [g1, ["fail", "✕ REJECTED · proof kernel rejected the interval witness"], ["skip", "— already rejected offline"]],
          stamp: ["REJECTED · GATE 2", "err"],
          diag: ["err", `<p class="diag-l">error[proof]: proof kernel rejected 'divisor_nonzero' certificate</p><p class="diag-n">note: interval witness has inverted endpoints (lo &gt; hi)</p><p class="diag-s">A valid checksum says nothing about the proof. The standalone kernel re-derives the witness with no LLVM and no SMT solver linked.</p>`],
          say: "Rejected at gate 2, interval witness has inverted endpoints.",
        };
      }
      if (wit.length) {
        return {
          g: [g1, ["hold", "? RUN OFFLINE · the real kernel decides this witness"], ["skip", "— depends on Gate 2"]],
          stamp: ["RUN OFFLINE · DOWNLOAD .rhcert", "hold"],
          diag: ["hold", `<p class="diag-s">Custom witness edit (${bytes(wit)}) — download <code>gcd.rhcert</code> above, apply your flip and reseal locally, and run <code>rhenium-verify-cert</code>.</p>`],
          say: "Custom witness edit. Download gcd.rhcert and run rhenium-verify-cert to test the real kernel on this mutation.",
        };
      }
      return {
        g: [g1, ["pass", "✓ PASS · witness intact (standalone replay has no VerificationIR)"], ["fail", "✕ REJECTED · module IR hash mismatch"]],
        stamp: ["REJECTED · GATE 3", "err"],
        diag: ["err", `<p class="diag-l">error[proof]: proof certificate IR hash mismatch</p><p class="diag-s">Changed ir_hash ${bytes(ir)} and resealed. Gates 1–2 replay offline and can't tell which module a certificate belongs to. <code>VerifyProofCertificate(ir.module, cert)</code> binds it to <em>your</em> module, so a valid proof of some other program can't be swapped in.</p>`],
        say: "Rejected at gate 3, IR hash mismatch.",
      };
    }

    function setGate(i, kind, text) {
      const g = gates[i];
      g.classList.remove("is-pass", "is-fail", "is-skip", "is-hold", "is-wait");
      g.classList.add("is-" + kind);
      const s = $("[data-gate-status]", g);
      if (s) { s.textContent = text; s.className = "gate-s " + kind; }
    }
    function showDiag(res) {
      if (!diagEl) return;
      diagEl.hidden = !res.diag;
      if (res.diag) { diagEl.className = "diag " + res.diag[0]; diagEl.innerHTML = res.diag[1]; }
    }
    function applyStatic() {
      const res = evaluate();
      res.g.forEach((r, i) => setGate(i, r[0], r[1]));
      if (stampEl) { stampEl.textContent = res.stamp[0]; stampEl.className = "stamp " + res.stamp[1]; }
      showDiag(res);
    }
    function arm() {
      runId++;
      if (replayBtn) replayBtn.setAttribute("aria-disabled", "false");
      gates.forEach((_, i) => setGate(i, "wait", "· awaiting replay"));
      if (stampEl) { stampEl.textContent = "MODIFIED · press Replay"; stampEl.className = "stamp hold"; }
      if (diagEl) diagEl.hidden = true;
    }

    async function replay(fromBtn) {
      if (fromBtn && replayBtn && replayBtn.getAttribute("aria-disabled") === "true") return;
      const my = ++runId;
      const res = evaluate();
      gates.forEach((_, i) => setGate(i, "wait", "· · ·"));
      if (diagEl) diagEl.hidden = true;
      if (stampEl) { stampEl.textContent = "REPLAYING…"; stampEl.className = "stamp hold"; }
      if (replayBtn) replayBtn.setAttribute("aria-disabled", "true");
      let stopped = false;
      for (let i = 0; i < 3; i++) {
        if (stopped) { setGate(i, "skip", res.g[i][1]); continue; }
        await Promise.all([i ? cables.pulse("c" + i, 680) : null, cables.pulse("h" + i, i ? 680 : 520)]);
        if (my !== runId) return;
        const [kind, text] = res.g[i];
        setGate(i, kind, text);
        if (kind === "pass") Sound.clunk();
        else if (kind === "fail") Sound.slam();
        else Sound.relay();
        if (kind !== "pass") stopped = true;
        else await wait(300);
      }
      if (my !== runId) return;
      if (replayBtn) replayBtn.setAttribute("aria-disabled", "false");
      thunk(stampEl, res.stamp[0], res.stamp[1]);
      showDiag(res);
      if (res.stamp[1] === "ok") Sound.chime();
      announce(res.say);
    }

    presets.forEach(b => b.addEventListener("click", () => {
      const p = PRESETS[b.dataset.x3Case] || PRESETS.orig;
      mut = new Set(p.mut);
      reseal = p.reseal;
      renderHex();
      replay(false);
    }));
    root.addEventListener("click", ev => {
      const hb = ev.target.closest ? ev.target.closest("button.hb") : null;
      if (!hb) return;
      const o = Number(hb.dataset.off);
      if (mut.has(o)) mut.delete(o); else mut.add(o);
      Sound.snap(mut.has(o));
      renderHex();
      arm();
      const again = $(`button.hb[data-off="${o}"]`, root);
      if (again) again.focus();
      announce(`Byte 0x${hex2(o)} ${mut.has(o) ? "flipped" : "restored"}. Press Replay Proof.`);
    });
    if (resealBtn) resealBtn.addEventListener("click", () => {
      reseal = !reseal;
      if (reseal) Array.from(mut).forEach(o => { if (inStrip(o, "sum")) mut.delete(o); });
      Sound.relay();
      renderHex();
      arm();
      announce(`Reseal SHA-256 ${reseal ? "on" : "off"}. Press Replay Proof.`);
    });
    if (replayBtn) replayBtn.addEventListener("click", () => replay(true));

    renderHex();
    applyStatic();
    return root;
  }

  /* ═════════ EXHIBIT 04 — target-aware ELF linker plugboard ═════════
   * Blue bus = defined export (T). Copper traces = undefined dependencies (U) the linker must resolve.
   */
  function initExhibit04() {
    const root = $("[data-x4]");
    if (!root) return null;
    const stage = $("[data-x4-stage]", root), boardEl = $("[data-x4-board]", root), codeEl = $("[data-x4-code]", root), capEl = $("[data-x4-cap]", root);
    const nmEl = $("[data-x4-nm]", root), injEl = $("[data-x4-inject]", root), cmdEl = $("[data-x4-cmd]", root);
    const modeBtns = $$("[data-x4-mode]", root), hostBtns = $$("[data-x4-host]", root), fileBtns = $$("[data-x4-file]", root);
    if (!stage || !boardEl || !codeEl) return null;

    /* per-target facts for the pure-slice object */
    const TARGETS = {
      hosted: { flag: " --target=x86_64-unknown-linux-gnu", name: "x86-64", k: "Host · main.c · x86-64", t: "C / C++ executable", text: "6 bytes .text", textShort: "6 B .text",
        abi: "System V: rdi = pkt.ptr · rsi = pkt.len · rdx = off",
        asm: [["0:", "mov", "eax, DWORD PTR [rdi+rdx*1]"], ["3:", "bswap", "eax"], ["5:", "ret", ""]] },
      mcu: { flag: " --target=aarch64-none-elf", name: "AArch64", k: "Host · main.c · aarch64-none-elf", t: "Bare-metal MCU firmware", text: "12 bytes .text", textShort: "12 B .text",
        abi: "AAPCS64: x0 = pkt.ptr · x1 = pkt.len · x2 = off",
        asm: [["0:", "ldr", "w8, [x0, x2]"], ["4:", "rev", "w0, w8"], ["8:", "ret", ""]] },
    };
    const GUARD = ["#if defined(__cplusplus)", "extern \"C\" {", "#endif"];
    const UNGUARD = ["#if defined(__cplusplus)", "} // extern \"C\"", "#endif"];
    const PURE_RHN = ["module net.frame;", "", "export c u32 read_be32_c(noalias const u8[] pkt, usize off)", "requires pkt.len >= 4", "requires off <= pkt.len - 4", "{", "    return load_be32(pkt, off);", "}"];
    const NOALIAS = "<code>noalias</code>: non-overlapping buffer contract for C callers.";
    const MODES = {
      pure: {
        stem: "first", src: "first.rhn", obj: "first.o", flags: "", sym: "read_be32_c", sig: "export c u32 read_be32_c(noalias const u8[] pkt, usize off)",
        badge: t => [`0 UNDEFINED SYMBOLS · FREESTANDING OBJECT · ${t.textShort}`, ""], pins: [],
        nm: ["✓ 0 undefined symbols", true], cap: NOALIAS,
        files: {
          rhn: PURE_RHN,
          hdr: ["#pragma once", "#include <stddef.h>", "#include <stdint.h>", ["/* Foreign callers must satisfy requires & noalias", "cm"], ["   (pkt_len >= 4, off <= pkt_len - 4; UB if violated). */", "cm"], ...GUARD,
            "uint32_t read_be32_c(", "    const uint8_t* pkt, size_t pkt_len, size_t off);", ...UNGUARD],
          caller: ["#include \"first.h\"", "", "int main(void) {", "    const uint8_t buf[4] = {0x12, 0x34, 0x56, 0x78};", "    uint32_t v = read_be32_c(buf, 4, 0); // C caller upholds requires", "    return v == 0x12345678u ? 0 : 1;", "}"],
        },
        sel: { export: { rhn: [3], hdr: [9, 10], caller: [5] } },
      },
      alloc: {
        stem: "scratch", src: "scratch.rhn", obj: "scratch.o", flags: " --no-abort-alloc", sym: "scratch_sum", sig: "export c i64 scratch_sum(noalias const u8[] src)",
        badge: () => ["--no-abort-alloc · 0 abort()", "warm"], pins: ["calloc", "free"],
        nm: ["U calloc\nU free", false],
        cap: "<code>T[n] else { ... }</code> handles allocation failure explicitly; <code class=nb>--no-abort-alloc</code> forbids an implicit <code>abort()</code>.",
        files: {
          rhn: ["module demo.scratch;", "", "export c i64 scratch_sum(noalias const u8[] src) {", "    if (src.len == 0 || src.len > 65536) { return 0; }", "    u8[src.len] tmp else { return -1; };", "    u64 acc = 0;", "    for (usize i = 0; i < src.len; i++)", "    invariant i <= src.len && acc <= u64(i) * 255 {", "        tmp[i] = src[i];", "        acc += u64(tmp[i]);", "    }", "    return i64(acc);", "}"],
          hdr: ["#pragma once", "#include <stddef.h>", "#include <stdint.h>", ["/* Contract: noalias src; returns -1 on OOM. */", "cm"], ...GUARD, "int64_t scratch_sum(const uint8_t* src, size_t src_len);", ...UNGUARD],
          caller: ["#include \"scratch.h\"", "", "int main(void) {", "    const uint8_t buf[3] = {10, 20, 30};", "    int64_t s = scratch_sum(buf, 3);", "    if (s < 0) return 2; // OOM: handle it; no process abort", "    return s == 60 ? 0 : 1;", "}"],
        },
        sel: { export: { rhn: [3], hdr: [8], caller: [5] }, calloc: { rhn: [5], hdr: [4], caller: [6] }, free: { rhn: [5], hdr: [4], caller: [6] } },
      },
      io: {
        stem: "hosted_io", src: "hosted_io.rhn", obj: "hosted_io.o", flags: "", sym: "log_ok", sig: "export c void log_ok()",
        badge: () => ["1 undefined symbol · POSIX write(2)", "warm"], pins: ["write"],
        nm: ["U write", false],
        cap: "Hosted I/O is opt-in: the pure <code>read_be32_c</code> object never pulls platform I/O symbols or the C11 OS shim.",
        files: {
          rhn: ["module demo.io_log;", "", "export c void log_ok() {", "    print(\"ok\\n\");", "}"],
          hdr: ["#pragma once", ...GUARD, "void log_ok(void);", ...UNGUARD],
          caller: ["#include \"hosted_io.h\"", "", ["/* Link with a libc that provides POSIX write(2). */", "cm"], "int main(void) { log_ok(); return 0; }"],
        },
        sel: { export: { rhn: [3], hdr: [5], caller: [4] }, write: { rhn: [4], hdr: [5], caller: [3] } },
      },
      checked: {
        stem: "first_checked", src: "first.rhn", obj: "first_checked.o", flags: " --checked-exports", sym: "read_be32_c", sig: "read_be32_c_checked validates the C boundary, then runs the same proved body. read_be32_c stays callable.",
        badge: () => ["GUARDED ENTRY · STILL 0 UNDEFINED SYMBOLS", ""], pins: [],
        nm: ["✓ 0 undefined symbols", true],
        cap: "Header abridged for the page. <code>read_be32_c_checked</code> takes the same parameters plus a trailing <code>out_result</code> and returns a <code>rhenium_checked_status_t</code>. " + NOALIAS,
        files: {
          rhn: PURE_RHN,
          hdr: ["#pragma once", "#include <stddef.h>", "#include <stdint.h>", ...GUARD, "typedef enum {",
            "    RHENIUM_CHECKED_OK = 0,", "    RHENIUM_CHECKED_ERR_NULL_POINTER = 1,", "    RHENIUM_CHECKED_ERR_OVERLAP = 2,", "    RHENIUM_CHECKED_ERR_PRECONDITION = 3,",
            "    RHENIUM_CHECKED_ERR_REFINEMENT = 4,", "    RHENIUM_CHECKED_ERR_SIZE_OVERFLOW = 5,", "    RHENIUM_CHECKED_ERR_MISALIGNED = 6", "} rhenium_checked_status_t;",
            "uint32_t read_be32_c(", "    const uint8_t* pkt, size_t pkt_len, size_t off);",
            "rhenium_checked_status_t read_be32_c_checked(", "    const uint8_t* pkt, size_t pkt_len, size_t off,", "    uint32_t* out_result);", ...UNGUARD],
          caller: ["#include \"first_checked.h\"", "", "int main(void) {", "    const uint8_t buf[4] = {0x12, 0x34, 0x56, 0x78};", "    uint32_t out = 0;", "    rhenium_checked_status_t st =", "        read_be32_c_checked(buf, 4, 0, &out);", "    return (st == RHENIUM_CHECKED_OK && out == 0x12345678u) ? 0 : 1;", "}"],
        },
        sel: { export: { rhn: [3], hdr: [16, 17], caller: [] }, checked: { rhn: [3], hdr: [18, 19, 20], caller: [6, 7] } },
      },
    };
    /* `checked` compiles the same first.rhn as `pure`, so both share one rhenium-lsp snippet */
    const LSP_ID = { pure: "x4_pure", checked: "x4_pure", alloc: "x4_alloc", io: "x4_io" };
    const ALL_PINS = ["calloc", "free", "write"];
    const STATUS = ["RHENIUM_CHECKED_OK", "RHENIUM_CHECKED_ERR_NULL_POINTER", "RHENIUM_CHECKED_ERR_OVERLAP", "RHENIUM_CHECKED_ERR_PRECONDITION", "RHENIUM_CHECKED_ERR_REFINEMENT", "RHENIUM_CHECKED_ERR_SIZE_OVERFLOW", "RHENIUM_CHECKED_ERR_MISALIGNED"];
    const FAULTS = {
      valid: { label: "Valid", code: 0, call: "const uint8_t buf[4] = {0x12, 0x34, 0x56, 0x78};\nuint32_t v;\nread_be32_c_checked(buf, 4, 0, &v);", why: "Every boundary contract holds, so the proved body runs and stores the big-endian value in v." },
      null: { label: "NULL ptr", code: 1, call: "uint32_t v;\nread_be32_c_checked(NULL, 8, 0, &v);", why: "A non-empty slice with a null pointer is rejected at the boundary." },
      overlap: { label: "Overlap", code: 2, call: "uint32_t buf[2] = {0};   /* aligned storage */\nread_be32_c_checked((const uint8_t*)buf, 8, 0, &buf[1]);", why: "out_result points into the noalias slice pkt; the byte intervals intersect." },
      precond: { label: "Precondition", code: 3, call: "const uint8_t buf[8] = {0};\nuint32_t v;\nread_be32_c_checked(buf, 8, 5, &v);", why: "requires off <= pkt.len - 4 evaluates to false (5 > 4)." },
      misaligned: { label: "Misaligned", code: 6, call: "/* Forming this pointer is already UB in C\n   (C11 §6.3.2.3); the guard catches it at the ABI. */\nconst uint8_t buf[8] = {0};\n_Alignas(4) uint8_t scratch[8] = {0};\nread_be32_c_checked(buf, 8, 0, (uint32_t*)(scratch + 1));", why: "out_result does not meet the target alignment for uint32_t." },
    };

    let mode = "pure", host = "hosted", file = "rhn", selPin = null, fault = null, pktAnim = 0;
    const cables = new Cables(stage);

    boardEl.innerHTML = `<div class="pcb" data-pcb>
        <div class="chip host" data-host><p class="chip-k" data-host-k></p><p class="chip-t" data-host-t></p><p class="chip-s" data-host-s></p></div>
        <div class="dock">
          <div class="dock-top"><button class="dock-link chk" type="button" data-pin="checked" aria-pressed="false" hidden><b>T read_be32_c_checked</b><small>guarded entry point</small></button></div>
          <div class="bus"><i class="packet" data-packet></i><div class="shield" data-shield>C-boundary<br>guard</div></div>
          <div class="dock-bot"><button class="dock-link" type="button" data-pin="export" aria-pressed="false"><b data-export-sym></b><small data-export-cap></small></button></div>
        </div>
        <div class="chip mod"><p class="chip-k" data-mod-k></p><p class="chip-t">Rhenium object</p><p class="chip-s" data-mod-s></p><p class="chip-badge" data-badge></p><div class="chip-pins" data-pins></div></div>
        <div class="rail" data-rail>
          <div class="rail-l"><p class="rail-k" data-rail-k></p><span class="sock shim" data-sock="shim">runtime/rhenium_os.c <i>· opt-in C11 shim for std.io / std.os</i></span></div>
          <div class="rail-r">${ALL_PINS.map(p => `<span class="sock" data-sock="${p}">${p}</span>`).join("")}</div>
          <p class="gap-note" data-gap aria-hidden="true"></p></div>
      </div>`;
    const pcb = $("[data-pcb]", boardEl), pinsEl = $("[data-pins]", boardEl), shield = $("[data-shield]", boardEl), packet = $("[data-packet]", boardEl);
    const exportBtn = $('[data-pin="export"]', boardEl), checkedBtn = $('[data-pin="checked"]', boardEl), railEl = $("[data-rail]", boardEl);
    const cmdFor = () => { const m = MODES[mode]; return `rheniumc -O2${m.flags}${TARGETS[host].flag} --emit-header=${m.stem}.h --emit-obj=${m.obj} ${m.src} && nm -u ${m.obj}`; };

    function renderBoard(user) {
      const m = MODES[mode], T = TARGETS[host], mcu = host === "mcu", checked = mode === "checked";
      pcb.classList.toggle("checked", checked);
      pcb.classList.toggle("has-wires", m.pins.length > 0);
      $("[data-host]", boardEl).classList.toggle("mcu", mcu);
      $("[data-host-k]", boardEl).textContent = T.k;
      $("[data-host-t]", boardEl).textContent = T.t;
      $("[data-host-s]", boardEl).textContent = mcu ? "no OS · no libc · same Rhenium source, compiled for this target" : `cc main.c ${m.obj}  ·  #include "${m.stem}.h"`;
      $("[data-mod-k]", boardEl).textContent = `${m.obj} · ${T.name}`;
      $("[data-mod-s]", boardEl).textContent = m.sig;
      const badge = $("[data-badge]", boardEl), bd = m.badge(T);
      badge.textContent = bd[0];
      badge.className = "chip-badge " + bd[1];
      $("[data-export-sym]", boardEl).textContent = "T " + m.sym;
      $("[data-export-cap]", boardEl).textContent = checked ? "raw export · still callable" : "defined export";
      exportBtn.classList.toggle("sel", selPin === "export");
      exportBtn.setAttribute("aria-pressed", String(selPin === "export"));
      checkedBtn.hidden = !checked;
      checkedBtn.classList.toggle("sel", selPin === "checked");
      checkedBtn.setAttribute("aria-pressed", String(selPin === "checked"));
      shield.className = "shield";
      /* three fixed lanes, so copper traces drop straight down and can never cross */
      pinsEl.innerHTML = ALL_PINS.map(p => m.pins.includes(p) ? `<button class="ppin${selPin === p ? " sel" : ""}" type="button" data-pin="${p}" aria-pressed="${selPin === p}">U ${p}</button>` : "<i></i>").join("");
      $$(".sock", railEl).forEach(s => s.classList.toggle("live", m.pins.includes(s.dataset.sock)));
      railEl.classList.toggle("bare", mcu);
      const need = m.pins.map(p => "<code>" + p + "</code>").join(" and ");
      $("[data-rail-k]", boardEl).innerHTML = mcu
        ? `No libc on this target<small>${m.pins.length ? "Your firmware must supply " + need + " — or keep the module pure." : "Nothing for the linker to resolve."}</small>`
        : `libc<small>${m.pins.length ? "Resolved by your normal link line." : "Not needed by this object."}</small>`;
      $("[data-gap]", boardEl).textContent = m.pins.length ? "" : "0 undefined symbols · no copper";
      const ids = [];
      m.pins.forEach((p, i) => {
        ids.push("w-" + p);
        cables.set("w-" + p, { from: () => $(`.ppin[data-pin="${p}"]`, pinsEl), to: () => $(`.sock[data-sock="${p}"]`, railEl), cls: "c-copper", fromSide: "b", toSide: "t" });
        if (user) Sound.snap(i % 2 === 0);
      });
      cables.keep(ids);
      if (user && !m.pins.length) Sound.clunk();
    }

    function renderNm() {
      if (!nmEl) return;
      const m = MODES[mode], T = TARGETS[host], mcu = host === "mcu";
      let sub;
      if (mode === "pure") {
        sub = `<p class="nm-sub"><b>${T.text}</b> on ${T.name} · no GC · no unwinder · no runtime library.</p>
          <div class="nm-asm" aria-label="${T.name} disassembly of read_be32_c">${T.asm.map(r => `<div class="ar"><span class="ao">${r[0]}</span><span class="am">${r[1]}</span><span class="aa">${r[2]}</span></div>`).join("")}</div>
          <p class="nm-abi">${T.abi}</p>`;
      } else if (mode === "alloc") {
        sub = `<p class="nm-sub">${mcu ? "There is no libc on this target: your firmware must supply <code>calloc</code> and <code>free</code>." : "Exactly two allocator symbols, resolved by libc—and no <code>abort()</code> under <code class=nb>--no-abort-alloc</code>. Failure is a value you handle."}</p>`;
      } else if (mode === "io") {
        sub = `<p class="nm-sub">${mcu ? "There is no POSIX layer on this target: your firmware must supply <code>write</code>, or keep the module pure." : "Predeclared <code>print</code> lowers to POSIX <code>write(2)</code>. The optional <code>std.io</code> / <code>std.os</code> modules opt into the small C11 OS shim, <code>runtime/rhenium_os.c</code>."}</p>`;
      } else {
        sub = `<p class="nm-def">defined · <code>T read_be32_c_checked</code> guarded entry point · <code>T read_be32_c</code> raw export</p>
          <p class="nm-sub">The wrapper validates the C boundary, then runs the same proved body.</p>`;
      }
      nmEl.innerHTML = `<p class="nm-cmd">$ nm -u ${m.obj}</p><p class="nm-out${m.nm[1] ? " ok" : ""}">${esc(m.nm[0])}</p>${sub}`;
    }

    function renderCode2() {
      const m = MODES[mode];
      const labels = { rhn: m.src, hdr: `${m.stem}.h`, caller: "main.c" };
      fileBtns.forEach(b => { b.textContent = labels[b.dataset.x4File]; });
      setPressed(fileBtns, b => b.dataset.x4File === file);
      let sel = selPin && m.sel[selPin] ? m.sel[selPin][file] : null;
      if ((!sel || !sel.length) && mode === "checked" && fault && file === "hdr") sel = [8 + FAULTS[fault].code];
      renderCode(codeEl, m.files[file], sel, file === "rhn" ? { id: LSP_ID[mode] } : { note: file === "hdr" ? "generated C/C++ header" : "C caller" });
      if (capEl) capEl.innerHTML = m.cap;
      if (cmdEl) cmdEl.textContent = cmdFor();
      renderNm();
      cables.schedule();
    }

    function renderInject() {
      if (!injEl) return;
      injEl.hidden = mode !== "checked";
      if (mode !== "checked") return;
      const f = fault ? FAULTS[fault] : null;
      injEl.innerHTML = `<p class="inject-h">Boundary fault injector</p>
        <div class="pills" role="group" aria-label="Call the guarded export from C">${Object.keys(FAULTS).map(k => `<button class="btn" type="button" data-fault="${k}" aria-pressed="${fault === k}">${FAULTS[k].label}</button>`).join("")}</div>
        ${f ? `<pre class="call">${esc(f.call)}</pre>
        <p class="status ${f.code ? "err" : "ok"}" aria-live="polite">→ ${STATUS[f.code]} (${f.code})${f.code ? " · proved body not run" : " · proved body runs"}<small>${esc(f.why)}</small></p>` : `<p class="status"><small>Pick a call to see the status code the guarded entry point returns.</small></p>`}
        <div class="codes">${STATUS.map((s, i) => `<span class="${f && f.code === i ? "on" : ""}">${s.replace("RHENIUM_CHECKED_", "")} = ${i}</span>`).join("")}</div>
        <p class="inject-f">The raw export <code>read_be32_c</code> stays callable when you want zero wrapper overhead.</p>`;
    }

    function firePacket(ok) {
      shield.className = "shield";
      if (!packet || typeof packet.animate !== "function" || reduced()) { shield.classList.add(ok ? "ok" : "err"); if (ok) Sound.clunk(); else Sound.buzz(); return; }
      clearTimeout(pktAnim);
      /* the bus runs left→right on wide boards and top→bottom once the board stacks */
      const prop = window.matchMedia && window.matchMedia("(max-width: 900px)").matches ? "top" : "left";
      const kf = (a, b, o = 1) => [{ [prop]: a, opacity: 1 }, { [prop]: b, opacity: o }];
      packet.animate(kf("0%", "50%"), { duration: 300, easing: "ease-in" });
      pktAnim = setTimeout(() => {
        shield.classList.add(ok ? "ok" : "err");
        if (ok) { Sound.clunk(); packet.animate(kf("50%", "100%"), { duration: 280, easing: "ease-out" }); }
        else { Sound.buzz(); packet.animate(kf("50%", "8%", 0), { duration: 420, easing: "ease-out" }); }
      }, 290);
    }

    function renderAll(user) {
      setPressed(modeBtns, b => b.dataset.x4Mode === mode);
      setPressed(hostBtns, b => b.dataset.x4Host === host);
      renderBoard(user);
      renderCode2();
      renderInject();
    }

    modeBtns.forEach(b => b.addEventListener("click", () => {
      if (mode === b.dataset.x4Mode) return;
      mode = b.dataset.x4Mode;
      selPin = null;
      fault = null;
      renderAll(true);
      announce(`${b.textContent.trim()}: ${MODES[mode].nm[1] ? "zero undefined symbols" : "undefined symbols " + MODES[mode].pins.join(", ")}`);
    }));
    hostBtns.forEach(b => b.addEventListener("click", () => {
      host = b.dataset.x4Host;
      Sound.relay();
      renderAll(false);
      announce(host === "mcu" ? "Target: bare-metal aarch64-none-elf. Build command, code size and ABI updated." : "Target: hosted x86-64 C or C++ executable. Build command, code size and ABI updated.");
    }));
    fileBtns.forEach(b => b.addEventListener("click", () => { file = b.dataset.x4File; renderCode2(); announce(`Showing ${b.textContent}`); }));
    boardEl.addEventListener("click", ev => {
      const pin = ev.target.closest ? ev.target.closest("[data-pin]") : null;
      if (!pin) return;
      const id = pin.dataset.pin;
      selPin = selPin === id ? null : id;
      Sound.snap(Boolean(selPin));
      renderBoard(false);
      renderCode2();
      const again = $(`[data-pin="${id}"]`, boardEl);
      if (again) again.focus();
      const name = id === "export" ? MODES[mode].sym : id === "checked" ? "read_be32_c_checked" : id;
      if (selPin) announce(`Symbol ${name}: highlighted in ${file === "rhn" ? "the Rhenium source" : file === "hdr" ? "the header" : "main.c"}`);
    });
    if (injEl) injEl.addEventListener("click", ev => {
      const b = ev.target.closest ? ev.target.closest("[data-fault]") : null;
      if (!b) return;
      fault = b.dataset.fault;
      const f = FAULTS[fault];
      renderInject();
      renderCode2();
      firePacket(f.code === 0);
      const again = $(`[data-fault="${fault}"]`, injEl);
      if (again) again.focus();
      announce(`${f.label}: status ${STATUS[f.code]}, ${f.code}`);
    });

    renderAll(false);
    return root;
  }

  /* ═════════ EXHIBIT 05 — verified performance & real-world codecs bench ═════════ */
  function initExhibit05() {
    const root = $("[data-x5]");
    if (!root) return null;
    const tabs = $$("[data-x5-tab]", root), ctl = $("[data-x5-ctl]", root), body = $("[data-x5-body]", root);
    if (!ctl || !body) return null;

    const PARITY = [
      { name: "base64_decode", r: 0.892, lo: 0.887, hi: 0.894, fast: true, note: " · −10.8%" },
      { name: "crc32_scalar", r: 1.000, lo: 0.980, hi: 1.011 },
      { name: "adler32_scalar", r: 1.000, lo: 0.993, hi: 1.014 },
      { name: "utf8_validate (ASCII)", r: 1.002, lo: 0.998, hi: 1.005 },
      { name: "binary_search (2K)", r: 1.003, lo: 0.992, hi: 1.014 },
      { name: "png_paeth (grad)", r: 1.003, lo: 0.996, hi: 1.010 },
      { name: "utf8_validate (mixed)", r: 0.986, lo: 0.984, hi: 0.999, extra: true },
      { name: "binary_search (50K)", r: 0.998, lo: 0.982, hi: 1.020, extra: true },
      { name: "binary_search (8M)", r: 0.999, lo: 0.994, hi: 1.002, extra: true },
      { name: "png_paeth (rand)", r: 1.001, lo: 0.991, hi: 1.007, extra: true },
    ];
    const BEYOND = [
      { id: "weekly_hist", label: "weekly_hist", sub: "a / 7", sse2: 0.536, avx2: 0.519, skx: 0.554, ref: "tuned C", c: { sse2: 0.535, avx2: 0.518, skx: 0.553 },
        type: "u16 where 0..=4095", llvm: "!range !{i16 0, i16 4096}", asm: "/7 lowered 8 → 2 insns",
        cmp: "A UB-free multiply-shift ((uint64_t)a * 74899u) >> 19, or C++20 -fstrict-enums, matches on all three targets.",
        cost: "Raw-input validation scan: 0.728 / 0.736 / 1.349 ns/row (SSE2 / AVX2 / SKX), excluded from the kernel timing. __builtin_assume did not recover this in Clang (0.988–1.012×)." },
      { id: "x8_block_tu", label: "x8_block_tu", sub: "vs. defensive separate-TU C <span style='white-space:nowrap'>(-fno-lto)</span>", sse2: 0.753, avx2: 0.762, skx: 0.711, ref: "unchecked C", refFaster: true, c: { sse2: 0.606, avx2: 0.617, skx: 0.641 },
        type: "Cross-module .rhi requires", llvm: "Omitted callee checks", asm: "Zero per-call guards",
        cmp: "The 1.00× baseline is defensive separate-TU C (-fno-lto). Unchecked separate-TU C (0.606–0.641×) and LTO/static-inline C (0.479–0.632×) are faster than Rhenium here.",
        cost: "Rhenium's callee passes 9 machine arguments vs. 6 for unchecked C; the advantage is checked separate-TU safety vs. defensive C." },
      { id: "hdr10_gain", label: "hdr10_gain", sub: "10×5-bit", sse2: 0.737, avx2: 0.775, skx: 0.759, ref: "tuned C", c: { sse2: 0.735, avx2: 0.769, skx: 0.758 },
        type: "u16 where 0..=1023 × 0..=31", llvm: "Known-bits narrow range", asm: "16-bit pmullw vs. 32-bit",
        cmp: "A UB-free 16-bit truncating multiply matches on all three targets (0.735–0.769×); explicit & masks match on AVX2/SKX (0.774/0.761×) and trail on SSE2 (0.788×).",
        cost: "Separate raw-input scan costs 0.84–0.87 ns/px (~9–11 passes to amortize), excluded from the kernel timing." },
      { id: "vertex_div12", label: "vertex_div12", sub: "off / 12", sse2: 0.998, avx2: 0.880, skx: 0.903, ref: "unchecked C", c: { sse2: 0.999, avx2: 0.881, skx: 0.901 },
        type: "u32 where self % 12 == 0", llvm: "udiv exact i32 %off, 12", asm: "Exact mul inverse (AVX2/SKX)",
        cmp: "An unchecked hand-written exact inverse matches on AVX2/SKX; SSE2 is at parity (0.998×).",
        cost: "__builtin_assume(off % 12 == 0) did not help Clang (0.995–1.002×). Validation scan costs 1.25–1.32 ns/vert (~39–54 passes on AVX2/SKX; never amortizes on SSE2), excluded from the kernel timing." },
      { id: "avg12_u16", label: "avg12_u16", sub: "", sse2: 1.056, avx2: 0.996, skx: 0.990, ref: "C baseline", c: { sse2: 1.000, avx2: 1.000, skx: 1.000 }, noRef: true,
        type: "u16 where 0..=4095",
        per: {
          sse2: { small: "95% CI [0.991, 1.155] (spans parity)", llvm: "!range metadata narrows IR; pavgw missed on SSE2", asm: "1.056× · 95% CI [0.991, 1.155]",
            cmp: "On SSE2 the point estimate is 1.056× with a 95% CI of [0.991, 1.155] (spans parity; 1.016–1.056× across separate runs). Range-driven narrowing prevents LLVM from matching pavgw on baseline SSE2.",
            cost: "Shown as a case where a proof fact did not help." },
          avx2: { small: "parity with C", llvm: "!range metadata (no regression on AVX2)", asm: "0.996× · parity", cmp: "Parity with the C baseline on this target.", cost: "Within run-to-run noise on this target." },
          skx: { small: "parity with C", llvm: "!range metadata (no regression on SKX)", asm: "0.990× · parity", cmp: "Parity with the C baseline on this target.", cost: "Within run-to-run noise on this target." },
        } },
    ];
    const TARGETS = { sse2: "x86-64 (SSE2)", avx2: "AVX2", skx: "Skylake-AVX512" };
    const LIBS = [
      { id: "decimal", name: "decimal.f64", ob: "905 obligations · bit-exact IEEE-754", rows: [
        { w: "long_40_80d", rival: "-O3 fast_float", x: 2.06, abs: "82.20 vs 169.24 ns/float" },
        { w: "sci_mixed", rival: "-O3 fast_float", x: 1.16, abs: "48.52 vs 56.30 ns/float" },
        { w: "mesh_6dec", rival: "-O3 fast_float", x: 1.12, abs: "24.23 vs 27.05 ns/float" },
        { w: "canada_coords (tight)", rival: "-O3 fast_float", x: 1.01, abs: "23.78 vs 23.93 ns/float" },
        { w: "canada_coords (stream)", rival: "-O3 fast_float", x: 0.97, abs: "24.72 vs 23.93 ns/float" },
        { w: "canada_coords (tight)", rival: "glibc strtod", x: 7.93, abs: "23.78 vs 188.63 ns/float" } ] },
      { id: "json", name: "json.pull", ob: "850 obligations · vs simdjson Haswell AVX2", rows: [
        { w: "canada.json", rival: "simdjson_raw", x: 1.15, abs: "488.9 vs 426.8 MiB/s" },
        { w: "gsoc-2018.json", rival: "simdjson_unescaped", x: 1.33, abs: "2,924.5 vs 2,204.3 MiB/s" },
        { w: "gsoc-2018.json", rival: "simdjson_raw", x: 0.83, abs: "2,924.5 vs 3,529.4 MiB/s" },
        { w: "canada_bbox", rival: "simdjson_bbox", x: 0.94, abs: "561.6 vs 595.6 MiB/s" } ] },
      { id: "zlib", name: "zlib v2", ob: "6,829 obligations across zlib suite · Silesia-12, 202.1 MiB", rows: [
        { w: "Deflate v2 L1", rival: "-O3 libdeflate", x: 1.05, abs: "147.8 vs 140.7 MiB/s · size +7.76%" },
        { w: "Deflate v2 L6", rival: "sys_zlib", x: 2.36, abs: "46.8 vs 19.8 MiB/s · size +0.66%" },
        { w: "Deflate v2 L6", rival: "-O3 libdeflate", x: 0.68, abs: "46.8 vs 69.0 MiB/s · size +1.72%" },
        { w: "Inflate v2", rival: "sys_zlib", x: 1.84, abs: "443.9 vs 240.8 MiB/s" },
        { w: "Inflate v2", rival: "-O3 libdeflate", x: 0.62, abs: "443.9 vs 713.9 MiB/s" } ] },
      { id: "crypto", name: "crypto", ob: "3,958 obligations · secret-typed · runtime AVX-512 dispatch", rows: [
        { w: "ChaCha20-Poly1305 (64 B)", rival: "OpenSSL 3.5.9", x: 3.87, abs: "205.3 vs 53.1 MiB/s" },
        { w: "ChaCha20-Poly1305 (1 KiB)", rival: "OpenSSL 3.5.9", x: 1.86, abs: "957.8 vs 515.8 MiB/s" },
        { w: "ChaCha20-Poly1305 (1 MiB)", rival: "OpenSSL 3.5.9 asm", x: 0.69, abs: "1,077.9 vs 1,571.9 MiB/s" },
        { w: "BLAKE3 (1 MiB)", rival: "-O3 scalar C", x: 5.77, abs: "2,082.7 vs 361.2 MiB/s" },
        { w: "SHA-256 (64 B)", rival: "OpenSSL 3.5.9", x: 1.19, abs: "87.5 vs 73.3 MiB/s" },
        { w: "SHA-256 (1 MiB)", rival: "OpenSSL 3.5.9 asm", x: 0.62, abs: "183.3 vs 298.0 MiB/s" } ] },
      { id: "lz4", name: "lz4", ob: "1,165 obligations · Silesia-12, 202.1 MiB", rows: [
        { w: "Frame decompress", rival: "-O3 liblz4", x: 0.83, abs: "1,513.7 vs 1,819.3 MiB/s" },
        { w: "Frame compress", rival: "-O3 liblz4", x: 0.77, abs: "291.8 vs 380.1 MiB/s · size +1.32%" },
        { w: "Block decompress", rival: "-O3 liblz4", x: 0.73, abs: "2,195.3 vs 2,990.1 MiB/s" } ] },
    ];

    let tab = "libs", all10 = false, target = "avx2", pick = "weekly_hist", lib = "all";
    const f3 = v => v.toFixed(3), pct = v => clamp(v, 0, 100).toFixed(2);

    const rowHtml = ({ name, sub, cls = "", marks, val, small, id, sel, title }) => {
      const tag = id ? "button" : "div";
      return `<${tag} class="prow ${cls}${sel ? " is-sel" : ""}"${id ? ` type="button" data-pick="${id}" aria-pressed="${Boolean(sel)}"` : ""}${title ? ` title="${title}"` : ""}>
        <span class="pname">${name}${sub ? `<small>${sub}</small>` : ""}</span><span class="ptrack">${marks}</span><span class="pval">${val}${small ? `<small>${small}</small>` : ""}</span></${tag}>`;
    };
    const axisHtml = ticks => `<div class="axis" aria-hidden="true"><span class="axis-t">${ticks.map(t => `<span class="${t[2] || ""}" style="left:${pct(t[0])}%">${t[1]}</span>`).join("")}</span></div>`;
    function growBars() {
      const bars = $$(".bar[data-w]", body);
      if (reduced()) { bars.forEach(b => { b.style.width = b.dataset.w + "%"; }); return; }
      requestAnimationFrame(() => requestAnimationFrame(() => bars.forEach(b => { b.style.width = b.dataset.w + "%"; })));
    }

    function renderParity() {
      const lo = 0.85, hi = 1.05, p = v => ((v - lo) / (hi - lo)) * 100;
      const rows = PARITY.filter(d => all10 || !d.extra);
      const band = `<i class="band" style="left:${pct(p(0.989))}%;width:${pct(p(1.006) - p(0.989))}%"></i><i class="refl" style="left:${pct(p(1))}%"></i>`;
      body.innerHTML = `<p class="bench-lead"><code>base64_decode</code> takes 10.8% less time than the matched Clang build (0.892×, via verified <code>add nuw</code> induction). Rewrite both C guards as <code>sp &lt; limit</code> and Clang matches. ${all10 ? "Across all ten datasets the other nine sit between 0.986× and 1.003×." : "The other five land within 0.3% of Clang -O2."}</p>
        <p class="dir"><span class="dir-a" aria-hidden="true">←</span> Elapsed time vs Clang 21.1.3 -O2 · lower is faster</p>
        <div class="plot" role="group" aria-label="Matched kernels, elapsed time relative to Clang -O2">
          ${axisHtml([[p(0.85), "0.85×"], [p(0.9), "0.90×"], [p(0.95), "0.95×"], [p(1), "1.000× Clang", "ref"], [p(1.05), "1.05×"]])}
          ${rows.map(d => rowHtml({
            name: d.name, cls: d.fast ? "m-fast" : "",
            marks: `${band}<i class="whisk" style="left:${pct(p(d.lo))}%;width:${pct(p(d.hi) - p(d.lo))}%"></i><i class="dot" style="left:${pct(p(d.r))}%"></i>`,
            val: `${f3(d.r)}×`, small: `95% CI [${f3(d.lo)}, ${f3(d.hi)}]${d.note || ""}`,
            title: `${d.name}: ${f3(d.r)}× the elapsed time of Clang -O2`,
          })).join("")}
        </div>
        <div class="legend"><span><i class="l-fast"></i>10.8% less time (base64_decode)</span><span><i></i>parity with Clang</span><span><i class="l-band"></i>A/A control range 0.989×–1.006× (Clang timed against itself)</span><span><i class="l-ref"></i>1.000× = Clang</span></div>
        <p class="caveat"><strong>Skylake-AVX512:</strong> all six headline kernels land between <code>0.897×</code> and <code>1.008×</code>. All proved with <strong>0 bounds checks</strong>.</p>`;
    }

    const fieldsOf = d => (d.per ? { ...d, ...d.per[target] } : d);
    function traceHtml(d0) {
      const d = fieldsOf(d0);
      return `<p class="trace-h">${d.label} — circuit trace · ${TARGETS[target]}</p>
          <div class="trace-line">
            <div class="tnode n1"><p class="tnode-k">1. Checked type</p><p class="tnode-v">${esc(d.type)}</p></div><i class="twire" aria-hidden="true"></i>
            <div class="tnode n2"><p class="tnode-k">2. LLVM fact</p><p class="tnode-v">${esc(d.llvm)}</p></div><i class="twire w2" aria-hidden="true"></i>
            <div class="tnode n3"><p class="tnode-k">3. Machine code</p><p class="tnode-v">${esc(d.asm)}</p></div>
          </div>
          <p class="caveat"><strong>C comparison:</strong> ${esc(d.cmp)} <strong>Validation cost:</strong> ${esc(d.cost)}</p>`;
    }
    function renderBeyond() {
      const hi = 1.12, p = v => (v / hi) * 100;
      const sel = BEYOND.find(d => d.id === pick) || BEYOND[0];
      body.innerHTML = `<p class="bench-lead">Refinement types and cross-module contracts hand LLVM facts plain C doesn't carry. Black ticks mark hand-tuned C. Measured on <strong>${TARGETS[target]}</strong>; kernel timings exclude raw-input validation scans.</p>
        <p class="dir"><span class="dir-a" aria-hidden="true">←</span> Elapsed time vs C -O2 · lower is faster</p>
        <div class="plot" aria-label="Where proofs help, elapsed time relative to C -O2">
          ${axisHtml([[p(0), "0"], [p(0.25), "0.25×"], [p(0.5), "0.50×"], [p(0.75), "0.75×"], [p(1), "1.00× C", "ref"]])}
          ${BEYOND.map(d0 => {
            const d = fieldsOf(d0), v = d[target], c = d.c[target];
            return rowHtml({
              id: d.id, sel: d.id === sel.id, name: d.label, sub: d.sub, cls: v < 0.95 ? "m-fast" : "",
              marks: `<i class="refl" style="left:${pct(p(1))}%"></i><i class="bar" data-w="${pct(p(v))}" style="left:0;width:0"></i>${d.noRef ? "" : `<i class="tick" style="left:${pct(p(c))}%"></i>`}`,
              val: `${f3(v)}×`, small: d.noRef ? d.small : `${d.ref}: ${f3(c)}×${d.refFaster ? " (faster)" : ""}`,
              title: `${d.label}: ${f3(v)}× the elapsed time of the C baseline on ${TARGETS[target]}`,
            });
          }).join("")}
        </div>
        <div class="legend"><span><i class="l-fast"></i>Rhenium, at least 5% less time than the C baseline</span><span><i></i>other kernels (near parity or 95% CI spans 1.00×)</span><span><i class="l-tick"></i>tuned / unchecked C reference</span><span><i class="l-ref"></i>1.00× = C -O2 baseline</span></div>
        <div class="trace" aria-live="polite" data-trace>${traceHtml(sel)}</div>`;
    }

    function renderLibs() {
      const lo = Math.log(0.4), hi = Math.log(9), p = v => ((Math.log(v) - lo) / (hi - lo)) * 100;
      const one = p(1);
      const groups = LIBS.filter(g => lib === "all" || g.id === lib);
      body.innerHTML = `<p class="bench-lead">Six libraries written in pure Rhenium, every obligation replayed by the offline kernel. Five race the C and C++ people ship—wins and rival leads on the same chart.</p>
        <div class="certstrip">
          <p class="cert-big">16,183<small>proofs verified offline</small></p>
          <div class="cert-sum">
            <p class="cert-line"><b>6 libraries · 14/14 modules</b> · 16,183 proofs verified offline · 0 <code>unsafe</code> · 0 traps · 0 prover-trusted steps</p>
            <ul class="cert-libs"><li><b>decimal.f64</b> 905</li><li><b>json.pull</b> 850</li><li><b>zlib</b> 6,829</li><li><b>crypto</b> 3,958</li><li><b>lz4</b> 1,165</li><li><b>png</b> 2,476 <span>(certified)</span></li></ul>
          </div>
        </div>
        <p class="dir">Higher is faster (speedup vs rival) <span class="dir-a" aria-hidden="true">→</span></p> <span class="pill">Log scale</span>
        <div class="plot" aria-label="Verified libraries, speedup versus rival, log scale, higher is faster">
          ${axisHtml([[p(0.5), "0.5×"], [one, "1× rival", "ref"], [p(2), "2×"], [p(4), "4×"], [p(8), "8×"]])}
          ${groups.map(g => `<div class="pgroup"><b>${g.name}</b><span>${g.ob}</span></div>` + g.rows.map(r => {
            const lead = r.x >= 1, x = p(r.x);
            return rowHtml({
              name: r.w, sub: "vs " + r.rival, cls: lead ? "m-fast" : "m-slow",
              marks: `<i class="refl" style="left:${pct(one)}%"></i><i class="bar${lead ? "" : " neg"}" data-w="${pct(Math.abs(x - one))}" style="left:${pct(lead ? one : x)}%;width:0"></i>`,
              val: `${r.x.toFixed(2)}× <span class="tag">${lead ? "Rhenium leads" : "rival leads"}</span>`, small: r.abs,
              title: `${g.name} ${r.w}: ${r.x.toFixed(2)}× the speed of ${r.rival} (${r.abs}; Rhenium first)`,
            });
          }).join("")).join("")}
        </div>
        <div class="legend"><span><i class="l-fast"></i>verified Rhenium is faster</span><span><i class="l-slow"></i>rival is faster</span><span><i class="l-ref"></i>1× = rival · log scale</span></div>
        <p class="caveat">Measured on Intel Xeon Silver 4110 (x86-64-v3, pinned core, Clang/LLVM 21.1.3 backend, OpenSSL 3.5.9). Numbers read "Rhenium vs rival"; log scale.</p>`;
    }

    function renderCtl() {
      if (tab === "parity") {
        ctl.innerHTML = `<button class="btn btn-toggle" type="button" aria-pressed="${all10}" data-x5-all>All 10 datasets</button>`;
      } else if (tab === "beyond") {
        ctl.innerHTML = `<div class="switch switch-sm" role="group" aria-label="Target CPU">${Object.keys(TARGETS).map(k => `<button class="sw" type="button" aria-pressed="${target === k}" data-x5-tgt="${k}">${TARGETS[k]}</button>`).join("")}</div>`;
      } else {
        const opts = [["all", "All"], ...LIBS.map(g => [g.id, g.name])];
        ctl.innerHTML = `<div class="switch switch-sm" role="group" aria-label="Library">${opts.map(o => `<button class="sw" type="button" aria-pressed="${lib === o[0]}" data-x5-lib="${o[0]}">${o[1]}</button>`).join("")}</div>`;
      }
    }
    function renderBody() {
      if (tab === "parity") renderParity();
      else if (tab === "beyond") renderBeyond();
      else renderLibs();
      growBars();
    }

    tabs.forEach(t => t.addEventListener("click", () => {
      tab = t.dataset.x5Tab;
      setPressed(tabs, b => b.dataset.x5Tab === tab);
      renderCtl();
      renderBody();
      Sound.relay();
      announce(`Showing ${t.textContent.trim()}. ${tab === "libs" ? "Higher is faster." : "Lower is faster."}`);
    }));
    ctl.addEventListener("click", ev => {
      const b = ev.target.closest ? ev.target.closest("button") : null;
      if (!b) return;
      if (b.hasAttribute("data-x5-all")) {
        all10 = !all10;
        b.setAttribute("aria-pressed", String(all10));
        announce(all10 ? "Showing all 10 matched datasets" : "Showing 6 headline kernels");
      } else if (b.dataset.x5Tgt) {
        target = b.dataset.x5Tgt;
        setPressed($$("[data-x5-tgt]", ctl), x => x.dataset.x5Tgt === target);
        announce(`Target switched to ${TARGETS[target]}`);
      } else if (b.dataset.x5Lib) {
        lib = b.dataset.x5Lib;
        setPressed($$("[data-x5-lib]", ctl), x => x.dataset.x5Lib === lib);
        announce(`Showing ${b.textContent}`);
      } else return;
      Sound.click();
      renderBody();
    });
    /* selecting a row only moves the highlight and swaps the trace: the chart is not redrawn */
    body.addEventListener("click", ev => {
      const r = ev.target.closest ? ev.target.closest("[data-pick]") : null;
      if (!r || r.dataset.pick === pick) return;
      pick = r.dataset.pick;
      Sound.snap(true);
      $$("[data-pick]", body).forEach(row => {
        const on = row.dataset.pick === pick;
        row.classList.toggle("is-sel", on);
        row.setAttribute("aria-pressed", String(on));
      });
      const tr = $("[data-trace]", body), d = BEYOND.find(x => x.id === pick);
      if (tr && d) tr.innerHTML = traceHtml(d);
    });

    renderCtl();
    renderBody();
    return root;
  }

  /* ═════════ boot ═════════
   * Progressive enhancement is per exhibit: a section only swaps its static fallback for the live
   * instrument (.is-live) once its own init has succeeded. One failure never blanks the page.
   */
  try { Lsp.bind(); Lsp.load(); } catch (err) { if (window.console && console.warn) console.warn("[rhenium] rhenium-lsp hovers disabled:", err); }
  [initSoundToggle, initInstallSwitchers, initFilmPlayer].forEach(fn => {
    try { fn(); } catch (err) { if (window.console && console.warn) console.warn("[rhenium] " + fn.name + " disabled:", err); }
  });
  [["[data-x1]", initExhibit01], ["[data-x2]", initExhibit02], ["[data-x3]", initExhibit03], ["[data-x4]", initExhibit04], ["[data-x5]", initExhibit05]].forEach(([sel, fn]) => {
    const el = $(sel);
    if (!el) return;
    el.classList.add("is-live"); /* instruments must be laid out while they initialise */
    let ok = false;
    try { ok = Boolean(fn()); } catch (err) {
      if (window.console && console.warn) console.warn("[rhenium] " + fn.name + " disabled:", err);
    }
    if (!ok) el.classList.remove("is-live");
  });
})();
