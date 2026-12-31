/* Rhenium Product Landing Page Interactions
 * Vanilla ES6+, zero dependencies, accessible keyboard & focus management,
 * WCAG 2.2.2 pauseable background loop, desktop SVG + native mobile charts.
 */
(() => {
  "use strict";

  const liveEl = document.querySelector("[data-live-announce]");
  function announce(msg) {
    if (!liveEl) return;
    liveEl.textContent = "";
    requestAnimationFrame(() => { liveEl.textContent = msg; });
  }

  function bindGroupArrows(container) {
    const btns = Array.from(container.querySelectorAll("button"));
    if (btns.length < 2) return;
    container.addEventListener("keydown", ev => {
      if (ev.key !== "ArrowLeft" && ev.key !== "ArrowRight" && ev.key !== "Home" && ev.key !== "End") return;
      const idx = btns.indexOf(document.activeElement);
      if (idx < 0) return;
      ev.preventDefault();
      let next = idx;
      if (ev.key === "ArrowRight") next = (idx + 1) % btns.length;
      else if (ev.key === "ArrowLeft") next = (idx - 1 + btns.length) % btns.length;
      else if (ev.key === "Home") next = 0;
      else if (ev.key === "End") next = btns.length - 1;
      btns[next].focus();
      btns[next].click();
    });
  }

  document.querySelectorAll('[role="group"]').forEach(bindGroupArrows);

  function copyText(text, btn, idleLabel) {
    const ok = () => {
      btn.textContent = "Copied";
      btn.classList.add("copied");
      announce("Copied to clipboard");
      setTimeout(() => {
        btn.textContent = idleLabel;
        btn.classList.remove("copied");
      }, 1500);
    };
    const fail = () => {
      btn.textContent = "Copy failed";
      announce("Clipboard copy unavailable; select the command manually");
      setTimeout(() => { btn.textContent = idleLabel; }, 2200);
    };
    if (navigator.clipboard && window.isSecureContext) {
      navigator.clipboard.writeText(text).then(ok).catch(fail);
      return;
    }
    try {
      const ta = document.createElement("textarea");
      ta.value = text;
      ta.style.position = "fixed";
      ta.style.opacity = "0";
      document.body.appendChild(ta);
      ta.select();
      const copied = document.execCommand("copy");
      document.body.removeChild(ta);
      if (copied) ok();
      else fail();
    } catch {
      fail();
    }
  }

  /* 1. TERMINAL | AGENT Install Switchers (Terminal default, synced across Hero + Closing Band) */
  function initInstallSwitchers() {
    const COMMANDS = {
      terminal: {
        prompt: "$",
        text: "git clone https://github.com/rhenium-lang/rhenium && cd rhenium && make -j$(nproc)",
      },
      agent: {
        prompt: "›",
        text: "Set up Rhenium from https://github.com/rhenium-lang/rhenium, then read its agent skill file before writing code.",
      },
    };

    const boxes = Array.from(document.querySelectorAll("[data-install-box]"));
    if (!boxes.length) return;

    let mode = "terminal";
    try {
      const saved = localStorage.getItem("rhn.installMode");
      if (saved === "agent" || saved === "terminal") mode = saved;
    } catch {}

    function renderAll() {
      const cfg = COMMANDS[mode];
      boxes.forEach(box => {
        box.querySelectorAll("[data-inst-tab]").forEach(btn => {
          btn.setAttribute("aria-pressed", String(btn.dataset.instTab === mode));
        });
        const promptEl = box.querySelector("[data-inst-prompt]");
        const codeEl = box.querySelector("[data-inst-code]");
        if (promptEl) promptEl.textContent = cfg.prompt;
        if (codeEl) codeEl.textContent = cfg.text;
      });
    }

    boxes.forEach(box => {
      box.querySelectorAll("[data-inst-tab]").forEach(btn => {
        btn.addEventListener("click", () => {
          mode = btn.dataset.instTab;
          try { localStorage.setItem("rhn.installMode", mode); } catch {}
          renderAll();
          announce(mode === "agent" ? "Switched to coding agent prompt" : "Switched to terminal build command");
        });
      });
      const copyBtn = box.querySelector("[data-inst-copy]");
      if (copyBtn) {
        copyBtn.addEventListener("click", () => copyText(COMMANDS[mode].text, copyBtn, "Copy"));
      }
    });
    renderAll();
  }

  /* 2. Hero Silent Rotor Loop (WCAG 2.2.2 Pauseable + Reduced-Motion Safe) + Modal Film Player */
  function initFilmPlayer() {
    const heroVideo = document.querySelector("video[data-hero-loop]");
    const loopBtn = document.querySelector("[data-loop-toggle]");
    const reduced = window.matchMedia && window.matchMedia("(prefers-reduced-motion: reduce)").matches;
    const saveData = navigator.connection && navigator.connection.saveData;
    let userPaused = Boolean(reduced || saveData);
    let inView = true;

    function syncLoopBtn() {
      if (!loopBtn) return;
      loopBtn.setAttribute("aria-pressed", String(userPaused));
      loopBtn.textContent = userPaused ? "Play" : "Pause";
      loopBtn.setAttribute("aria-label", userPaused ? "Play background loop" : "Pause background loop");
    }

    function ensureSourcesLoaded() {
      if (!heroVideo || heroVideo.dataset.loaded) return;
      heroVideo.dataset.loaded = "1";
      heroVideo.querySelectorAll("source[data-src]").forEach(s => {
        s.src = s.dataset.src;
      });
      heroVideo.load();
    }

    function updateLoopPlayback() {
      if (!heroVideo) return;
      if (userPaused || !inView || (modal && modal.open)) {
        heroVideo.pause();
      } else {
        ensureSourcesLoaded();
        heroVideo.play().catch(() => {});
      }
    }

    const modal = document.querySelector("[data-film-modal]");
    const modalVideo = modal ? modal.querySelector("[data-modal-video]") : null;
    const filmTabs = modal ? Array.from(modal.querySelectorAll("[data-film-tab]")) : [];

    if (heroVideo) {
      if (!userPaused) {
        ensureSourcesLoaded();
        heroVideo.play().catch(() => {});
      }
      if ("IntersectionObserver" in window) {
        const io = new IntersectionObserver(entries => {
          inView = Boolean(entries[0] && entries[0].isIntersecting);
          updateLoopPlayback();
        }, { threshold: 0.1 });
        io.observe(heroVideo);
      }
    }

    if (loopBtn) {
      syncLoopBtn();
      loopBtn.addEventListener("click", () => {
        userPaused = !userPaused;
        syncLoopBtn();
        updateLoopPlayback();
        announce(userPaused ? "Background loop paused" : "Background loop playing");
      });
    }

    if (!modal || !modalVideo) return;

    const FILMS = {
      tech: { src: "assets/media/tech-34s.mp4", poster: "assets/media/rotor-poster.jpg" },
      seated: { src: "assets/media/seated-28s.mp4", poster: "assets/media/rotor-poster.jpg" },
    };

    function selectFilm(key, autoplay) {
      const f = FILMS[key] || FILMS.tech;
      filmTabs.forEach(t => t.setAttribute("aria-pressed", String(t.dataset.filmTab === key)));
      if (modalVideo.getAttribute("src") !== f.src) {
        modalVideo.src = f.src;
        modalVideo.poster = f.poster;
        modalVideo.load();
      }
      if (autoplay) modalVideo.play().catch(() => {});
    }

    function openFilm(key) {
      if (heroVideo) heroVideo.pause();
      selectFilm(key, true);
      if (typeof modal.showModal === "function") modal.showModal();
    }

    function closeFilm() {
      modalVideo.pause();
      if (modal.open) modal.close();
      updateLoopPlayback();
    }

    document.querySelectorAll("[data-open-film]").forEach(el => {
      el.addEventListener("click", ev => {
        if (typeof modal.showModal !== "function") return;
        ev.preventDefault();
        openFilm(el.dataset.openFilm);
      });
    });

    filmTabs.forEach(tab => {
      tab.addEventListener("click", () => selectFilm(tab.dataset.filmTab, true));
    });

    const closeBtn = modal.querySelector("[data-film-close]");
    if (closeBtn) closeBtn.addEventListener("click", closeFilm);
    modal.addEventListener("cancel", () => { modalVideo.pause(); updateLoopPlayback(); });
    modal.addEventListener("click", ev => {
      const r = modal.getBoundingClientRect();
      if (ev.clientX < r.left || ev.clientX > r.right || ev.clientY < r.top || ev.clientY > r.bottom) {
        closeFilm();
      }
    });
  }

  /* 3. Module 01 — Proof -> Assembly Live Scrubber */
  function initModule01() {
    const root = document.querySelector("[data-m1]");
    if (!root) return;

    const STATES = [
      {
        pill: ["REJECTED · exit 1", "err"],
        valText: "Step 1 of 3: Guard overflow, rejected",
        cmd: "rheniumc --check net/frame.rhn",
        raw: `module net.frame;\n\npub u32 read_be32(const u8[] pkt, usize off)\nrequires off + 4 <= pkt.len\n{\n    u32 b0 = u32(pkt[off]);\n    u32 b1 = u32(pkt[off + 1]);\n    u32 b2 = u32(pkt[off + 2]);\n    u32 b3 = u32(pkt[off + 3]);\n    return (b0 << 24) | (b1 << 16) | (b2 << 8) | b3;\n}`,
        lines: [
          [1, '<span class="tk-kw">module</span> net.frame;'],
          [2, ""],
          [3, '<span class="tk-kw">pub</span> <span class="tk-ty">u32</span> <span class="tk-fn">read_be32</span>(<span class="tk-kw">const</span> <span class="tk-ty">u8</span>[] pkt, <span class="tk-ty">usize</span> off)'],
          [4, '<span class="tk-kw">requires</span> <span class="tk-er">off + 4</span> &lt;= pkt.len', "hl-err"],
          [5, "{"],
          [6, '    <span class="tk-ty">u32</span> b0 = <span class="tk-ty">u32</span>(pkt[off]);'],
          [7, '    <span class="tk-ty">u32</span> b1 = <span class="tk-ty">u32</span>(pkt[off + <span class="tk-nm">1</span>]);'],
          [8, '    <span class="tk-ty">u32</span> b2 = <span class="tk-ty">u32</span>(pkt[off + <span class="tk-nm">2</span>]);'],
          [9, '    <span class="tk-ty">u32</span> b3 = <span class="tk-ty">u32</span>(pkt[off + <span class="tk-nm">3</span>]);'],
          [10, '    <span class="tk-kw">return</span> (b0 &lt;&lt; <span class="tk-nm">24</span>) | (b1 &lt;&lt; <span class="tk-nm">16</span>) | (b2 &lt;&lt; <span class="tk-nm">8</span>) | b3;'],
          [11, "}"],
        ],
        out: `<div class="diag-box">
            <div class="diag-err">frame.rhn:4:10: error[proof]: cannot establish that \`+\` does not overflow</div>
            <div class="diag-sub">inferred operand ranges are 0..18446744073709551615 and 4</div>
          </div>
          <div class="ce-box">
            <div class="ce-lbl">SMT Counterexample (Guard Wraparound)</div>
            <div class="ce-val">off = 18446744073709551612</div>
            <div class="ce-sub"><code>off + 4</code> wraps around to 0 (mod 2<sup>64</sup>), so <code>off + 4 &lt;= pkt.len</code> passes in unchecked C.</div>
          </div>`,
      },
      {
        pill: ["REJECTED · exit 1", "err"],
        valText: "Step 2 of 3: Off-by-one read, rejected",
        cmd: "rheniumc --check net/frame.rhn",
        raw: `module net.frame;\n\npub u32 read_be32(const u8[] pkt, usize off)\nrequires pkt.len >= 4\nrequires off <= pkt.len - 4\n{\n    u32 b0 = u32(pkt[off]);\n    u32 b1 = u32(pkt[off + 1]);\n    u32 b2 = u32(pkt[off + 2]);\n    u32 b3 = u32(pkt[off + 4]); // off-by-one\n    return (b0 << 24) | (b1 << 16) | (b2 << 8) | b3;\n}`,
        lines: [
          [1, '<span class="tk-kw">module</span> net.frame;'],
          [2, ""],
          [3, '<span class="tk-kw">pub</span> <span class="tk-ty">u32</span> <span class="tk-fn">read_be32</span>(<span class="tk-kw">const</span> <span class="tk-ty">u8</span>[] pkt, <span class="tk-ty">usize</span> off)'],
          [4, '<span class="tk-kw">requires</span> pkt.len &gt;= <span class="tk-nm">4</span>', "hl-ok"],
          [5, '<span class="tk-kw">requires</span> off &lt;= pkt.len - <span class="tk-nm">4</span>', "hl-ok"],
          [6, "{"],
          [7, '    <span class="tk-ty">u32</span> b0 = <span class="tk-ty">u32</span>(pkt[off]);'],
          [8, '    <span class="tk-ty">u32</span> b1 = <span class="tk-ty">u32</span>(pkt[off + <span class="tk-nm">1</span>]);'],
          [9, '    <span class="tk-ty">u32</span> b2 = <span class="tk-ty">u32</span>(pkt[off + <span class="tk-nm">2</span>]);'],
          [10, '    <span class="tk-ty">u32</span> b3 = <span class="tk-ty">u32</span>(<span class="tk-er">pkt[off + 4]</span>); <span class="tk-cm">// off-by-one</span>', "hl-err"],
          [11, '    <span class="tk-kw">return</span> (b0 &lt;&lt; <span class="tk-nm">24</span>) | (b1 &lt;&lt; <span class="tk-nm">16</span>) | (b2 &lt;&lt; <span class="tk-nm">8</span>) | b3;'],
          [12, "}"],
        ],
        out: `<div class="diag-box">
            <div class="diag-err">frame.rhn:10:18: error[proof]: cannot establish that index is in bounds</div>
            <div class="diag-sub">slice length is 4..usize.max, index is off + 4</div>
          </div>
          <div class="ce-box">
            <div class="ce-lbl">SMT Counterexample (Off-by-One)</div>
            <div class="ce-val">off = 0, pkt.len = 4</div>
            <div class="ce-sub">A 4-byte slice ends at index 3; <code>pkt[4]</code> reads past the buffer.</div>
          </div>
          <div class="byte-strip">
            <span>pkt[0..4]:</span>
            <span class="bcell ok">0</span><span class="bcell ok">1</span><span class="bcell ok">2</span><span class="bcell ok">3</span><span class="bcell oob">× 4</span>
          </div>`,
      },
      {
        pill: ["PROVED · exit 0", "ok"],
        valText: "Step 3 of 3: Proved, 6 bytes",
        cmd: "rheniumc --check --minimal-tcb net/frame.rhn &&\nrheniumc -O2 --emit-obj=frame.o net/frame.rhn",
        raw: `module net.frame;\n\npub u32 read_be32(const u8[] pkt, usize off)\nrequires pkt.len >= 4\nrequires off <= pkt.len - 4\n{\n    u32 b0 = u32(pkt[off]);\n    u32 b1 = u32(pkt[off + 1]);\n    u32 b2 = u32(pkt[off + 2]);\n    u32 b3 = u32(pkt[off + 3]);\n    return (b0 << 24) | (b1 << 16) | (b2 << 8) | b3;\n}`,
        lines: [
          [1, '<span class="tk-kw">module</span> net.frame;'],
          [2, ""],
          [3, '<span class="tk-kw">pub</span> <span class="tk-ty">u32</span> <span class="tk-fn">read_be32</span>(<span class="tk-kw">const</span> <span class="tk-ty">u8</span>[] pkt, <span class="tk-ty">usize</span> off)'],
          [4, '<span class="tk-kw">requires</span> pkt.len &gt;= <span class="tk-nm">4</span>', "hl-ok"],
          [5, '<span class="tk-kw">requires</span> off &lt;= pkt.len - <span class="tk-nm">4</span>', "hl-ok"],
          [6, "{"],
          [7, '    <span class="tk-ty">u32</span> b0 = <span class="tk-ty">u32</span>(pkt[off]);'],
          [8, '    <span class="tk-ty">u32</span> b1 = <span class="tk-ty">u32</span>(pkt[off + <span class="tk-nm">1</span>]);'],
          [9, '    <span class="tk-ty">u32</span> b2 = <span class="tk-ty">u32</span>(pkt[off + <span class="tk-nm">2</span>]);'],
          [10, '    <span class="tk-ty">u32</span> b3 = <span class="tk-ty">u32</span>(pkt[off + <span class="tk-nm">3</span>]);', "hl-ok"],
          [11, '    <span class="tk-kw">return</span> (b0 &lt;&lt; <span class="tk-nm">24</span>) | (b1 &lt;&lt; <span class="tk-nm">16</span>) | (b2 &lt;&lt; <span class="tk-nm">8</span>) | b3;'],
          [12, "}"],
        ],
        out: `<div class="byte-strip">
            <span>Proved in bounds:</span>
            <span class="bcell ok">+0</span><span class="bcell ok">+1</span><span class="bcell ok">+2</span><span class="bcell ok">+3</span>
          </div>
          <div class="asm-box">
            <div class="asm-hdr"><span>read_be32 · x86-64 -O2</span><span class="proved-txt">3 insns · 6 bytes</span></div>
            <div class="asm-ln"><span class="asm-off">0:</span><span class="asm-op">mov</span><span class="asm-args"><span class="asm-rg">eax</span>, DWORD PTR [<span class="asm-rg">rdi</span>+<span class="asm-rg">rdx</span>*1]</span><span class="asm-cm">; 8b 04 17</span></div>
            <div class="asm-ln"><span class="asm-off">3:</span><span class="asm-op">bswap</span><span class="asm-args"><span class="asm-rg">eax</span></span><span class="asm-cm">; 0f c8</span></div>
            <div class="asm-ln"><span class="asm-off">5:</span><span class="asm-op">ret</span><span class="asm-args"></span><span class="asm-cm">; c3</span></div>
          </div>
          <div class="reg-row" aria-label="System V ABI register usage">
            <span class="reg-chip">rdi · pkt.ptr</span>
            <span class="reg-chip">rdx · off</span>
            <span class="reg-chip unused">rsi<span> · pkt.len · never read</span></span>
          </div>`,
      },
    ];

    const tabs = Array.from(root.querySelectorAll("[data-m1-stop]"));
    const range = root.querySelector("#m1-range");
    const codeEl = root.querySelector("[data-m1-code]");
    const outEl = root.querySelector("[data-m1-out]");
    const pillEl = root.querySelector("[data-m1-pill]");
    const cmdEl = root.querySelector("[data-m1-cmd]");
    const copyBtn = root.querySelector("[data-m1-copy]");
    let idx = 2;

    function render(nextIdx, doAnnounce) {
      idx = Math.max(0, Math.min(2, Number(nextIdx)));
      const st = STATES[idx];
      tabs.forEach(t => t.setAttribute("aria-pressed", String(Number(t.dataset.m1Stop) === idx)));
      if (range) {
        range.value = String(idx);
        range.setAttribute("aria-valuetext", st.valText);
      }
      pillEl.textContent = st.pill[0];
      pillEl.className = "status-pill " + st.pill[1];
      cmdEl.textContent = st.cmd;
      codeEl.innerHTML = st.lines.map(([n, h, c]) =>
        `<div class="cl ${c || ""}"><span class="ln">${n}</span><span class="ct">${h}</span></div>`
      ).join("");
      outEl.innerHTML = st.out;
      if (doAnnounce) announce(st.valText);
    }

    tabs.forEach(t => t.addEventListener("click", () => render(t.dataset.m1Stop, true)));
    if (range) range.addEventListener("input", () => render(range.value, true));
    if (copyBtn) copyBtn.addEventListener("click", () => copyText(STATES[idx].raw, copyBtn, "Copy .rhn"));
  }

  /* 4. Module 02 — Interactive Benchmark Explorer (Exact rhenium-lang/benchmarks numbers) */
  function initModule02() {
    const root = document.querySelector("[data-m2]");
    if (!root) return;

    const PARITY_6 = [
      { name: "base64_decode",        r: 0.892, lo: 0.887, hi: 0.894, fast: true },
      { name: "crc32_scalar",         r: 1.000, lo: 0.980, hi: 1.011 },
      { name: "adler32_scalar",       r: 1.000, lo: 0.993, hi: 1.014 },
      { name: "utf8_validate (ASCII)",r: 1.002, lo: 0.998, hi: 1.005 },
      { name: "binary_search (2K)",   r: 1.003, lo: 0.992, hi: 1.014 },
      { name: "png_paeth (grad)",     r: 1.003, lo: 0.996, hi: 1.010 },
    ];
    const PARITY_EXTRA = [
      { name: "utf8_validate (mixed)",r: 0.986, lo: 0.984, hi: 0.999, fast: true },
      { name: "binary_search (50K)",  r: 0.998, lo: 0.991, hi: 1.005 },
      { name: "binary_search (8M)",   r: 1.000, lo: 0.994, hi: 1.005 },
      { name: "png_paeth (rand)",     r: 1.001, lo: 0.996, hi: 1.008 },
    ];

    const BEYOND = [
      {
        id: "weekly_hist",
        label: "weekly_hist (a / 7)",
        sse2: 0.536, avx2: 0.519, skx: 0.554,
        refLbl: "tuned C",
        tunedC: { sse2: 0.535, avx2: 0.518, skx: 0.553, note: "UB-free multiply-shift ((uint64_t)a * 74899u) >> 19 or C++20 -fstrict-enums matches on all three targets." },
        typeFact: "u16 where 0..=4095",
        llvmFact: "!range !{i16 0, i16 4096}",
        asmFact: "/7 lowered 8 → 2 insns",
        valNote: "Raw-input scan costs 0.70–0.74 ns/row (~1.0–1.3 passes to break even). __builtin_assume did not recover this in Clang (0.988–1.012×).",
      },
      {
        id: "x8_block_tu",
        label: "x8_block_tu (vs. def. C)",
        sse2: 0.753, avx2: 0.762, skx: 0.711,
        refLbl: "unchecked C",
        tunedC: { sse2: 0.606, avx2: 0.617, skx: 0.641, note: "1.00× baseline is defensive separate-TU C (-fno-lto). Unchecked separate-TU C (0.606–0.641×) and LTO/static-inline C (0.479–0.632×) are faster." },
        typeFact: "Cross-module .rhi requires",
        llvmFact: "Omitted callee checks",
        asmFact: "Zero per-call guards",
        valNote: "Rhenium's callee passes 9 machine arguments vs. 6 for unchecked C; advantage is checked separate-TU safety vs. defensive C.",
      },
      {
        id: "hdr10_gain",
        label: "hdr10_gain (10×5-bit)",
        sse2: 0.737, avx2: 0.775, skx: 0.759,
        refLbl: "tuned C",
        tunedC: { sse2: 0.735, avx2: 0.769, skx: 0.758, note: "UB-free 16-bit truncating multiply matches on all three targets (0.735–0.769×); explicit & masks match on AVX2/SKX (0.774/0.761×) and trail on SSE2 (0.788×)." },
        typeFact: "u16 where 0..=1023 × 0..=31",
        llvmFact: "Known-bits narrow range",
        asmFact: "16-bit pmullw vs. 32-bit",
        valNote: "Separate raw-input scan costs 0.84–0.87 ns/px (~9–11 passes to amortize).",
      },
      {
        id: "vertex_div12",
        label: "vertex_div12 (off / 12)",
        sse2: 0.998, avx2: 0.880, skx: 0.903,
        refLbl: "unchecked C",
        tunedC: { sse2: 0.999, avx2: 0.881, skx: 0.901, note: "Unchecked hand-written exact inverse matches on AVX2/SKX; SSE2 is at parity (0.998×)." },
        typeFact: "u32 where self % 12 == 0",
        llvmFact: "udiv exact i32 %off, 12",
        asmFact: "Exact mul inverse (AVX2/SKX)",
        valNote: "__builtin_assume(off % 12 == 0) did not help Clang (0.995–1.002×). Validation scan costs 1.25–1.32 ns/vert (~39–54 passes on AVX2/SKX; never amortizes on SSE2).",
      },
      {
        id: "avg12_u16",
        label: "avg12_u16",
        sse2: 1.056, avx2: 0.996, skx: 0.990,
        refLbl: "tuned C",
        sse2Slowdown: true,
        tunedC: { sse2: 1.000, avx2: 1.000, skx: 1.000, note: "Observed SSE2 slowdown (1.016–1.056× across runs) from LLVM pavgw pattern-matching sensitivity; parity on AVX2/SKX." },
        typeFact: "u16 where 0..=4095",
        llvmFact: "nuw/nsw inhibits pavgw on SSE2",
        asmFact: "SSE2: 1.056×; AVX2/SKX: parity",
        valNote: "Included openly as an observed codegen regression on baseline SSE2 (within ~3% noise on AVX2/SKX).",
      },
    ];

    const ZLIB = [
      { name: "Inflate (12 streams)", lo: 0.74, hi: 0.96, fast: true, note: "Algorithmic: 11-bit vs. 9-bit primary Huffman table (not a proof win)." },
      { name: "Adler-32 (16-byte loop)", lo: 0.99, hi: 0.99, note: "Parity (2.23 vs. 2.26 ms) on identical Clang 21 -O2 -march=x86-64." },
      { name: "Deflate L1 (4 corpora)", lo: 0.93, hi: 1.02, note: "SHA-256 byte-exact streams; parity to slight edge on fast match-finding." },
      { name: "Deflate L6 (4 corpora)", lo: 1.03, hi: 1.11, slow: true, note: "SHA-256 byte-exact streams; 3–11% slower on deeper hash chains." },
      { name: "Deflate L9 (4 corpora)", lo: 1.03, hi: 1.15, slow: true, note: "SHA-256 byte-exact streams; 3–15% slower on longest-match loops." },
      { name: "CRC-32 (4 MiB)",       lo: 2.14, hi: 2.14, slow: true, note: "2.14× elapsed time (2.91 vs. 1.36 ms): zlib 1.3.1.2-audit uses 5-way braided CRC-32 vs. Rhenium's slice-by-8." },
    ];

    const tabs = Array.from(root.querySelectorAll("[data-m2-tab]"));
    const controlsEl = root.querySelector("[data-m2-controls]");
    const bodyEl = root.querySelector("[data-m2-body]");

    let activeTab = "parity";
    let showAll10 = false;
    let beyondTarget = "avx2";
    let selectedBeyond = "weekly_hist";

    function xScale(v, minV, maxV, x0, x1) {
      return x0 + ((v - minV) / (maxV - minV)) * (x1 - x0);
    }

    function pct(v, minV, maxV) {
      return Math.max(0, Math.min(100, ((v - minV) / (maxV - minV)) * 100)).toFixed(2);
    }

    function renderParity(restoreSel) {
      controlsEl.innerHTML = `<button class="pill-btn" type="button" aria-pressed="${showAll10}" data-m2-all10>${showAll10 ? "Showing all 10 datasets" : "All 10 datasets"}</button>`;
      controlsEl.querySelector("[data-m2-all10]").addEventListener("click", () => {
        showAll10 = !showAll10;
        render("[data-m2-all10]");
        announce(showAll10 ? "Showing all 10 matched datasets" : "Showing 6 headline kernels");
      });

      const rows = showAll10 ? [...PARITY_6, ...PARITY_EXTRA] : PARITY_6;
      const x0 = 200, x1 = 636, minV = 0.85, maxV = 1.05;
      const rowH = 28, topY = 28;
      const svgH = topY + rows.length * rowH + 34;
      const xRef = xScale(1.0, minV, maxV, x0, x1);
      const xNoise0 = xScale(0.989, minV, maxV, x0, x1);
      const xNoise1 = xScale(1.006, minV, maxV, x0, x1);

      const svgRows = rows.map((d, i) => {
        const y = topY + i * rowH + 14;
        const cx = xScale(d.r, minV, maxV, x0, x1);
        const lx = xScale(d.lo, minV, maxV, x0, x1);
        const hx = xScale(d.hi, minV, maxV, x0, x1);
        const col = d.fast ? "#68b5ff" : "#8fa3b8";
        return `<text x="8" y="${y + 4}" fill="${d.fast ? "#f3f5f7" : "#e7ebf0"}">${d.name}</text>
          <line x1="${lx.toFixed(1)}" y1="${y}" x2="${hx.toFixed(1)}" y2="${y}" stroke="${col}" stroke-width="2.4"/>
          <circle cx="${cx.toFixed(1)}" cy="${y}" r="${d.fast ? 5 : 4.2}" fill="${col}"/>
          <text x="792" y="${y + 4}" fill="${d.fast ? "#68b5ff" : "#adb9c7"}" text-anchor="end">${d.r.toFixed(3)}× [${d.lo.toFixed(3)}, ${d.hi.toFixed(3)}]</text>`;
      }).join("");

      const mobRows = rows.map(d => {
        const left = pct(d.lo, minV, maxV);
        const width = Math.max(2, Number(pct(d.hi, minV, maxV)) - Number(left)).toFixed(2);
        const refP = pct(1.0, minV, maxV);
        const col = d.fast ? "#68b5ff" : "#8fa3b8";
        return `<div class="bm-row">
          <div class="bm-top"><code>${d.name}</code><strong class="${d.fast ? "bm-fast" : ""}">${d.r.toFixed(3)}×</strong></div>
          <div class="bm-track"><span class="bm-ref" style="left:${refP}%"></span><span class="bm-bar" style="left:${left}%;width:${width}%;background:${col}"></span></div>
          <div class="bm-ci">95% CI [${d.lo.toFixed(3)}, ${d.hi.toFixed(3)}] · dashed = 1.00× Clang</div>
        </div>`;
      }).join("");

      bodyEl.innerHTML = `<div class="bench-lead">
          <p class="bench-headline"><code>base64_decode</code> takes 10.8% less time (0.892×, via verified <code>add nuw</code> induction). ${showAll10 ? "8 of 10 full-suite 95% CIs include 1.000×; mixed UTF-8 is 0.986×." : "The other five point estimates shown here are within 0.3% of Clang -O2."}</p>
          <span class="bench-axis-note">← faster · 1.000× Clang 21.1.3 -O2</span>
        </div>
        <div class="bench-svg-wrap">
          <svg class="bench-svg" viewBox="0 0 800 ${svgH}" role="img" aria-label="Matched kernels elapsed time dot-and-whisker chart">
            <rect x="${xNoise0.toFixed(1)}" y="${topY - 6}" width="${(xNoise1 - xNoise0).toFixed(1)}" height="${rows.length * rowH + 8}" fill="#232a35"/>
            <line x1="${xRef.toFixed(1)}" y1="${topY - 10}" x2="${xRef.toFixed(1)}" y2="${topY + rows.length * rowH + 4}" stroke="#7f8d9e" stroke-dasharray="4 3"/>
            <text x="${x0}" y="14" fill="#adb9c7" font-family="IBM Plex Mono, monospace" font-size="11">0.85×</text>
            <text x="${xScale(0.925, minV, maxV, x0, x1).toFixed(1)}" y="14" fill="#adb9c7" font-family="IBM Plex Mono, monospace" font-size="11" text-anchor="middle">0.925×</text>
            <text x="${xRef.toFixed(1)}" y="14" fill="#f3f5f7" font-family="IBM Plex Mono, monospace" font-size="11" text-anchor="middle">1.000× Clang</text>
            <text x="${x1}" y="14" fill="#adb9c7" font-family="IBM Plex Mono, monospace" font-size="11" text-anchor="end">1.05×</text>
            <g font-family="IBM Plex Mono, monospace" font-size="12">${svgRows}</g>
            <text x="400" y="${svgH - 6}" fill="#adb9c7" font-family="IBM Plex Mono, monospace" font-size="11" text-anchor="middle">Shaded band: measurement noise — identical Clang code timed against itself gave 0.989×–1.006×</text>
          </svg>
        </div>
        <div class="bench-mobile-list" aria-label="Matched kernels results">${mobRows}</div>
        <p class="bench-caveat"><strong>Skylake-AVX512:</strong> Tuned for Skylake-AVX512, all six kernels stay faster than Clang or within 0.8% of it (<code>0.897×–1.008×</code>). All verified under <code>--minimal-tcb</code> with zero compiler-inserted bounds checks.</p>`;

      if (restoreSel) root.querySelector(restoreSel)?.focus();
    }

    function renderBeyond(restoreSel) {
      const targetLabels = { sse2: "x86-64 (SSE2)", avx2: "x86-64-v3 (AVX2)", skx: "skylake-avx512" };
      controlsEl.innerHTML = Object.entries(targetLabels).map(([k, lbl]) =>
        `<button class="pill-btn" type="button" aria-pressed="${beyondTarget === k}" data-m2-tgt="${k}">${lbl}</button>`
      ).join("");
      controlsEl.querySelectorAll("[data-m2-tgt]").forEach(btn => {
        btn.addEventListener("click", () => {
          beyondTarget = btn.dataset.m2Tgt;
          render(`[data-m2-tgt="${beyondTarget}"]`);
          announce(`Target switched to ${targetLabels[beyondTarget]}`);
        });
      });

      const x0 = 216, x1 = 616, minV = 0.0, maxV = 1.12;
      const xRef = xScale(1.0, minV, maxV, x0, x1);
      const rowH = 34, topY = 28;
      const svgH = topY + BEYOND.length * rowH + 30;

      const svgRows = BEYOND.map((d, i) => {
        const y = topY + i * rowH;
        const val = d[beyondTarget];
        const tc = d.tunedC[beyondTarget];
        const bw = Math.max(4, xScale(val, minV, maxV, x0, x1) - x0);
        const tx = xScale(tc, minV, maxV, x0, x1);
        const isSel = d.id === selectedBeyond;
        const isSlow = Boolean(d.sse2Slowdown && beyondTarget === "sse2");
        const isFast = val < 0.95;
        const barCol = isSlow ? "#f0b857" : (isFast ? "#68b5ff" : "#8fa3b8");
        const txtCol = isSlow ? "#f0b857" : (isFast ? "#68b5ff" : "#adb9c7");
        const lbl = isSlow ? `${d.label} (SSE2 slowdown)` : d.label;
        return `<g class="bench-row-btn" data-m2-pick="${d.id}" tabindex="0" role="button" aria-pressed="${isSel}" aria-label="Inspect ${lbl}: ${val.toFixed(3)}x">
          <rect class="row-bg" x="2" y="${y}" width="796" height="${rowH - 4}" rx="3" fill="${isSel ? "#222b35" : "transparent"}"/>
          <text x="10" y="${y + 20}" fill="${isSel ? "#f3f5f7" : "#e7ebf0"}">${lbl}</text>
          <rect x="${x0}" y="${y + 7}" width="${bw.toFixed(1)}" height="16" rx="2" fill="${barCol}" opacity="0.9"/>
          <line x1="${tx.toFixed(1)}" y1="${y + 4}" x2="${tx.toFixed(1)}" y2="${y + 26}" stroke="#f3f5f7" stroke-width="2.2"/>
          <text x="790" y="${y + 20}" fill="${txtCol}" text-anchor="end">${val.toFixed(3)}× (${d.refLbl}: ${tc.toFixed(3)}×)</text>
        </g>`;
      }).join("");

      const mobRows = BEYOND.map(d => {
        const val = d[beyondTarget];
        const tc = d.tunedC[beyondTarget];
        const isSel = d.id === selectedBeyond;
        const isSlow = Boolean(d.sse2Slowdown && beyondTarget === "sse2");
        const isFast = val < 0.95;
        const barCol = isSlow ? "#f0b857" : (isFast ? "#68b5ff" : "#8fa3b8");
        const lbl = isSlow ? `${d.label} (SSE2 slowdown)` : d.label;
        return `<button class="bm-row" type="button" data-m2-pick-mob="${d.id}" aria-pressed="${isSel}">
          <div class="bm-top"><code>${lbl}</code><strong class="${isSlow ? "bm-warn" : (isFast ? "bm-fast" : "")}">${val.toFixed(3)}×</strong></div>
          <div class="bm-track"><span class="bm-ref" style="left:${pct(1.0, minV, maxV)}%"></span><span class="bm-bar" style="left:0;width:${pct(val, minV, maxV)}%;background:${barCol}"></span><span class="bm-tick" style="left:${pct(tc, minV, maxV)}%"></span></div>
          <div class="bm-ci">Solid tick = ${d.refLbl} (${tc.toFixed(3)}×) · dashed = 1.00× baseline</div>
        </button>`;
      }).join("");

      const sel = BEYOND.find(x => x.id === selectedBeyond) || BEYOND[0];
      bodyEl.innerHTML = `<div class="bench-lead">
          <p class="bench-headline">Refinement types &amp; cross-module contracts on <strong>${targetLabels[beyondTarget]}</strong> (click a row to inspect).</p>
          <span class="bench-axis-note">Solid white tick = tuned/unchecked C · dashed = 1.00× C baseline</span>
        </div>
        <div class="bench-svg-wrap">
          <svg class="bench-svg" viewBox="0 0 800 ${svgH}" role="group" aria-label="Where proofs help benchmark rows">
            <line x1="${xRef.toFixed(1)}" y1="${topY - 8}" x2="${xRef.toFixed(1)}" y2="${topY + BEYOND.length * rowH}" stroke="#7f8d9e" stroke-dasharray="4 3"/>
            <text x="${x0}" y="14" fill="#adb9c7" font-family="IBM Plex Mono, monospace" font-size="11">0.00×</text>
            <text x="${xScale(0.5, minV, maxV, x0, x1).toFixed(1)}" y="14" fill="#adb9c7" font-family="IBM Plex Mono, monospace" font-size="11" text-anchor="middle">0.50×</text>
            <text x="${xRef.toFixed(1)}" y="14" fill="#f3f5f7" font-family="IBM Plex Mono, monospace" font-size="11" text-anchor="middle">1.00× C</text>
            <g font-family="IBM Plex Mono, monospace" font-size="11.5">${svgRows}</g>
            <text x="${x0}" y="${svgH - 6}" fill="#adb9c7" font-family="IBM Plex Mono, monospace" font-size="11">Solid white tick = tuned or unchecked C reference · A/A measurement noise ~3%</text>
          </svg>
        </div>
        <div class="bench-mobile-list" role="group" aria-label="Where proofs help rows">${mobRows}</div>
        <div class="bench-detail">
          <div class="bench-detail-title">${sel.label} — Checked Type → Optimizer Fact → Machine Code</div>
          <div class="pipe-3">
            <div class="pipe-step"><div class="pipe-step-k">1. Checked Type</div><div class="pipe-step-v">${sel.typeFact}</div></div>
            <div class="pipe-step"><div class="pipe-step-k">2. Optimizer Fact</div><div class="pipe-step-v">${sel.llvmFact}</div></div>
            <div class="pipe-step"><div class="pipe-step-k">3. Machine Code</div><div class="pipe-step-v">${sel.asmFact}</div></div>
          </div>
          <p class="bench-caveat"><strong>C comparison:</strong> ${sel.tunedC.note} <strong>Validation cost:</strong> ${sel.valNote}</p>
        </div>`;

      bodyEl.querySelectorAll("[data-m2-pick]").forEach(el => {
        const pick = () => {
          selectedBeyond = el.dataset.m2Pick;
          render(`[data-m2-pick="${selectedBeyond}"]`);
        };
        el.addEventListener("click", pick);
        el.addEventListener("keydown", ev => {
          if (ev.key === "Enter" || ev.key === " ") { ev.preventDefault(); pick(); }
        });
      });
      bodyEl.querySelectorAll("[data-m2-pick-mob]").forEach(el => {
        el.addEventListener("click", () => {
          selectedBeyond = el.dataset.m2PickMob;
          render(`[data-m2-pick-mob="${selectedBeyond}"]`);
        });
      });

      if (restoreSel) root.querySelector(restoreSel)?.focus();
    }

    function renderZlib(restoreSel) {
      controlsEl.innerHTML = `<span class="bench-axis-note">Matched Clang 21.1.3 -O2 · zlib 1.3.1.2-audit</span>`;
      const x0 = 216, x1 = 636, minV = 0.50, maxV = 2.25;
      const xRef = xScale(1.0, minV, maxV, x0, x1);
      const rowH = 34, topY = 28;
      const svgH = topY + ZLIB.length * rowH + 26;

      const svgRows = ZLIB.map((d, i) => {
        const y = topY + i * rowH;
        const xLo = xScale(d.lo, minV, maxV, x0, x1);
        const xHi = xScale(d.hi, minV, maxV, x0, x1);
        const col = d.slow ? "#f0b857" : (d.fast ? "#68b5ff" : "#8fa3b8");
        const rngTxt = d.lo === d.hi ? `${d.lo.toFixed(2)}×` : `${d.lo.toFixed(2)}–${d.hi.toFixed(2)}×`;
        const shape = d.lo === d.hi
          ? `<line x1="${xRef.toFixed(1)}" y1="${y + 15}" x2="${xLo.toFixed(1)}" y2="${y + 15}" stroke="${col}" stroke-width="2" opacity="0.65"/><circle cx="${xLo.toFixed(1)}" cy="${y + 15}" r="5.5" fill="${col}"/>`
          : `<rect x="${xLo.toFixed(1)}" y="${y + 8}" width="${Math.max(5, xHi - xLo).toFixed(1)}" height="14" rx="2" fill="${col}" opacity="0.92"/>`;
        return `<text x="8" y="${y + 20}" fill="${d.slow ? "#f0b857" : "#e7ebf0"}">${d.name}</text>
          ${shape}
          <text x="792" y="${y + 20}" fill="${col}" text-anchor="end">${rngTxt}${d.lo >= 2.0 ? " (slower)" : ""}</text>`;
      }).join("");

      const mobRows = ZLIB.map(d => {
        const col = d.slow ? "#f0b857" : (d.fast ? "#68b5ff" : "#8fa3b8");
        const rngTxt = d.lo === d.hi ? `${d.lo.toFixed(2)}×` : `${d.lo.toFixed(2)}–${d.hi.toFixed(2)}×`;
        const left = pct(d.lo, minV, maxV);
        const marker = d.lo === d.hi
          ? `<span class="bm-dot" style="left:${left}%;background:${col}"></span>`
          : `<span class="bm-bar" style="left:${left}%;width:${Math.max(3, Number(pct(d.hi, minV, maxV)) - Number(left)).toFixed(2)}%;background:${col}"></span>`;
        return `<div class="bm-row">
          <div class="bm-top"><code>${d.name}</code><strong class="${d.slow ? "bm-warn" : (d.fast ? "bm-fast" : "")}">${rngTxt}</strong></div>
          <div class="bm-track"><span class="bm-ref" style="left:${pct(1.0, minV, maxV)}%"></span>${marker}</div>
          <div class="bm-ci">${d.note}</div>
        </div>`;
      }).join("");

      bodyEl.innerHTML = `<div class="bench-lead">
          <p class="bench-headline">Every scalar proof re-checked offline, 12/12 SHA-256 byte-exact deflate streams — wins and losses side by side.</p>
          <span class="bench-axis-note">← less time (faster) · more time (slower) →</span>
        </div>
        <div class="bench-svg-wrap">
          <svg class="bench-svg" viewBox="0 0 800 ${svgH}" role="img" aria-label="Scalar Zlib elapsed time range chart">
            <line x1="${xRef.toFixed(1)}" y1="${topY - 8}" x2="${xRef.toFixed(1)}" y2="${topY + ZLIB.length * rowH}" stroke="#e7ebf0" stroke-dasharray="4 3"/>
            <text x="${xScale(0.75, minV, maxV, x0, x1).toFixed(1)}" y="14" fill="#adb9c7" font-family="IBM Plex Mono, monospace" font-size="11" text-anchor="middle">0.75×</text>
            <text x="${xRef.toFixed(1)}" y="14" fill="#f3f5f7" font-family="IBM Plex Mono, monospace" font-size="11" text-anchor="middle">1.00× zlib</text>
            <text x="${xScale(1.5, minV, maxV, x0, x1).toFixed(1)}" y="14" fill="#adb9c7" font-family="IBM Plex Mono, monospace" font-size="11" text-anchor="middle">1.50×</text>
            <text x="${xScale(2.14, minV, maxV, x0, x1).toFixed(1)}" y="14" fill="#f0b857" font-family="IBM Plex Mono, monospace" font-size="11" text-anchor="middle">2.14×</text>
            <g font-family="IBM Plex Mono, monospace" font-size="11.5">${svgRows}</g>
          </svg>
        </div>
        <div class="bench-mobile-list" aria-label="Scalar Zlib results">${mobRows}</div>
        <p class="bench-caveat"><strong>Why CRC-32 takes 2.14× as long and Inflate takes 4–26% less time:</strong> Both are algorithmic, not compiler proofs—<code>zlib 1.3.1.2-audit</code> uses 5-way braided CRC-32 vs. Rhenium's slice-by-8, while Rhenium's Inflate uses an 11-bit primary Huffman table vs. zlib's 9-bit table. Matched 16-byte-loop Adler-32 sits at parity (<code>0.99×</code>).</p>`;

      if (restoreSel) root.querySelector(restoreSel)?.focus();
    }

    function render(restoreSel) {
      tabs.forEach(t => t.setAttribute("aria-pressed", String(t.dataset.m2Tab === activeTab)));
      if (activeTab === "parity") renderParity(restoreSel);
      else if (activeTab === "beyond") renderBeyond(restoreSel);
      else renderZlib(restoreSel);
    }

    tabs.forEach(t => t.addEventListener("click", () => {
      activeTab = t.dataset.m2Tab;
      render();
      announce(`Showing ${t.textContent} benchmarks`);
    }));
    render();
  }

  /* 5. Module 03 — Compile-Time secret Constant-Time Lab (Complete 10-insn Disassembly) */
  function initModule03() {
    const root = document.querySelector("[data-m3]");
    if (!root) return;

    const tabs = Array.from(root.querySelectorAll("[data-m3-mode]"));
    const slider = root.querySelector("#m3-byte");
    const idxLbl = root.querySelector("[data-m3-idx]");
    const codeEl = root.querySelector("[data-m3-code]");
    const outEl = root.querySelector("[data-m3-out]");
    const pillEl = root.querySelector("[data-m3-pill]");
    const cmdEl = root.querySelector("[data-m3-cmd]");

    let mode = "bug";
    let diffPos = 3;

    function buildCells(len, kind, hitAt) {
      let s = "";
      for (let i = 0; i < 16; i++) {
        let cls = "tcell";
        if (i < len) cls += i === hitAt ? " hit" : (" " + kind);
        s += `<span class="${cls}"></span>`;
      }
      return s;
    }

    function render(doAnnounce) {
      tabs.forEach(t => t.setAttribute("aria-pressed", String(t.dataset.m3Mode === mode)));
      idxLbl.textContent = String(diffPos);

      if (mode === "bug") {
        pillEl.textContent = "REJECTED · exit 1";
        pillEl.className = "status-pill err";
        cmdEl.textContent = "rheniumc --check crypto/mac.rhn";
        codeEl.innerHTML = [
          [1, '<span class="tk-kw">module</span> crypto.mac;'],
          [2, ""],
          [3, '<span class="tk-kw">pub</span> <span class="tk-ty">u8</span> <span class="tk-fn">tag_equal</span>('],
          [4, '    <span class="tk-kw">const secret</span> <span class="tk-ty">u8</span>[] a,'],
          [5, '    <span class="tk-kw">const secret</span> <span class="tk-ty">u8</span>[] b)'],
          [6, '<span class="tk-kw">requires</span> a.len == <span class="tk-nm">16</span> &amp;&amp; b.len == <span class="tk-nm">16</span>'],
          [7, "{"],
          [8, '    <span class="tk-kw">for</span> (<span class="tk-ty">usize</span> i = <span class="tk-nm">0</span>; i &lt; <span class="tk-nm">16</span>; i++)'],
          [9, '    <span class="tk-kw">decreases</span> <span class="tk-nm">16</span> - i {'],
          [10, '        <span class="tk-kw">if</span> (<span class="tk-er">a[i] != b[i]</span>) { <span class="tk-kw">return</span> <span class="tk-nm">0</span>; }', "hl-err"],
          [11, "    }"],
          [12, '    <span class="tk-kw">return</span> <span class="tk-nm">1</span>;'],
          [13, "}"],
        ].map(([n, h, c]) => `<div class="cl ${c || ""}"><span class="ln">${n}</span><span class="ct">${h}</span></div>`).join("");

        const stepsA = diffPos + 1;
        outEl.innerHTML = `<div class="diag-box">
            <div class="diag-err">mac.rhn:10:13: error[type]: cannot branch on \`secret\` condition in \`if\`</div>
            <div class="diag-sub">= note: use constant-time \`ct_select(cond, a, b)\` or \`vselect(mask, a, b)\` instead</div>
          </div>
          <div class="trace-card">
            <div class="trace-hdr"><span>Source operations</span><span class="ember-txt">Early exit leaks index ${diffPos}</span></div>
            <div class="trace-row"><span>Input A</span><div class="trace-cells">${buildCells(stepsA, "run-err", diffPos)}</div><span class="trace-cnt ember-txt">${stepsA} / 16</span></div>
            <div class="trace-row"><span>Input B</span><div class="trace-cells">${buildCells(16, "run-ok", -1)}</div><span class="trace-cnt muted-txt">16 / 16</span></div>
            <div class="trace-foot">Conceptual source iterations (not hardware timing).</div>
          </div>`;
        if (doAnnounce) announce("Rejected: cannot branch on secret condition in if");
      } else {
        pillEl.textContent = "PROVED · exit 0";
        pillEl.className = "status-pill ok";
        cmdEl.textContent = "rheniumc --check --minimal-tcb crypto/mac.rhn &&\nrheniumc -O2 --emit-obj=ct.o crypto/mac.rhn";
        codeEl.innerHTML = [
          [1, '<span class="tk-kw">module</span> crypto.mac;'],
          [2, ""],
          [3, '<span class="tk-kw">pub</span> <span class="tk-ty">u8</span> <span class="tk-fn">tag_equal</span>('],
          [4, '    <span class="tk-kw">const secret</span> <span class="tk-ty">u8</span>[] a,'],
          [5, '    <span class="tk-kw">const secret</span> <span class="tk-ty">u8</span>[] b)'],
          [6, '<span class="tk-kw">requires</span> a.len == <span class="tk-nm">16</span> &amp;&amp; b.len == <span class="tk-nm">16</span>'],
          [7, "{"],
          [8, '    <span class="tk-kw">secret</span> <span class="tk-ty">u8</span> diff = <span class="tk-nm">0</span>;'],
          [9, '    <span class="tk-kw">for</span> (<span class="tk-ty">usize</span> i = <span class="tk-nm">0</span>; i &lt; <span class="tk-nm">16</span>; i++)'],
          [10, '    <span class="tk-kw">decreases</span> <span class="tk-nm">16</span> - i {'],
          [11, '        diff |= a[i] ^ b[i];', "hl-ok"],
          [12, "    }"],
          [13, '    <span class="tk-kw">secret</span> <span class="tk-ty">u8</span> eq = <span class="tk-fn">ct_select</span>(diff == <span class="tk-nm">0</span>, <span class="tk-nm">1</span>, <span class="tk-nm">0</span>);', "hl-ok"],
          [14, '    <span class="tk-kw">return</span> <span class="tk-fn">declassify</span>(eq);'],
          [15, "}"],
        ].map(([n, h, c]) => `<div class="cl ${c || ""}"><span class="ln">${n}</span><span class="ct">${h}</span></div>`).join("");

        outEl.innerHTML = `<div class="trace-card">
            <div class="trace-hdr"><span>Source operations (diff at byte ${diffPos})</span><span class="proved-txt">Fixed 16/16 work</span></div>
            <div class="trace-row"><span>Input A</span><div class="trace-cells">${buildCells(16, "run-ok", -1)}</div><span class="trace-cnt proved-txt">16 / 16</span></div>
            <div class="trace-row"><span>Input B</span><div class="trace-cells">${buildCells(16, "run-ok", -1)}</div><span class="trace-cnt proved-txt">16 / 16</span></div>
            <div class="trace-foot">Conceptual source iterations (not hardware timing).</div>
          </div>
          <div class="asm-box">
            <div class="asm-hdr"><span>tag_equal · x86-64 -O2</span><span class="proved-txt">10 insns · 32 B · 0 branches</span></div>
            <div class="asm-ln asm-ln-m3"><span class="asm-off">0:</span><span class="asm-op">movdqu</span><span class="asm-args"><span class="asm-rg">xmm0</span>, XMMWORD PTR [<span class="asm-rg">rdi</span>]</span><span class="asm-cm"></span></div>
            <div class="asm-ln asm-ln-m3"><span class="asm-off">4:</span><span class="asm-op">movdqu</span><span class="asm-args"><span class="asm-rg">xmm1</span>, XMMWORD PTR [<span class="asm-rg">rdx</span>]</span><span class="asm-cm"></span></div>
            <div class="asm-ln asm-ln-m3"><span class="asm-off">8:</span><span class="asm-op">pcmpeqb</span><span class="asm-args"><span class="asm-rg">xmm1</span>, <span class="asm-rg">xmm0</span></span><span class="asm-cm"></span></div>
            <div class="asm-ln asm-ln-m3"><span class="asm-off">c:</span><span class="asm-op">pmovmskb</span><span class="asm-args"><span class="asm-rg">ecx</span>, <span class="asm-rg">xmm1</span></span><span class="asm-cm"></span></div>
            <div class="asm-ln asm-ln-m3"><span class="asm-off">10:</span><span class="asm-op">xor</span><span class="asm-args"><span class="asm-rg">ecx</span>, 0xffff</span><span class="asm-cm"></span></div>
            <div class="asm-ln asm-ln-m3"><span class="asm-off">16:</span><span class="asm-op">xor</span><span class="asm-args"><span class="asm-rg">eax</span>, <span class="asm-rg">eax</span></span><span class="asm-cm"></span></div>
            <div class="asm-ln asm-ln-m3"><span class="asm-off">18:</span><span class="asm-op">cmp</span><span class="asm-args"><span class="asm-rg">ecx</span>, 0x1</span><span class="asm-cm">; branchless mask</span></div>
            <div class="asm-ln asm-ln-m3"><span class="asm-off">1b:</span><span class="asm-op">sbb</span><span class="asm-args"><span class="asm-rg">eax</span>, <span class="asm-rg">eax</span></span><span class="asm-cm"></span></div>
            <div class="asm-ln asm-ln-m3"><span class="asm-off">1d:</span><span class="asm-op">and</span><span class="asm-args"><span class="asm-rg">al</span>, 0x1</span><span class="asm-cm"></span></div>
            <div class="asm-ln asm-ln-m3"><span class="asm-off">1f:</span><span class="asm-op">ret</span><span class="asm-args"></span><span class="asm-cm"></span></div>
          </div>`;
        if (doAnnounce) announce("Proved: branchless 10-instruction comparison");
      }
    }

    tabs.forEach(t => t.addEventListener("click", () => { mode = t.dataset.m3Mode; render(true); }));
    if (slider) slider.addEventListener("input", () => { diffPos = Number(slider.value); render(false); });
  }

  /* 6. Module 04 — 3-Layer .rhcert v5 Proof-Kernel Tamper Inspector */
  function initModule04() {
    const root = document.querySelector("[data-m4]");
    if (!root) return;

    const CASES = {
      orig: {
        pill: ["VERIFIED · 3.7 ms", "ok"],
        irHex: '<span class="hb-hash">98 bb 0d c9 4e 43 bb c9</span>',
        witHex: "00 00 00 00 00 00 00 ff ff ff ff ff ff ff ff 00",
        shaHex: "eb df 55 b1 30 8f c3 09 …",
        hdrHash: "ir_hash = sha256:98bb0dc9…20d01d69",
        cmd: "rheniumc --check --minimal-tcb --emit-certificate=gcd.rhcert examples/gcd.rhn &&\nrhenium-verify-cert --minimal-tcb gcd.rhcert",
        l1: ["pass", "✓ PASS · intact (ebdf55b1…)"],
        l2: ["pass", "✓ PASS · 1/1 elementary interval witness (3.7 ms)"],
        l3: ["pass", "✓ PASS · 256-bit ir_hash matches module"],
        diag: "",
      },
      checksum: {
        pill: ["REJECTED · Layer 1", "err"],
        irHex: '<span class="hb-hash">98 bb 0d c9 4e 43 bb c9</span>',
        witHex: '00 00 00 00 <span class="hb-mut">01</span> 00 00 ff ff ff ff ff ff ff ff 00',
        shaHex: "eb df 55 b1 30 8f c3 09 … (stale)",
        hdrHash: "1 raw bit flipped without resealing checksum",
        cmd: "printf '\\x01' | dd of=gcd.rhcert bs=1 seek=124 conv=notrunc &&\nrhenium-verify-cert --minimal-tcb gcd.rhcert",
        l1: ["fail", "✕ REJECTED · file checksum mismatch"],
        l2: ["skip", "— not reached (stopped at file layer)"],
        l3: ["skip", "— not reached"],
        diag: `<div class="diag-box"><div class="diag-err">rhenium-verify-cert: proof certificate checksum mismatch (file corrupted or tampered)</div><div class="diag-sub">Raw byte flips are caught by the trailing SHA-256 file checksum before witness decoding runs.</div></div>`,
      },
      witness: {
        pill: ["REJECTED · Layer 2", "err"],
        irHex: '<span class="hb-hash">98 bb 0d c9 4e 43 bb c9</span>',
        witHex: '00 00 00 00 00 00 <span class="hb-mut">01</span> ff ff ff ff ff ff ff ff 00',
        shaHex: '<span class="hb-seal">cc 8a 7b 90 b8 e2 a9 be … (resealed)</span>',
        hdrHash: "witness byte 0x7e flipped 00→01 + SHA-256 resealed",
        cmd: "# flip byte 0x7e (00->01), recompute trailing 32-byte SHA-256, then:\nrhenium-verify-cert --minimal-tcb gcd-tampered.rhcert",
        l1: ["pass", "✓ PASS · attacker resealed file SHA-256"],
        l2: ["fail", "✕ REJECTED · ProofKernel rejected interval witness"],
        l3: ["skip", "— already rejected offline"],
        diag: `<div class="diag-box"><div class="diag-err">error[proof]: proof kernel rejected 'divisor_nonzero' certificate</div><div class="diag-sub">note: interval witness has inverted endpoints (lo &gt; hi) — caught offline by standalone rhenium-verify-cert --minimal-tcb.</div></div>`,
      },
      irhash: {
        pill: ["REJECTED · Layer 3", "err"],
        irHex: '<span class="hb-mut">99</span> <span class="hb-hash">bb 0d c9 4e 43 bb c9</span>',
        witHex: "00 00 00 00 00 00 00 ff ff ff ff ff ff ff ff 00",
        shaHex: '<span class="hb-seal">a8 fa 51 62 0c b6 54 04 … (resealed)</span>',
        hdrHash: "ir_hash[0] flipped 98→99 + SHA-256 resealed",
        cmd: "# flip ir_hash[0] (98->99), reseal SHA-256: standalone passes, module-bound rejects:\nrheniumc --check --minimal-tcb --verify-certificate=gcd-other.rhcert examples/gcd.rhn",
        l1: ["pass", "✓ PASS · attacker resealed file SHA-256"],
        l2: ["pass", "✓ PASS (standalone has no VerificationIR)"],
        l3: ["fail", "✕ REJECTED · module-bound IR hash mismatch"],
        diag: `<div class="diag-box"><div class="diag-err">error[proof]: proof certificate IR hash mismatch</div><div class="diag-sub">note: certificate 256-bit SHA-256 IR hash does not match the VerificationModule being verified. Layers 1–2 replay offline; Layer 3 binds the certificate to your module.</div></div>`,
      },
    };

    const tabs = Array.from(root.querySelectorAll("[data-m4-case]"));
    const bodyEl = root.querySelector("[data-m4-body]");
    const pillEl = root.querySelector("[data-m4-pill]");
    const cmdEl = root.querySelector("[data-m4-cmd]");
    let cur = "orig";

    function render(doAnnounce) {
      tabs.forEach(t => t.setAttribute("aria-pressed", String(t.dataset.m4Case === cur)));
      const c = CASES[cur];
      pillEl.textContent = c.pill[0];
      pillEl.className = "status-pill " + c.pill[1];
      if (cmdEl) cmdEl.textContent = c.cmd;
      bodyEl.innerHTML = `<div class="hex-panel">
          <div class="hex-hdr"><span>examples/gcd.rhcert · 190 B · proves gcd never divides by zero</span><span>${c.hdrHash}</span></div>
          <div class="hex-row"><span class="hex-off">0x00</span><span class="hex-bytes"><span class="hb-magic">52 43 52 54</span> <span class="hb-ver">05 00 00 00</span> ${c.irHex}</span><span class="hex-tag">File magic ("RCRT") · v5 · module hash[0..7]</span></div>
          <div class="hex-row"><span class="hex-off">0x78</span><span class="hex-bytes">${c.witHex}</span><span class="hex-tag">divisor_nonzero interval witness</span></div>
          <div class="hex-row"><span class="hex-off">0x9e</span><span class="hex-bytes">${c.shaHex}</span><span class="hex-tag">trailing SHA-256 file checksum</span></div>
        </div>
        <div class="layers-grid">
          <div class="layer-card ${c.l1[0]}"><div class="layer-num">Layer 1 · Offline File Integrity</div><div class="layer-name">SHA-256 File Checksum</div><div class="layer-status">${c.l1[1]}</div></div>
          <div class="layer-card ${c.l2[0]}"><div class="layer-num">Layer 2 · Offline Kernel</div><div class="layer-name">rhenium-verify-cert --minimal-tcb</div><div class="layer-status">${c.l2[1]}</div></div>
          <div class="layer-card ${c.l3[0]}"><div class="layer-num">Layer 3 · Module-Bound</div><div class="layer-name">rheniumc --verify-certificate</div><div class="layer-status">${c.l3[1]}</div></div>
        </div>
        ${c.diag}`;
      if (doAnnounce) announce(`Certificate check: ${c.pill[0]}`);
    }

    tabs.forEach(t => t.addEventListener("click", () => { cur = t.dataset.m4Case; render(true); }));
  }

  /* 7. Module 05 — Zero-Runtime C/C++ Drop-In Explorer (Real extern "C" Headers & Dynamic Tabs) */
  function initModule05() {
    const root = document.querySelector("[data-m5]");
    if (!root) return;

    const FEATURES = {
      pure: {
        stem: "first",
        cmd: "rheniumc -O2 --emit-header=first.h --emit-obj=first.o first.rhn && nm -u first.o",
        nmTitle: "first.o",
        nmEmpty: true,
        nmSub: "6 bytes .text · no GC · no unwinder · no Rhenium runtime library",
        cap: '<code>noalias</code>: caller promises no other pointer overlaps this buffer (like C <code>restrict</code>).',
        files: {
          rhn: [
            [1, '<span class="tk-kw">module</span> net.frame;'],
            [2, ""],
            [3, '<span class="tk-kw">export c</span> <span class="tk-ty">u32</span> <span class="tk-fn">read_be32_c</span>(<span class="tk-kw">noalias const</span> <span class="tk-ty">u8</span>[] pkt, <span class="tk-ty">usize</span> off)'],
            [4, '<span class="tk-kw">requires</span> pkt.len &gt;= <span class="tk-nm">4</span>'],
            [5, '<span class="tk-kw">requires</span> off &lt;= pkt.len - <span class="tk-nm">4</span>'],
            [6, "{"],
            [7, '    <span class="tk-kw">return</span> <span class="tk-fn">load_be32</span>(pkt, off);'],
            [8, "}"],
          ],
          hdr: [
            [1, '<span class="tk-kw">#pragma</span> once'],
            [2, '<span class="tk-kw">#include</span> <span class="tk-st">&lt;stddef.h&gt;</span>'],
            [3, '<span class="tk-kw">#include</span> <span class="tk-st">&lt;stdint.h&gt;</span>'],
            [4, '<span class="tk-cm">/* Foreign callers must satisfy requires &amp; noalias</span>'],
            [5, '<span class="tk-cm">   (pkt_len &gt;= 4, off &lt;= pkt_len - 4; UB if violated). */</span>'],
            [6, '<span class="tk-kw">#if</span> defined(__cplusplus)'],
            [7, '<span class="tk-kw">extern</span> <span class="tk-st">"C"</span> {'],
            [8, '<span class="tk-kw">#endif</span>'],
            [9, '<span class="tk-ty">uint32_t</span> <span class="tk-fn">read_be32_c</span>(', "hl-ok"],
            [10, '    <span class="tk-kw">const</span> <span class="tk-ty">uint8_t</span>* pkt, <span class="tk-ty">size_t</span> pkt_len, <span class="tk-ty">size_t</span> off);', "hl-ok"],
            [11, '<span class="tk-kw">#if</span> defined(__cplusplus)'],
            [12, '} <span class="tk-cm">// extern "C"</span>'],
            [13, '<span class="tk-kw">#endif</span>'],
          ],
          caller: [
            [1, '<span class="tk-kw">#include</span> <span class="tk-st">"first.h"</span>'],
            [2, ""],
            [3, '<span class="tk-ty">int</span> <span class="tk-fn">parse_hdr</span>(<span class="tk-kw">const</span> <span class="tk-ty">uint8_t</span>* buf, <span class="tk-ty">size_t</span> len, <span class="tk-ty">uint32_t</span>* out) {'],
            [4, '    <span class="tk-kw">if</span> (len &lt; <span class="tk-nm">4</span>) <span class="tk-kw">return</span> -<span class="tk-nm">1</span>; <span class="tk-cm">// C boundary upholds requires</span>', "hl-ok"],
            [5, '    *out = <span class="tk-fn">read_be32_c</span>(buf, len, <span class="tk-nm">0</span>);'],
            [6, '    <span class="tk-kw">return</span> <span class="tk-nm">0</span>;'],
            [7, "}"],
          ],
        },
      },
      alloc: {
        stem: "scratch",
        cmd: "rheniumc -O2 --no-abort-alloc --emit-header=scratch.h --emit-obj=scratch.o scratch.rhn && nm -u scratch.o",
        nmTitle: "scratch.o",
        nmEmpty: false,
        nmSyms: "U calloc\nU free",
        nmSub: "Allocator symbols only — zero abort() under --no-abort-alloc.",
        cap: '<code>T[n] else { ... }</code> handles allocation failure explicitly; <code>--no-abort-alloc</code> forbids implicit <code>abort()</code>.',
        files: {
          rhn: [
            [1, '<span class="tk-kw">module</span> demo.scratch;'],
            [2, ""],
            [3, '<span class="tk-kw">export c</span> <span class="tk-ty">i64</span> <span class="tk-fn">scratch_sum</span>(<span class="tk-kw">noalias const</span> <span class="tk-ty">u8</span>[] src) {'],
            [4, '    <span class="tk-kw">if</span> (src.len == <span class="tk-nm">0</span> || src.len &gt; <span class="tk-nm">65536</span>) { <span class="tk-kw">return</span> <span class="tk-nm">0</span>; }'],
            [5, '    <span class="tk-ty">u8</span>[src.len] tmp <span class="tk-kw">else</span> { <span class="tk-kw">return</span> -<span class="tk-nm">1</span>; };', "hl-ok"],
            [6, '    <span class="tk-ty">u64</span> acc = <span class="tk-nm">0</span>;'],
            [7, '    <span class="tk-kw">for</span> (<span class="tk-ty">usize</span> i = <span class="tk-nm">0</span>; i &lt; src.len; i++)'],
            [8, '    <span class="tk-kw">invariant</span> i &lt;= src.len &amp;&amp; acc &lt;= <span class="tk-ty">u64</span>(i) * <span class="tk-nm">255</span> {'],
            [9, '        tmp[i] = src[i];'],
            [10, '        acc += <span class="tk-ty">u64</span>(tmp[i]);'],
            [11, "    }"],
            [12, '    <span class="tk-kw">return</span> <span class="tk-ty">i64</span>(acc);'],
            [13, "}"],
          ],
          hdr: [
            [1, '<span class="tk-kw">#pragma</span> once'],
            [2, '<span class="tk-kw">#include</span> <span class="tk-st">&lt;stddef.h&gt;</span>'],
            [3, '<span class="tk-kw">#include</span> <span class="tk-st">&lt;stdint.h&gt;</span>'],
            [4, '<span class="tk-cm">/* Contract: noalias src; returns -1 on OOM. */</span>'],
            [5, '<span class="tk-kw">#if</span> defined(__cplusplus)'],
            [6, '<span class="tk-kw">extern</span> <span class="tk-st">"C"</span> {'],
            [7, '<span class="tk-kw">#endif</span>'],
            [8, '<span class="tk-ty">int64_t</span> <span class="tk-fn">scratch_sum</span>(<span class="tk-kw">const</span> <span class="tk-ty">uint8_t</span>* src, <span class="tk-ty">size_t</span> src_len);', "hl-ok"],
            [9, '<span class="tk-kw">#if</span> defined(__cplusplus)'],
            [10, '} <span class="tk-cm">// extern "C"</span>'],
            [11, '<span class="tk-kw">#endif</span>'],
          ],
          caller: [
            [1, '<span class="tk-kw">#include</span> <span class="tk-st">"scratch.h"</span>'],
            [2, ""],
            [3, '<span class="tk-ty">int64_t</span> s = <span class="tk-fn">scratch_sum</span>(buf, len);'],
            [4, '<span class="tk-kw">if</span> (s &lt; <span class="tk-nm">0</span>) { <span class="tk-cm">/* handle OOM cleanly, no process abort */</span> }'],
          ],
        },
      },
      io: {
        stem: "hosted_io",
        cmd: "rheniumc -O2 --emit-header=hosted_io.h --emit-obj=hosted_io.o hosted_io.rhn && nm -u hosted_io.o",
        nmTitle: "hosted_io.o",
        nmEmpty: false,
        nmSyms: "U write",
        nmSub: "Predeclared print/write_stdout lowers to POSIX write(2). Optional std.io/std.os opt into runtime/rhenium_os.c.",
        cap: "Hosted I/O is opt-in: pure slice code never pulls platform I/O symbols or the C11 OS shim.",
        files: {
          rhn: [
            [1, '<span class="tk-kw">module</span> demo.io_log;'],
            [2, ""],
            [3, '<span class="tk-kw">export c</span> <span class="tk-ty">void</span> <span class="tk-fn">log_ok</span>() {'],
            [4, '    <span class="tk-fn">print</span>(<span class="tk-st">"ok\\n"</span>);', "hl-ok"],
            [5, "}"],
          ],
          hdr: [
            [1, '<span class="tk-kw">#pragma</span> once'],
            [2, '<span class="tk-kw">#if</span> defined(__cplusplus)'],
            [3, '<span class="tk-kw">extern</span> <span class="tk-st">"C"</span> {'],
            [4, '<span class="tk-kw">#endif</span>'],
            [5, '<span class="tk-ty">void</span> <span class="tk-fn">log_ok</span>(<span class="tk-ty">void</span>);', "hl-ok"],
            [6, '<span class="tk-kw">#if</span> defined(__cplusplus)'],
            [7, '} <span class="tk-cm">// extern "C"</span>'],
            [8, '<span class="tk-kw">#endif</span>'],
          ],
          caller: [
            [1, '<span class="tk-kw">#include</span> <span class="tk-st">"hosted_io.h"</span>'],
            [2, ""],
            [3, '<span class="tk-cm">/* Link with standard libc (provides POSIX write). */</span>'],
            [4, '<span class="tk-fn">log_ok</span>();'],
          ],
        },
      },
    };

    const fileTabs = Array.from(root.querySelectorAll("[data-m5-file]"));
    const featBtns = Array.from(root.querySelectorAll("[data-m5-feat]"));
    const codeEl = root.querySelector("[data-m5-code]");
    const capEl = root.querySelector("[data-m5-cap]");
    const nmEl = root.querySelector("[data-m5-nm]");
    const cmdEl = root.querySelector("[data-m5-cmd]");

    let feat = "pure";
    let fileKey = "rhn";

    function render(doAnnounce) {
      const f = FEATURES[feat];
      const labels = { rhn: `${f.stem}.rhn`, hdr: `${f.stem}.h`, caller: "caller.c" };
      fileTabs.forEach(t => {
        t.textContent = labels[t.dataset.m5File];
        t.setAttribute("aria-pressed", String(t.dataset.m5File === fileKey));
      });
      featBtns.forEach(b => b.setAttribute("aria-pressed", String(b.dataset.m5Feat === feat)));
      cmdEl.textContent = f.cmd;
      if (capEl) capEl.innerHTML = f.cap;
      codeEl.innerHTML = f.files[fileKey].map(([n, h, c]) =>
        `<div class="cl ${c || ""}"><span class="ln">${n}</span><span class="ct">${h}</span></div>`
      ).join("");
      nmEl.innerHTML = `<div class="nm-cmd">$ <strong>nm -u</strong> ${f.nmTitle}</div>` +
        (f.nmEmpty
          ? `<div class="nm-empty">✓ 0 undefined symbols</div>`
          : `<pre class="nm-syms">${f.nmSyms}</pre>`) +
        `<div class="nm-sub">${f.nmSub}</div>`;
      if (doAnnounce) announce(`Showing ${labels[fileKey]} for ${f.nmTitle}`);
    }

    fileTabs.forEach(t => t.addEventListener("click", () => { fileKey = t.dataset.m5File; render(true); }));
    featBtns.forEach(b => b.addEventListener("click", () => { feat = b.dataset.m5Feat; render(true); }));
  }

  initInstallSwitchers();
  initFilmPlayer();
  initModule01();
  initModule02();
  initModule03();
  initModule04();
  initModule05();
})();
