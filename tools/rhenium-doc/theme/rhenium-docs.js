/* Rhenium Documentation Progressive Enhancement JS
 * Vanilla ES6, zero frameworks, zero external runtime dependencies.
 * Features: light/dark persistence, Ctrl+K modal search over searchindex.json,
 * delegated code copy, IntersectionObserver TOC scroll-spy, mobile drawer, KaTeX auto-render.
 */
(() => {
  "use strict";

  function docRoot() {
    const meta = document.querySelector('meta[name="rhn-root"]');
    return meta ? meta.getAttribute("content") || "./" : "./";
  }

  function initTheme() {
    const root = document.documentElement;
    const button = document.querySelector("[data-theme-toggle]");
    if (!button) return;

    function apply(dark) {
      root.dataset.theme = dark ? "dark" : "light";
      button.setAttribute("aria-pressed", String(dark));
      button.setAttribute("aria-label", dark ? "Switch to light mode" : "Switch to dark mode");
    }

    apply(root.dataset.theme === "dark");
    button.addEventListener("click", () => {
      apply(root.dataset.theme !== "dark");
      try {
        localStorage.setItem("rhn.theme", root.dataset.theme);
      } catch {}
    });
  }

  function initSidebarAndDrawer() {
    const sidebar = document.querySelector(".rhn-sidebar");
    const drawer = document.querySelector("dialog.rhn-drawer");
    const openBtn = document.querySelector("[data-drawer-open]");
    const closeBtn = document.querySelector("[data-drawer-close]");
    const drawerBody = document.querySelector("[data-drawer-nav]");

    function loadTreeState() {
      try {
        const raw = sessionStorage.getItem("rhn.tree");
        if (raw) {
          const parsed = JSON.parse(raw);
          if (parsed && typeof parsed === "object" && !Array.isArray(parsed)) return parsed;
        }
      } catch {}
      return {};
    }

    function saveTreeState(state) {
      try {
        sessionStorage.setItem("rhn.tree", JSON.stringify(state));
      } catch {}
    }

    let syncing = false;
    function syncContainers(sectionName, isOpen) {
      if (syncing) return;
      syncing = true;
      const state = loadTreeState();
      state[sectionName] = isOpen;
      saveTreeState(state);
      const selector = 'details[data-section="' + CSS.escape(sectionName) + '"]';
      for (const container of [sidebar, drawerBody]) {
        if (!container) continue;
        const target = container.querySelector(selector);
        if (target && target.open !== isOpen) target.open = isOpen;
      }
      syncing = false;
    }

    function wireTree(container) {
      if (!container) return;
      const state = loadTreeState();
      const detailsList = Array.from(container.querySelectorAll("details[data-section]"));
      for (const d of detailsList) {
        const sec = d.dataset.section || "";
        if (Object.prototype.hasOwnProperty.call(state, sec)) {
          d.open = Boolean(state[sec]);
        }
        if (d.querySelector('[aria-current="page"]')) d.open = true;
        d.addEventListener("toggle", () => syncContainers(sec, d.open));
      }
    }

    wireTree(sidebar);

    if (drawer && openBtn && drawerBody && sidebar) {
      let cloned = false;
      openBtn.addEventListener("click", () => {
        if (!cloned) {
          drawerBody.innerHTML = sidebar.innerHTML;
          wireTree(drawerBody);
          cloned = true;
        }
        drawer.showModal();
        openBtn.setAttribute("aria-expanded", "true");
      });
      const closeDrawer = () => {
        if (drawer.open) drawer.close();
        openBtn.setAttribute("aria-expanded", "false");
      };
      if (closeBtn) closeBtn.addEventListener("click", closeDrawer);
      drawer.addEventListener("click", ev => {
        if (ev.target === drawer) closeDrawer();
      });
      drawer.addEventListener("close", () => {
        openBtn.setAttribute("aria-expanded", "false");
      });
    }
  }

  function initSearch() {
    const dialog = document.querySelector("dialog.rhn-search-dialog");
    const triggers = document.querySelectorAll("[data-search-open]");
    if (!dialog) return;

    const input = dialog.querySelector(".rhn-search-input");
    const list = dialog.querySelector(".rhn-search-results");
    const status = dialog.querySelector(".rhn-search-status");
    const closeBtn = dialog.querySelector("[data-search-close]");
    let indexPromise = null;
    let activeIdx = 0;
    let lastMatches = [];

    function loadIndex() {
      if (!indexPromise) {
        status.textContent = "Loading search index...";
        indexPromise = fetch(docRoot() + "searchindex.json")
          .then(r => {
            if (!r.ok) throw new Error("HTTP " + r.status);
            return r.json();
          })
          .then(data => {
            const entries = Array.isArray(data.entries) ? data.entries : [];
            return entries.map(e => ({
              url: String(e.url || ""),
              title: String(e.title || ""),
              section: String(e.section || ""),
              kind: String(e.kind || "page"),
              excerpt: String(e.excerpt || ""),
              titleLow: String(e.title || "").toLowerCase(),
              sectionLow: String(e.section || "").toLowerCase(),
              excerptLow: String(e.excerpt || "").toLowerCase(),
              kwLow: (Array.isArray(e.keywords) ? e.keywords.join(" ") : "").toLowerCase(),
            }));
          })
          .catch(err => {
            indexPromise = null;
            status.textContent = "Search index unavailable (" + err.message + ").";
            return null;
          });
      }
      return indexPromise;
    }

    function scoreEntry(e, terms) {
      let score = 0;
      for (const t of terms) {
        let best = 0;
        if (e.titleLow === t) best = 100;
        else if (e.titleLow.startsWith(t)) best = 60;
        else if (e.titleLow.includes(t)) best = 35;
        else if (e.kwLow.includes(t)) best = 20;
        else if (e.sectionLow.includes(t)) best = 10;
        else if (e.excerptLow.includes(t)) best = 5;
        if (best === 0) return 0;
        score += best;
      }
      return score;
    }

    function renderResults(entries, query) {
      list.textContent = "";
      if (entries === null) {
        lastMatches = [];
        input.removeAttribute("aria-activedescendant");
        return;
      }
      const q = query.trim().toLowerCase();
      if (!q) {
        lastMatches = entries.slice(0, 10);
        status.textContent = entries.length + " indexed items. Type to filter by symbol, builtin, or topic.";
      } else {
        const terms = q.split(/\s+/).filter(Boolean);
        const scored = [];
        for (const e of entries) {
          const sc = scoreEntry(e, terms);
          if (sc > 0) scored.push({ e, sc });
        }
        scored.sort((a, b) =>
          b.sc - a.sc || a.e.title.localeCompare(b.e.title) || a.e.url.localeCompare(b.e.url)
        );
        lastMatches = scored.slice(0, 12).map(x => x.e);
        status.textContent = lastMatches.length
          ? "Showing " + lastMatches.length + " of " + scored.length + " matches."
          : 'No matches for "' + query + '".';
      }
      activeIdx = 0;
      const root = docRoot();
      lastMatches.forEach((e, idx) => {
        const li = document.createElement("li");
        li.setAttribute("role", "presentation");
        const a = document.createElement("a");
        a.className = "rhn-search-option";
        a.id = "rhn-search-opt-" + idx;
        a.href = root + e.url;
        a.tabIndex = -1;
        a.setAttribute("role", "option");
        a.setAttribute("aria-selected", idx === 0 ? "true" : "false");

        const titleRow = document.createElement("span");
        titleRow.className = "rhn-search-opt-title";
        const badge = document.createElement("span");
        badge.className = "rhn-kind";
        badge.textContent = e.kind;
        const titleTxt = document.createElement("span");
        titleTxt.textContent = e.title;
        titleRow.appendChild(badge);
        titleRow.appendChild(titleTxt);

        const meta = document.createElement("span");
        meta.className = "rhn-search-opt-meta";
        meta.textContent = e.section + (e.excerpt ? " — " + e.excerpt : "");

        a.appendChild(titleRow);
        a.appendChild(meta);
        a.addEventListener("click", () => dialog.close());
        li.appendChild(a);
        list.appendChild(li);
      });
      if (lastMatches.length > 0) {
        input.setAttribute("aria-activedescendant", "rhn-search-opt-0");
      } else {
        input.removeAttribute("aria-activedescendant");
      }
    }

    function setSelected(next) {
      if (!lastMatches.length) return;
      activeIdx = (next + lastMatches.length) % lastMatches.length;
      const opts = list.querySelectorAll(".rhn-search-option");
      opts.forEach((opt, i) => {
        const sel = i === activeIdx;
        opt.setAttribute("aria-selected", sel ? "true" : "false");
        if (sel) {
          input.setAttribute("aria-activedescendant", opt.id);
          opt.scrollIntoView({ block: "nearest" });
        }
      });
    }

    async function openDialog() {
      if (!dialog.open) dialog.showModal();
      input.focus();
      input.select();
      const entries = await loadIndex();
      renderResults(entries, input.value);
    }

    triggers.forEach(btn => btn.addEventListener("click", openDialog));
    if (closeBtn) closeBtn.addEventListener("click", () => dialog.close());
    dialog.addEventListener("click", ev => {
      if (ev.target === dialog) dialog.close();
    });

    input.addEventListener("input", async () => {
      const entries = await loadIndex();
      renderResults(entries, input.value);
    });

    input.addEventListener("keydown", ev => {
      if (ev.isComposing) return;
      if (ev.key === "ArrowDown") {
        ev.preventDefault();
        setSelected(activeIdx + 1);
      } else if (ev.key === "ArrowUp") {
        ev.preventDefault();
        setSelected(activeIdx - 1);
      } else if (ev.key === "Enter" && lastMatches[activeIdx]) {
        ev.preventDefault();
        dialog.close();
        window.location.href = docRoot() + lastMatches[activeIdx].url;
      }
    });

    document.addEventListener("keydown", ev => {
      if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === "k") {
        ev.preventDefault();
        if (dialog.open) dialog.close();
        else openDialog();
      }
    });
  }

  function initCopy() {
    const timers = new WeakMap();
    document.addEventListener("click", async ev => {
      const btn = ev.target.closest("[data-copy]");
      if (!btn) return;
      const box = btn.closest(".rhn-code");
      const code = box ? box.querySelector("pre code") : null;
      if (!code) return;
      clearTimeout(timers.get(btn));
      try {
        await navigator.clipboard.writeText(code.textContent);
        btn.textContent = "Copied!";
      } catch {
        const range = document.createRange();
        range.selectNodeContents(code);
        const sel = window.getSelection();
        sel.removeAllRanges();
        sel.addRange(range);
        btn.textContent = "Select & copy";
      }
      timers.set(btn, setTimeout(() => { btn.textContent = "Copy"; }, 1800));
    });
  }

  function initMath() {
    const article = document.querySelector(".rhn-article");
    if (!article || !window.katex) return;

    // Render explicit display math blocks (`$$...$$`) and inline spans (`\(...\)`).
    article.querySelectorAll(".rhn-math-block").forEach(el => {
      let tex = el.textContent.trim();
      if (tex.startsWith("$$") && tex.endsWith("$$") && tex.length >= 4) {
        tex = tex.slice(2, -2).trim();
      }
      try {
        window.katex.render(tex, el, {
          displayMode: true,
          throwOnError: false,
          trust: false,
          output: "htmlAndMathml",
        });
      } catch {}
    });

    article.querySelectorAll(".math-inline").forEach(el => {
      let tex = el.textContent.trim();
      if (tex.startsWith("\\(") && tex.endsWith("\\)") && tex.length >= 4) {
        tex = tex.slice(2, -2).trim();
      }
      try {
        window.katex.render(tex, el, {
          displayMode: false,
          throwOnError: false,
          trust: false,
          output: "htmlAndMathml",
        });
      } catch {}
    });
  }

  function initScrollSpy() {
    const headings = Array.from(document.querySelectorAll(".rhn-article h2[id], .rhn-article h3[id]"));
    const tocLinks = Array.from(document.querySelectorAll(".toc-list a[href^='#']"));
    if (!headings.length || !tocLinks.length) return;

    const byId = new Map();
    for (const a of tocLinks) {
      const id = a.getAttribute("href").slice(1);
      if (!byId.has(id)) byId.set(id, []);
      byId.get(id).push(a);
    }

    function mark(activeId) {
      for (const a of tocLinks) a.removeAttribute("aria-current");
      const targets = byId.get(activeId);
      if (targets) {
        targets.forEach(a => {
          a.setAttribute("aria-current", "location");
          if (a.closest(".rhn-toc")) {
            a.scrollIntoView({ block: "nearest", inline: "nearest" });
          }
        });
      }
    }

    function sync() {
      if (window.innerHeight + window.scrollY >= document.documentElement.scrollHeight - 4) {
        mark(headings[headings.length - 1].id);
        return;
      }
      let current = headings[0].id;
      for (const h of headings) {
        if (h.getBoundingClientRect().top <= 88) current = h.id;
        else break;
      }
      mark(current);
    }

    let ticking = false;
    const schedule = () => {
      if (!ticking) {
        ticking = true;
        requestAnimationFrame(() => {
          ticking = false;
          sync();
        });
      }
    };

    window.addEventListener("scroll", schedule, { passive: true });
    window.addEventListener("resize", schedule, { passive: true });
    window.addEventListener("hashchange", schedule);
    sync();
  }

  function initSymbolHovers() {
    const syms = Array.from(document.querySelectorAll(".rhn-sym[data-sym]"));
    if (!syms.length) return;

    // Install roving focus: one Tab stop per code block; ArrowLeft, ArrowRight, Home, End
    // move among annotated symbols inside the same block so Tab navigation stays brisk.
    const groups = new Map();
    const symToGroup = new WeakMap();
    for (const el of syms) {
      const container = el.closest(".rhn-code") || el.closest("pre") || document.body;
      let list = groups.get(container);
      if (!list) {
        list = [];
        groups.set(container, list);
      }
      el.setAttribute("role", "button");
      el.setAttribute("tabindex", list.length === 0 ? "0" : "-1");
      list.push(el);
      symToGroup.set(el, list);
    }

    function setRovingActive(el) {
      const list = symToGroup.get(el);
      if (!list) return;
      for (const item of list) {
        item.setAttribute("tabindex", item === el ? "0" : "-1");
      }
    }

    const pop = document.createElement("div");
    pop.className = "rhn-hover-popover";
    pop.id = "rhn-hover-popover";
    pop.setAttribute("role", "region");
    pop.setAttribute("aria-label", "Symbol details");
    pop.tabIndex = -1;
    pop.hidden = true;
    document.body.appendChild(pop);

    let activeEl = null;
    let hoverEl = null;
    let focusEl = null;
    let pinnedEl = null;
    let hoverPop = false;
    let popHasFocus = false;
    let hideTimer = null;
    let wasPinnedOnDown = false;

    function cancelHide() {
      if (hideTimer !== null) {
        clearTimeout(hideTimer);
        hideTimer = null;
      }
    }

    function hideNow() {
      cancelHide();
      if (activeEl) {
        activeEl.removeAttribute("aria-describedby");
        activeEl = null;
      }
      pinnedEl = null;
      pop.hidden = true;
    }

    function shouldStayOpen() {
      if (!activeEl) return false;
      return hoverPop || popHasFocus || hoverEl === activeEl || focusEl === activeEl || pinnedEl === activeEl;
    }

    function scheduleHide() {
      cancelHide();
      hideTimer = setTimeout(() => {
        if (!shouldStayOpen()) hideNow();
      }, 140);
    }

    function positionFor(el) {
      const r = el.getBoundingClientRect();
      const gap = 8;
      const vw = window.innerWidth;
      const vh = window.innerHeight;
      pop.style.left = "0px";
      pop.style.top = "0px";
      pop.hidden = false;
      const pw = pop.offsetWidth;
      const ph = pop.offsetHeight;
      let left = Math.max(12, Math.min(r.left, vw - pw - 12));
      let top = r.bottom + gap;
      if (top + ph > vh - 12 && r.top - ph - gap > 12) {
        top = r.top - ph - gap;
      } else {
        top = Math.max(12, Math.min(top, vh - ph - 12));
      }
      pop.style.left = Math.round(left) + "px";
      pop.style.top = Math.round(top) + "px";
    }

    function showFor(el) {
      const symId = el.getAttribute("data-sym");
      if (!symId) return;
      const card = document.getElementById("rhn-sym-" + symId);
      if (!card) return;
      cancelHide();
      if (activeEl && activeEl !== el) activeEl.removeAttribute("aria-describedby");
      activeEl = el;
      pop.textContent = "";
      for (const child of card.children) {
        const clone = child.cloneNode(true);
        clone.removeAttribute("id");
        pop.appendChild(clone);
      }
      el.setAttribute("aria-describedby", pop.id);
      positionFor(el);
    }

    function syncPosition() {
      if (pop.hidden || !activeEl) return;
      const r = activeEl.getBoundingClientRect();
      if (r.bottom < 0 || r.top > window.innerHeight || r.right < 0 || r.left > window.innerWidth) {
        hideNow();
        return;
      }
      const pre = activeEl.closest("pre");
      if (pre) {
        const pr = pre.getBoundingClientRect();
        if (r.right < pr.left || r.left > pr.right) {
          hideNow();
          return;
        }
      }
      positionFor(activeEl);
    }

    document.addEventListener("pointerover", ev => {
      if (ev.pointerType === "touch") return;
      const el = ev.target.closest(".rhn-sym[data-sym]");
      if (el) {
        hoverEl = el;
        showFor(el);
      }
    });
    document.addEventListener("pointerout", ev => {
      if (ev.pointerType === "touch") return;
      const el = ev.target.closest(".rhn-sym[data-sym]");
      if (el && el === hoverEl) {
        hoverEl = null;
        scheduleHide();
      }
    });
    document.addEventListener("pointerdown", ev => {
      const el = ev.target.closest(".rhn-sym[data-sym]");
      wasPinnedOnDown = Boolean(el && pinnedEl === el && !pop.hidden);
    });
    document.addEventListener("focusin", ev => {
      if (pop.contains(ev.target)) {
        popHasFocus = true;
        cancelHide();
        return;
      }
      const el = ev.target.closest(".rhn-sym[data-sym]");
      if (el) {
        focusEl = el;
        setRovingActive(el);
        showFor(el);
      }
    });
    document.addEventListener("focusout", ev => {
      if (pop.contains(ev.target)) {
        popHasFocus = false;
        scheduleHide();
        return;
      }
      const el = ev.target.closest(".rhn-sym[data-sym]");
      if (el && el === focusEl) {
        focusEl = null;
        scheduleHide();
      }
    });
    document.addEventListener("click", ev => {
      const el = ev.target.closest(".rhn-sym[data-sym]");
      if (el) {
        setRovingActive(el);
        if (wasPinnedOnDown) {
          wasPinnedOnDown = false;
          hideNow();
        } else {
          pinnedEl = el;
          showFor(el);
        }
      } else if (!pop.contains(ev.target)) {
        hideNow();
      }
    });
    document.addEventListener("keydown", ev => {
      if (ev.key === "Escape" && !pop.hidden) {
        const returnTo = popHasFocus ? activeEl : null;
        hideNow();
        if (returnTo) returnTo.focus();
        return;
      }
      const el = ev.target.closest ? ev.target.closest(".rhn-sym[data-sym]") : null;
      if (!el) return;
      const list = symToGroup.get(el);
      if (list && (ev.key === "ArrowRight" || ev.key === "ArrowLeft" || ev.key === "Home" || ev.key === "End")) {
        ev.preventDefault();
        const idx = list.indexOf(el);
        let nextIdx = idx;
        if (ev.key === "ArrowRight") nextIdx = (idx + 1) % list.length;
        else if (ev.key === "ArrowLeft") nextIdx = (idx - 1 + list.length) % list.length;
        else if (ev.key === "Home") nextIdx = 0;
        else if (ev.key === "End") nextIdx = list.length - 1;
        const target = list[nextIdx];
        setRovingActive(target);
        target.focus();
        return;
      }
      if (ev.key === "Enter" || ev.key === " ") {
        ev.preventDefault();
        if (pinnedEl === el && !pop.hidden) hideNow();
        else {
          pinnedEl = el;
          showFor(el);
        }
      } else if (ev.key === "ArrowDown" && !pop.hidden && pop.scrollHeight > pop.clientHeight) {
        ev.preventDefault();
        pop.focus();
      }
    });
    pop.addEventListener("pointerenter", () => {
      hoverPop = true;
      cancelHide();
    });
    pop.addEventListener("pointerleave", () => {
      hoverPop = false;
      scheduleHide();
    });
    window.addEventListener("scroll", syncPosition, { passive: true });
    window.addEventListener("resize", syncPosition, { passive: true });
    for (const pre of document.querySelectorAll(".rhn-code pre")) {
      if (pre.querySelector(".rhn-sym[data-sym]")) {
        pre.addEventListener("scroll", syncPosition, { passive: true });
      }
    }
  }

  function initHeroWorkbench() {
    const mount = document.querySelector("[data-rhn-hero]");
    if (!mount) return;

    const BOUNDARIES = {
      bounds: '<strong>Where did the bounds check go?</strong> To the caller. Inside Rhenium, callers must prove <code>pkt.len &gt;= 4</code> and <code>off &lt;= pkt.len - 4</code> before calling <code>read_be32</code>; untrusted wire inputs still need a runtime <code>if</code> at the parser boundary. Foreign C callers across <code>export c</code> must uphold exported preconditions themselves.',
      overflow: '<strong>What this proof establishes:</strong> Given the loop invariant <code>lo &lt;= hi &amp;&amp; usize(hi) &lt;= xs.len</code> and <code>lo + (hi - lo) / 2</code>, every midpoint computation is overflow-free, <code>xs[usize(mid)]</code> is in bounds without runtime checks, and <code>decreases hi - lo</code> proves loop termination.',
      secret: '<strong>What this proof establishes:</strong> The <code>secret</code> type check rejects secret-dependent branches, indexing, division, and secret shift counts in Rhenium and lowers <code>ct_select</code> through a bitwise barrier on LLVM IR. LLVM machine codegen and CPU microarchitecture remain outside this check.',
    };

    const BOUNDS = {
      guard_only: {
        stage: "Step 1/3 · Guard overflow",
        raw: `module net.frame;\n\npub u32 read_be32(const u8[] pkt, usize off)\nrequires off + 4 <= pkt.len\n{\n    u32 b0 = u32(pkt[off]);\n    u32 b1 = u32(pkt[off + 1]);\n    u32 b2 = u32(pkt[off + 2]);\n    u32 b3 = u32(pkt[off + 3]);\n    return (b0 << 24) | (b1 << 16) | (b2 << 8) | b3;\n}`,
        lines: [
          [1, '<span class="tok-kw">module</span> net.frame;'],
          [2, ''],
          [3, '<span class="tok-kw">pub</span> <span class="tok-ty">u32</span> <span class="tok-fn">read_be32</span>(<span class="tok-kw">const</span> <span class="tok-ty">u8</span>[] pkt, <span class="tok-ty">usize</span> off)'],
          [4, '<span class="tok-kw">requires</span> <span class="rhn-wb-erru">off + 4</span> &lt;= pkt.len', 'hl-err'],
          [5, '{'],
          [6, '    <span class="tok-ty">u32</span> b0 = <span class="tok-ty">u32</span>(pkt[off]);'],
          [7, '    <span class="tok-ty">u32</span> b1 = <span class="tok-ty">u32</span>(pkt[off + <span class="tok-num">1</span>]);'],
          [8, '    <span class="tok-ty">u32</span> b2 = <span class="tok-ty">u32</span>(pkt[off + <span class="tok-num">2</span>]);'],
          [9, '    <span class="tok-ty">u32</span> b3 = <span class="tok-ty">u32</span>(pkt[off + <span class="tok-num">3</span>]);'],
          [10, '    <span class="tok-kw">return</span> (b0 &lt;&lt; <span class="tok-num">24</span>) | (b1 &lt;&lt; <span class="tok-num">16</span>) | (b2 &lt;&lt; <span class="tok-num">8</span>) | b3;'],
          [11, '}']
        ],
        cmd: "rheniumc --check net/frame.rhn",
        pill: ["REJECTED · exit 1", "err"],
        out: `<div class="rhn-wb-cmd">$ <strong>rheniumc --check</strong> net/frame.rhn</div>
          <div class="rhn-wb-diag"><div class="rhn-wb-diag-err">frame.rhn:4:10: error[proof]: cannot establish that \`+\` does not overflow</div><div class="rhn-wb-diag-note">inferred operand ranges are 0..18446744073709551615 and 4</div></div>
          <div class="rhn-wb-ce"><div class="rhn-wb-ce-lbl">SMT Counterexample (Guard Overflow)</div><div class="rhn-wb-ce-val">off = 18446744073709551612</div><div class="rhn-wb-ce-sub">off + 4 &equiv; 0 (mod 2<sup>64</sup>) &rarr; wraps past <code>off + 4 &lt;= pkt.len</code> in unchecked C.</div></div>`
      },
      guard_and_oob: {
        stage: "Guard overflow + off-by-one",
        raw: `module net.frame;\n\npub u32 read_be32(const u8[] pkt, usize off)\nrequires off + 4 <= pkt.len\n{\n    u32 b0 = u32(pkt[off]);\n    u32 b1 = u32(pkt[off + 1]);\n    u32 b2 = u32(pkt[off + 2]);\n    u32 b3 = u32(pkt[off + 4]);\n    return (b0 << 24) | (b1 << 16) | (b2 << 8) | b3;\n}`,
        lines: [
          [1, '<span class="tok-kw">module</span> net.frame;'],
          [2, ''],
          [3, '<span class="tok-kw">pub</span> <span class="tok-ty">u32</span> <span class="tok-fn">read_be32</span>(<span class="tok-kw">const</span> <span class="tok-ty">u8</span>[] pkt, <span class="tok-ty">usize</span> off)'],
          [4, '<span class="tok-kw">requires</span> <span class="rhn-wb-erru">off + 4</span> &lt;= pkt.len', 'hl-err'],
          [5, '{'],
          [6, '    <span class="tok-ty">u32</span> b0 = <span class="tok-ty">u32</span>(pkt[off]);'],
          [7, '    <span class="tok-ty">u32</span> b1 = <span class="tok-ty">u32</span>(pkt[off + <span class="tok-num">1</span>]);'],
          [8, '    <span class="tok-ty">u32</span> b2 = <span class="tok-ty">u32</span>(pkt[off + <span class="tok-num">2</span>]);'],
          [9, '    <span class="tok-ty">u32</span> b3 = <span class="tok-ty">u32</span>(<span class="rhn-wb-erru">pkt[off + 4]</span>);', 'hl-err'],
          [10, '    <span class="tok-kw">return</span> (b0 &lt;&lt; <span class="tok-num">24</span>) | (b1 &lt;&lt; <span class="tok-num">16</span>) | (b2 &lt;&lt; <span class="tok-num">8</span>) | b3;'],
          [11, '}']
        ],
        cmd: "rheniumc --check net/frame.rhn",
        pill: ["REJECTED · exit 1", "err"],
        out: `<div class="rhn-wb-cmd">$ <strong>rheniumc --check</strong> net/frame.rhn</div>
          <div class="rhn-wb-diag"><div class="rhn-wb-diag-err">frame.rhn:4:10: error[proof]: cannot establish that \`+\` does not overflow</div><div class="rhn-wb-diag-note">counterexample: off = 18446744073709551612</div></div>
          <div class="rhn-wb-diag"><div class="rhn-wb-diag-err">frame.rhn:9:18: error[proof]: cannot establish that this index is in bounds</div><div class="rhn-wb-diag-note">counterexample: off = 0, pkt.len = 4</div></div>`
      },
      oob_only: {
        stage: "Step 2/3 · Off-by-one caught",
        raw: `module net.frame;\n\npub u32 read_be32(const u8[] pkt, usize off)\nrequires pkt.len >= 4\nrequires off <= pkt.len - 4\n{\n    u32 b0 = u32(pkt[off]);\n    u32 b1 = u32(pkt[off + 1]);\n    u32 b2 = u32(pkt[off + 2]);\n    u32 b3 = u32(pkt[off + 4]);\n    return (b0 << 24) | (b1 << 16) | (b2 << 8) | b3;\n}`,
        lines: [
          [1, '<span class="tok-kw">module</span> net.frame;'],
          [2, ''],
          [3, '<span class="tok-kw">pub</span> <span class="tok-ty">u32</span> <span class="tok-fn">read_be32</span>(<span class="tok-kw">const</span> <span class="tok-ty">u8</span>[] pkt, <span class="tok-ty">usize</span> off)'],
          [4, '<span class="tok-kw">requires</span> pkt.len &gt;= <span class="tok-num">4</span>', 'hl-ok'],
          [5, '<span class="tok-kw">requires</span> off &lt;= pkt.len - <span class="tok-num">4</span>', 'hl-ok'],
          [6, '{'],
          [7, '    <span class="tok-ty">u32</span> b0 = <span class="tok-ty">u32</span>(pkt[off]);'],
          [8, '    <span class="tok-ty">u32</span> b1 = <span class="tok-ty">u32</span>(pkt[off + <span class="tok-num">1</span>]);'],
          [9, '    <span class="tok-ty">u32</span> b2 = <span class="tok-ty">u32</span>(pkt[off + <span class="tok-num">2</span>]);'],
          [10, '    <span class="tok-ty">u32</span> b3 = <span class="tok-ty">u32</span>(<span class="rhn-wb-erru">pkt[off + 4]</span>);', 'hl-err'],
          [11, '    <span class="tok-kw">return</span> (b0 &lt;&lt; <span class="tok-num">24</span>) | (b1 &lt;&lt; <span class="tok-num">16</span>) | (b2 &lt;&lt; <span class="tok-num">8</span>) | b3;'],
          [12, '}']
        ],
        cmd: "rheniumc --check net/frame.rhn",
        pill: ["REJECTED · exit 1", "err"],
        out: `<div class="rhn-wb-cmd">$ <strong>rheniumc --check</strong> net/frame.rhn</div>
          <div class="rhn-wb-diag"><div class="rhn-wb-diag-err">frame.rhn:10:18: error[proof]: cannot establish that this index is in bounds</div><div class="rhn-wb-diag-note">add a requires clause, branch, or loop invariant proving index &lt; .len</div></div>
          <div class="rhn-wb-ce"><div class="rhn-wb-ce-lbl">SMT Counterexample (Off-by-One)</div><div class="rhn-wb-ce-val">off = 0, pkt.len = 4</div><div class="rhn-wb-ce-sub">A 4-byte slice has indices 0..3; <code>pkt[4]</code> reads past the end.</div></div>
          <div class="rhn-wb-cells"><span>pkt[0..4]:</span><span class="rhn-wb-cell ok">0</span><span class="rhn-wb-cell ok">1</span><span class="rhn-wb-cell ok">2</span><span class="rhn-wb-cell ok">3</span><span class="rhn-wb-cell oob">&times; 4</span></div>`
      },
      proved: {
        stage: "Step 3/3 · Proved → 6-byte x86-64",
        raw: `module net.frame;\n\npub u32 read_be32(const u8[] pkt, usize off)\nrequires pkt.len >= 4\nrequires off <= pkt.len - 4\n{\n    u32 b0 = u32(pkt[off]);\n    u32 b1 = u32(pkt[off + 1]);\n    u32 b2 = u32(pkt[off + 2]);\n    u32 b3 = u32(pkt[off + 3]);\n    return (b0 << 24) | (b1 << 16) | (b2 << 8) | b3;\n}`,
        lines: [
          [1, '<span class="tok-kw">module</span> net.frame;'],
          [2, ''],
          [3, '<span class="tok-kw">pub</span> <span class="tok-ty">u32</span> <span class="tok-fn">read_be32</span>(<span class="tok-kw">const</span> <span class="tok-ty">u8</span>[] pkt, <span class="tok-ty">usize</span> off)'],
          [4, '<span class="tok-kw">requires</span> pkt.len &gt;= <span class="tok-num">4</span>', 'hl-ok'],
          [5, '<span class="tok-kw">requires</span> off &lt;= pkt.len - <span class="tok-num">4</span>', 'hl-ok'],
          [6, '{'],
          [7, '    <span class="tok-ty">u32</span> b0 = <span class="tok-ty">u32</span>(pkt[off]);'],
          [8, '    <span class="tok-ty">u32</span> b1 = <span class="tok-ty">u32</span>(pkt[off + <span class="tok-num">1</span>]);'],
          [9, '    <span class="tok-ty">u32</span> b2 = <span class="tok-ty">u32</span>(pkt[off + <span class="tok-num">2</span>]);'],
          [10, '    <span class="tok-ty">u32</span> b3 = <span class="tok-ty">u32</span>(pkt[off + <span class="tok-num">3</span>]);', 'hl-ok'],
          [11, '    <span class="tok-kw">return</span> (b0 &lt;&lt; <span class="tok-num">24</span>) | (b1 &lt;&lt; <span class="tok-num">16</span>) | (b2 &lt;&lt; <span class="tok-num">8</span>) | b3;'],
          [12, '}']
        ],
        cmd: "rheniumc --check --minimal-tcb net/frame.rhn && rheniumc -O2 --emit-obj=frame.o net/frame.rhn",
        pill: ["PROVED · exit 0", "ok"],
        out: `<div class="rhn-wb-cmd">$ <strong>rheniumc --check --minimal-tcb</strong> net/frame.rhn <span style="color:#4cc38a">&rarr; exit 0</span></div>
          <div class="rhn-wb-cells"><span>Proved in bounds:</span><span class="rhn-wb-cell ok">+0</span><span class="rhn-wb-cell ok">+1</span><span class="rhn-wb-cell ok">+2</span><span class="rhn-wb-cell ok">+3</span></div>
          <div class="rhn-wb-asm"><div class="rhn-wb-asm-hdr"><span>read_be32 · x86-64 -O2</span><span style="color:#4cc38a;font-weight:700">3 insns · 6 bytes</span></div>
          <div><span class="cm">0:</span> <span class="op">mov</span>   <span class="rg">eax</span>, DWORD PTR [<span class="rg">rdi</span>+<span class="rg">rdx</span>*1] <span class="cm">; 8b 04 17</span></div>
          <div><span class="cm">3:</span> <span class="op">bswap</span> <span class="rg">eax</span>                        <span class="cm">; 0f c8</span></div>
          <div><span class="cm">5:</span> <span class="op">ret</span>                              <span class="cm">; c3</span></div></div>
          <div class="rhn-wb-abi"><strong>System V ABI:</strong> args arrive in <code>rdi</code> (ptr), <code>rsi</code> (len), <code>rdx</code> (off). <strong><code>rsi</code> is never read</strong> — same 3 instructions as unchecked C, 0 bounds checks.</div>`
      },
      wrong_spec: {
        stage: "Scope check · pkt[off + 2]",
        raw: `module net.frame;\n\npub u32 read_be32(const u8[] pkt, usize off)\nrequires pkt.len >= 4\nrequires off <= pkt.len - 4\n{\n    u32 b0 = u32(pkt[off]);\n    u32 b1 = u32(pkt[off + 1]);\n    u32 b2 = u32(pkt[off + 2]);\n    u32 b3 = u32(pkt[off + 2]); // repeats byte 2!\n    return (b0 << 24) | (b1 << 16) | (b2 << 8) | b3;\n}`,
        lines: [
          [1, '<span class="tok-kw">module</span> net.frame;'],
          [2, ''],
          [3, '<span class="tok-kw">pub</span> <span class="tok-ty">u32</span> <span class="tok-fn">read_be32</span>(<span class="tok-kw">const</span> <span class="tok-ty">u8</span>[] pkt, <span class="tok-ty">usize</span> off)'],
          [4, '<span class="tok-kw">requires</span> pkt.len &gt;= <span class="tok-num">4</span>'],
          [5, '<span class="tok-kw">requires</span> off &lt;= pkt.len - <span class="tok-num">4</span>'],
          [6, '{'],
          [7, '    <span class="tok-ty">u32</span> b0 = <span class="tok-ty">u32</span>(pkt[off]);'],
          [8, '    <span class="tok-ty">u32</span> b1 = <span class="tok-ty">u32</span>(pkt[off + <span class="tok-num">1</span>]);'],
          [9, '    <span class="tok-ty">u32</span> b2 = <span class="tok-ty">u32</span>(pkt[off + <span class="tok-num">2</span>]);'],
          [10, '    <span class="tok-ty">u32</span> b3 = <span class="tok-ty">u32</span>(pkt[off + <span class="tok-num">2</span>]); <span class="tok-cmt">// repeats byte 2!</span>', 'hl-warn'],
          [11, '    <span class="tok-kw">return</span> (b0 &lt;&lt; <span class="tok-num">24</span>) | (b1 &lt;&lt; <span class="tok-num">16</span>) | (b2 &lt;&lt; <span class="tok-num">8</span>) | b3;'],
          [12, '}']
        ],
        cmd: "rheniumc --check --minimal-tcb net/frame.rhn",
        pill: ["SAFETY PROVED · WRONG VALUE", "warn"],
        out: `<div class="rhn-wb-cmd">$ <strong>rheniumc --check --minimal-tcb</strong> net/frame.rhn <span style="color:#ffcf73">&rarr; exit 0</span></div>
          <div class="rhn-wb-cells"><span>Reads:</span><span class="rhn-wb-cell ok">+0</span><span class="rhn-wb-cell ok">+1</span><span class="rhn-wb-cell dup">+2&times;2</span><span class="rhn-wb-cell" style="opacity:0.4">+3</span></div>
          <div class="rhn-wb-warn"><strong>What this proof establishes:</strong> <code>pkt[off + 2]</code> is in bounds and overflow-free, so safety verification accepts it even though byte 2 is repeated. Functional value correctness requires an explicit <code>ensures</code> contract or unit tests.</div>`
      }
    };

    const OVERFLOW = {
      bug: {
        stage: "Before · 32-bit midpoint overflow",
        raw: `module algo.search;\n\npub u32 find_u32(const u32[] xs, u32 key)\nrequires xs.len <= 4_000_000_000\n{\n    u32 lo = 0;\n    u32 hi = u32(xs.len);\n    while (lo < hi)\n    invariant lo <= hi && usize(hi) <= xs.len\n    decreases hi - lo {\n        u32 mid = (lo + hi) / 2;\n        u32 v = xs[usize(mid)];\n        if (v == key) { return mid; }\n        if (v < key) { lo = mid + 1; } else { hi = mid; }\n    }\n    return u32(xs.len);\n}`,
        lines: [
          [1, '<span class="tok-kw">module</span> algo.search;'],
          [2, ''],
          [3, '<span class="tok-kw">pub</span> <span class="tok-ty">u32</span> <span class="tok-fn">find_u32</span>(<span class="tok-kw">const</span> <span class="tok-ty">u32</span>[] xs, <span class="tok-ty">u32</span> key)'],
          [4, '<span class="tok-kw">requires</span> xs.len &lt;= <span class="tok-num">4_000_000_000</span>'],
          [5, '{'],
          [6, '    <span class="tok-ty">u32</span> lo = <span class="tok-num">0</span>;'],
          [7, '    <span class="tok-ty">u32</span> hi = <span class="tok-ty">u32</span>(xs.len);'],
          [8, '    <span class="tok-kw">while</span> (lo &lt; hi)'],
          [9, '    <span class="tok-kw">invariant</span> lo &lt;= hi &amp;&amp; <span class="tok-ty">usize</span>(hi) &lt;= xs.len'],
          [10, '    <span class="tok-kw">decreases</span> hi - lo {'],
          [11, '        <span class="tok-ty">u32</span> mid = <span class="rhn-wb-erru">(lo + hi)</span> / <span class="tok-num">2</span>;', 'hl-err'],
          [12, '        <span class="tok-ty">u32</span> v = xs[<span class="tok-ty">usize</span>(mid)];'],
          [13, '        <span class="tok-kw">if</span> (v == key) { <span class="tok-kw">return</span> mid; }'],
          [14, '        <span class="tok-kw">if</span> (v &lt; key) { lo = mid + <span class="tok-num">1</span>; } <span class="tok-kw">else</span> { hi = mid; }'],
          [15, '    }'],
          [16, '    <span class="tok-kw">return</span> <span class="tok-ty">u32</span>(xs.len);'],
          [17, '}']
        ],
        cmd: "rheniumc --check algo/search.rhn",
        pill: ["REJECTED · exit 1", "err"],
        out: `<div class="rhn-wb-cmd">$ <strong>rheniumc --check</strong> algo/search.rhn</div>
          <div class="rhn-wb-diag"><div class="rhn-wb-diag-err">search.rhn:11:19: error[proof]: cannot establish that \`+\` does not overflow</div><div class="rhn-wb-diag-note">primary diagnostic excerpt (cascading loop-invariant errors follow) · inferred operand ranges are 0..3999999999 and 1..4000000000</div></div>
          <div class="rhn-wb-ce"><div class="rhn-wb-ce-lbl">SMT Counterexample (8 GiB u32[] Input)</div><div class="rhn-wb-ce-val">lo = 2147483648, hi = 2147483649</div><div class="rhn-wb-ce-sub"><code>lo + hi</code> exceeds <code>u32.max</code> (2<sup>32</sup>&minus;1).</div></div>`
      },
      fixed: {
        stage: "After · Overflow-free, 0 bounds checks",
        raw: `module algo.search;\n\npub u32 find_u32(const u32[] xs, u32 key)\nrequires xs.len <= 4_000_000_000\n{\n    u32 lo = 0;\n    u32 hi = u32(xs.len);\n    while (lo < hi)\n    invariant lo <= hi && usize(hi) <= xs.len\n    decreases hi - lo {\n        u32 mid = lo + (hi - lo) / 2;\n        u32 v = xs[usize(mid)];\n        if (v == key) { return mid; }\n        if (v < key) { lo = mid + 1; } else { hi = mid; }\n    }\n    return u32(xs.len);\n}`,
        lines: [
          [1, '<span class="tok-kw">module</span> algo.search;'],
          [2, ''],
          [3, '<span class="tok-kw">pub</span> <span class="tok-ty">u32</span> <span class="tok-fn">find_u32</span>(<span class="tok-kw">const</span> <span class="tok-ty">u32</span>[] xs, <span class="tok-ty">u32</span> key)'],
          [4, '<span class="tok-kw">requires</span> xs.len &lt;= <span class="tok-num">4_000_000_000</span>'],
          [5, '{'],
          [6, '    <span class="tok-ty">u32</span> lo = <span class="tok-num">0</span>;'],
          [7, '    <span class="tok-ty">u32</span> hi = <span class="tok-ty">u32</span>(xs.len);'],
          [8, '    <span class="tok-kw">while</span> (lo &lt; hi)'],
          [9, '    <span class="tok-kw">invariant</span> lo &lt;= hi &amp;&amp; <span class="tok-ty">usize</span>(hi) &lt;= xs.len', 'hl-ok'],
          [10, '    <span class="tok-kw">decreases</span> hi - lo {'],
          [11, '        <span class="tok-ty">u32</span> mid = lo + (hi - lo) / <span class="tok-num">2</span>;', 'hl-ok'],
          [12, '        <span class="tok-ty">u32</span> v = xs[<span class="tok-ty">usize</span>(mid)];'],
          [13, '        <span class="tok-kw">if</span> (v == key) { <span class="tok-kw">return</span> mid; }'],
          [14, '        <span class="tok-kw">if</span> (v &lt; key) { lo = mid + <span class="tok-num">1</span>; } <span class="tok-kw">else</span> { hi = mid; }'],
          [15, '    }'],
          [16, '    <span class="tok-kw">return</span> <span class="tok-ty">u32</span>(xs.len);'],
          [17, '}']
        ],
        cmd: "rheniumc --check algo/search.rhn && rheniumc -O2 --emit-obj=search.o algo/search.rhn",
        pill: ["PROVED · exit 0", "ok"],
        out: `<div class="rhn-wb-cmd">$ <strong>rheniumc --check</strong> algo/search.rhn <span style="color:#4cc38a">&rarr; exit 0</span></div>
          <div class="rhn-wb-asm"><div class="rhn-wb-asm-hdr"><span>find_u32 · hot loop (59 B total)</span><span style="color:#4cc38a;font-weight:700">0 bounds checks</span></div>
          <div><span class="cm">18:</span> <span class="op">mov</span> <span class="rg">eax</span>, <span class="rg">r8d</span></div>
          <div><span class="cm">1b:</span> <span class="op">sub</span> <span class="rg">eax</span>, <span class="rg">ecx</span></div>
          <div><span class="cm">1d:</span> <span class="op">shr</span> <span class="rg">eax</span>, 1</div>
          <div><span class="cm">1f:</span> <span class="op">add</span> <span class="rg">eax</span>, <span class="rg">ecx</span></div>
          <div><span class="cm">21:</span> <span class="op">mov</span> <span class="rg">r9d</span>, DWORD PTR [<span class="rg">rdi</span>+<span class="rg">rax</span>*4]</div>
          <div><span class="cm">25:</span> <span class="op">cmp</span> <span class="rg">r9d</span>, <span class="rg">edx</span></div></div>
          <div class="rhn-wb-abi"><strong>Direct indexed load:</strong> <code>xs[usize(mid)]</code> lowers straight to <code>mov r9d, [rdi+rax*4]</code> with 0 compiler-inserted bounds checks.</div>`
      }
    };

    const SECRET = {
      bug: {
        stage: "Before · Secret-dependent branch",
        raw: `module crypto.mac;\n\npub u8 ct_equal(const secret u8[] a, const secret u8[] b)\nrequires a.len == b.len\n{\n    secret u8 diff = 0;\n    for (usize i = 0; i < a.len; i++)\n    invariant i <= a.len {\n        if (a[i] != b[i]) { return 0; }\n    }\n    secret u8 eq = ct_select(diff == 0, 1, 0);\n    return declassify(eq);\n}`,
        lines: [
          [1, '<span class="tok-kw">module</span> crypto.mac;'],
          [2, ''],
          [3, '<span class="tok-kw">pub</span> <span class="tok-ty">u8</span> <span class="tok-fn">ct_equal</span>(<span class="tok-kw">const secret</span> <span class="tok-ty">u8</span>[] a, <span class="tok-kw">const secret</span> <span class="tok-ty">u8</span>[] b)'],
          [4, '<span class="tok-kw">requires</span> a.len == b.len'],
          [5, '{'],
          [6, '    <span class="tok-kw">secret</span> <span class="tok-ty">u8</span> diff = <span class="tok-num">0</span>;'],
          [7, '    <span class="tok-kw">for</span> (<span class="tok-ty">usize</span> i = <span class="tok-num">0</span>; i &lt; a.len; i++)'],
          [8, '    <span class="tok-kw">invariant</span> i &lt;= a.len {'],
          [9, '        <span class="tok-kw">if</span> (<span class="rhn-wb-erru">a[i] != b[i]</span>) { <span class="tok-kw">return</span> <span class="tok-num">0</span>; }', 'hl-err'],
          [10, '    }'],
          [11, '    <span class="tok-kw">secret</span> <span class="tok-ty">u8</span> eq = <span class="tok-fn">ct_select</span>(diff == <span class="tok-num">0</span>, <span class="tok-num">1</span>, <span class="tok-num">0</span>);'],
          [12, '    <span class="tok-kw">return</span> <span class="tok-fn">declassify</span>(eq);'],
          [13, '}']
        ],
        cmd: "rheniumc --check crypto/mac.rhn",
        pill: ["REJECTED · exit 1", "err"],
        out: `<div class="rhn-wb-cmd">$ <strong>rheniumc --check</strong> crypto/mac.rhn</div>
          <div class="rhn-wb-diag"><div class="rhn-wb-diag-err">mac.rhn:9:13: error[type]: cannot branch on \`secret\` condition in \`if\`</div><div class="rhn-wb-diag-note">= note: use constant-time \`ct_select(cond, a, b)\` or \`vselect(mask, a, b)\` instead</div></div>
          <div class="rhn-wb-ce"><div class="rhn-wb-ce-lbl">Static Non-Interference Check</div><div class="rhn-wb-ce-val">Early-exit timing leak blocked at type-check</div><div class="rhn-wb-ce-sub"><code>secret</code> forbids secret-dependent branches, indexing, division, and secret shift counts.</div></div>`
      },
      fixed: {
        stage: "After · Branchless XOR + ct_select",
        raw: `module crypto.mac;\n\npub u8 ct_equal(const secret u8[] a, const secret u8[] b)\nrequires a.len == b.len\n{\n    secret u8 diff = 0;\n    for (usize i = 0; i < a.len; i++)\n    invariant i <= a.len {\n        diff |= a[i] ^ b[i];\n    }\n    secret u8 eq = ct_select(diff == 0, 1, 0);\n    return declassify(eq);\n}`,
        lines: [
          [1, '<span class="tok-kw">module</span> crypto.mac;'],
          [2, ''],
          [3, '<span class="tok-kw">pub</span> <span class="tok-ty">u8</span> <span class="tok-fn">ct_equal</span>(<span class="tok-kw">const secret</span> <span class="tok-ty">u8</span>[] a, <span class="tok-kw">const secret</span> <span class="tok-ty">u8</span>[] b)'],
          [4, '<span class="tok-kw">requires</span> a.len == b.len'],
          [5, '{'],
          [6, '    <span class="tok-kw">secret</span> <span class="tok-ty">u8</span> diff = <span class="tok-num">0</span>;'],
          [7, '    <span class="tok-kw">for</span> (<span class="tok-ty">usize</span> i = <span class="tok-num">0</span>; i &lt; a.len; i++)'],
          [8, '    <span class="tok-kw">invariant</span> i &lt;= a.len {'],
          [9, '        diff |= a[i] ^ b[i];', 'hl-ok'],
          [10, '    }'],
          [11, '    <span class="tok-kw">secret</span> <span class="tok-ty">u8</span> eq = <span class="tok-fn">ct_select</span>(diff == <span class="tok-num">0</span>, <span class="tok-num">1</span>, <span class="tok-num">0</span>);', 'hl-ok'],
          [12, '    <span class="tok-kw">return</span> <span class="tok-fn">declassify</span>(eq);'],
          [13, '}']
        ],
        cmd: "rheniumc --check --minimal-tcb crypto/mac.rhn && rheniumc -O2 --emit-obj=mac.o crypto/mac.rhn",
        pill: ["PROVED · exit 0", "ok"],
        out: `<div class="rhn-wb-cmd">$ <strong>rheniumc --check --minimal-tcb</strong> crypto/mac.rhn <span style="color:#4cc38a">&rarr; exit 0</span></div>
          <div class="rhn-wb-asm"><div class="rhn-wb-asm-hdr"><span>ct_equal · excerpt (x86-64 -O2)</span><span style="color:#4cc38a;font-weight:700">No secret branch</span></div>
          <div><span class="cm">50:</span>  <span class="op">pxor</span> <span class="rg">xmm4</span>, <span class="rg">xmm2</span> <span class="cm">; vectorized diff</span></div>
          <div><span class="cm">54:</span>  <span class="op">por</span>  <span class="rg">xmm0</span>, <span class="rg">xmm4</span></div>
          <div><span class="cm">10f:</span> <span class="op">cmp</span>  <span class="rg">cl</span>, 0x1     <span class="cm">; branchless eq</span></div>
          <div><span class="cm">112:</span> <span class="op">sbb</span>  <span class="rg">eax</span>, <span class="rg">eax</span></div>
          <div><span class="cm">114:</span> <span class="op">and</span>  <span class="rg">al</span>, 0x1</div>
          <div><span class="cm">116:</span> <span class="op">ret</span></div></div>
          <div class="rhn-wb-abi"><strong>Scope note:</strong> Loop branches depend only on public <code>a.len</code>; LLVM machine codegen and CPU microarchitecture remain outside this type/IR check.</div>`
      }
    };

    mount.innerHTML = `<div class="rhn-wb">
      <div class="rhn-wb-tabs">
        <div class="rhn-wb-tablist" role="tablist" aria-label="Verification examples">
          <button class="rhn-wb-tab" id="rhn-wb-tab-bounds" role="tab" aria-selected="true" aria-controls="rhn-wb-panel" tabindex="0" data-wb-tab="bounds">1. Bounds &amp; Overflow</button>
          <button class="rhn-wb-tab" id="rhn-wb-tab-overflow" role="tab" aria-selected="false" aria-controls="rhn-wb-panel" tabindex="-1" data-wb-tab="overflow">2. Midpoint Overflow</button>
          <button class="rhn-wb-tab" id="rhn-wb-tab-secret" role="tab" aria-selected="false" aria-controls="rhn-wb-panel" tabindex="-1" data-wb-tab="secret">3. Constant-Time secret</button>
        </div>
        <div class="rhn-wb-controls">
          <button class="rhn-wb-btn" type="button" data-wb-play aria-pressed="true">Pause</button>
          <button class="rhn-wb-btn" type="button" data-wb-copy>Copy .rhn</button>
        </div>
      </div>
      <div class="rhn-wb-progress"><div class="rhn-wb-progress-fill" data-wb-prog></div></div>
      <div class="rhn-wb-split" id="rhn-wb-panel" role="tabpanel" aria-labelledby="rhn-wb-tab-bounds">
        <div class="rhn-wb-code">
          <div class="rhn-wb-bar"><span data-wb-file>net/frame.rhn</span><span data-wb-stage></span></div>
          <div class="rhn-wb-toggles" data-wb-toggles></div>
          <div class="rhn-wb-src" data-wb-src tabindex="0"></div>
        </div>
        <div class="rhn-wb-out">
          <div class="rhn-wb-out-bar"><span data-wb-otitle>rheniumc --check</span><span class="rhn-wb-pill err" data-wb-pill></span></div>
          <div class="rhn-wb-out-body" data-wb-out></div>
        </div>
      </div>
      <div class="rhn-wb-foot">
        <span>Reproduce: <code data-wb-cmd></code></span>
        <span>Captured output · rheniumc v0.1.0 · x86-64 LLVM</span>
      </div>
    </div>
    <p class="rhn-wb-boundary" data-wb-boundary></p>
    <div class="rhn-sr-only" aria-live="polite" data-wb-live></div>`;

    const wbEl = mount.querySelector(".rhn-wb");
    const panelEl = mount.querySelector("#rhn-wb-panel");
    const fileEl = mount.querySelector("[data-wb-file]");
    const stageEl = mount.querySelector("[data-wb-stage]");
    const togglesEl = mount.querySelector("[data-wb-toggles]");
    const srcEl = mount.querySelector("[data-wb-src]");
    const otitleEl = mount.querySelector("[data-wb-otitle]");
    const pillEl = mount.querySelector("[data-wb-pill]");
    const outEl = mount.querySelector("[data-wb-out]");
    const cmdEl = mount.querySelector("[data-wb-cmd]");
    const boundaryEl = mount.querySelector("[data-wb-boundary]");
    const liveEl = mount.querySelector("[data-wb-live]");
    const playBtn = mount.querySelector("[data-wb-play]");
    const copyBtn = mount.querySelector("[data-wb-copy]");
    const progEl = mount.querySelector("[data-wb-prog]");
    const tabs = Array.from(mount.querySelectorAll("[data-wb-tab]"));

    let activeTab = "bounds";
    let renderedToggleTab = "";
    let boundsGuard = "bad";
    let boundsIdx = 3;
    let overflowKey = "bug";
    let secretKey = "bug";
    let rawSource = "";

    const LOOP_MS = 15000;
    const STEPS = [
      { at: 0, guard: "bad", idx: 3 },
      { at: 4500, guard: "good", idx: 4 },
      { at: 9000, guard: "good", idx: 3 },
    ];
    let playing = !window.matchMedia("(prefers-reduced-motion: reduce)").matches;
    let hovered = false;
    let focused = false;
    let offscreen = false;
    let elapsed = 0;
    let lastTick = performance.now();
    let rafId = null;
    let copyTimer = null;

    if (!playing) {
      boundsGuard = "good";
      boundsIdx = 3;
      playBtn.setAttribute("aria-pressed", "false");
      playBtn.textContent = "Play";
    }

    function stopAutoplay() {
      if (!playing) return;
      playing = false;
      playBtn.setAttribute("aria-pressed", "false");
      playBtn.textContent = "Play";
      progEl.style.width = "0%";
      if (rafId !== null) {
        cancelAnimationFrame(rafId);
        rafId = null;
      }
    }

    function currentState() {
      if (activeTab === "bounds") {
        if (boundsIdx === 2 && boundsGuard === "good") return BOUNDS.wrong_spec;
        if (boundsGuard === "bad" && boundsIdx === 4) return BOUNDS.guard_and_oob;
        if (boundsGuard === "bad") return BOUNDS.guard_only;
        if (boundsIdx === 4) return BOUNDS.oob_only;
        return BOUNDS.proved;
      }
      if (activeTab === "overflow") return OVERFLOW[overflowKey];
      return SECRET[secretKey];
    }

    function ensureToggleDOM() {
      if (renderedToggleTab === activeTab) return;
      renderedToggleTab = activeTab;
      if (activeTab === "bounds") {
        togglesEl.innerHTML = `<span class="rhn-wb-tlbl">Guard:</span>
          <button class="rhn-wb-btn" type="button" data-act="gb" aria-pressed="false">off + 4 &lt;= pkt.len</button>
          <button class="rhn-wb-btn" type="button" data-act="gg" aria-pressed="false">off &lt;= pkt.len - 4</button>
          <span class="rhn-wb-tlbl" style="margin-left:4px">4th read:</span>
          <button class="rhn-wb-btn" type="button" data-act="i4" aria-pressed="false">off + 4</button>
          <button class="rhn-wb-btn" type="button" data-act="i3" aria-pressed="false">off + 3</button>
          <button class="rhn-wb-btn" type="button" data-act="i2" aria-pressed="false">off + 2 (scope)</button>`;
      } else if (activeTab === "overflow") {
        togglesEl.innerHTML = `<span class="rhn-wb-tlbl">Midpoint:</span>
          <button class="rhn-wb-btn" type="button" data-act="ob" aria-pressed="false">(lo + hi) / 2</button>
          <button class="rhn-wb-btn" type="button" data-act="of" aria-pressed="false">lo + (hi - lo) / 2</button>`;
      } else {
        togglesEl.innerHTML = `<span class="rhn-wb-tlbl">Compare:</span>
          <button class="rhn-wb-btn" type="button" data-act="sb" aria-pressed="false">if (a[i] != b[i])</button>
          <button class="rhn-wb-btn" type="button" data-act="sf" aria-pressed="false">diff |= a[i] ^ b[i]</button>`;
      }
    }

    function syncToggleStates() {
      const states = {
        gb: [boundsGuard === "bad", true],
        gg: [boundsGuard === "good", false],
        i4: [boundsIdx === 4, true],
        i3: [boundsIdx === 3, false],
        i2: [boundsIdx === 2, false],
        ob: [overflowKey === "bug", true],
        of: [overflowKey === "fixed", false],
        sb: [secretKey === "bug", true],
        sf: [secretKey === "fixed", false],
      };
      for (const btn of togglesEl.querySelectorAll("button[data-act]")) {
        const entry = states[btn.dataset.act];
        if (!entry) continue;
        const [isActive, isErr] = entry;
        btn.classList.toggle("active", isActive);
        btn.classList.toggle("err-opt", isActive && isErr);
        btn.setAttribute("aria-pressed", String(isActive));
      }
    }

    function render(announce) {
      tabs.forEach(t => {
        const sel = t.dataset.wbTab === activeTab;
        t.setAttribute("aria-selected", String(sel));
        t.setAttribute("tabindex", sel ? "0" : "-1");
      });
      panelEl.setAttribute("aria-labelledby", "rhn-wb-tab-" + activeTab);
      const st = currentState();
      fileEl.textContent =
        activeTab === "bounds" ? "net/frame.rhn" :
        activeTab === "overflow" ? "algo/search.rhn" : "crypto/mac.rhn";
      ensureToggleDOM();
      syncToggleStates();
      stageEl.textContent = st.stage;
      otitleEl.textContent = st.pill[1] === "ok" ? "rheniumc -O2 · x86-64" : "rheniumc --check";
      pillEl.textContent = st.pill[0];
      pillEl.className = "rhn-wb-pill " + st.pill[1];
      cmdEl.textContent = st.cmd;
      boundaryEl.innerHTML = BOUNDARIES[activeTab];
      rawSource = st.raw;
      srcEl.innerHTML = st.lines.map(([n, h, c]) =>
        `<div class="rhn-wb-line ${c || ""}"><span class="rhn-wb-ln">${n}</span><span class="rhn-wb-txt">${h}</span></div>`
      ).join("");
      outEl.innerHTML = st.out;
      if (announce) {
        liveEl.textContent = st.stage + " — " + st.pill[0];
      }
    }

    function selectTab(tabName, focusTab) {
      stopAutoplay();
      activeTab = tabName;
      render(true);
      if (focusTab) {
        const target = tabs.find(t => t.dataset.wbTab === tabName);
        if (target) target.focus();
      }
    }

    tabs.forEach((t, idx) => {
      t.addEventListener("click", () => selectTab(t.dataset.wbTab, false));
      t.addEventListener("keydown", ev => {
        if (ev.key === "ArrowRight") {
          ev.preventDefault();
          selectTab(tabs[(idx + 1) % tabs.length].dataset.wbTab, true);
        } else if (ev.key === "ArrowLeft") {
          ev.preventDefault();
          selectTab(tabs[(idx - 1 + tabs.length) % tabs.length].dataset.wbTab, true);
        } else if (ev.key === "Home") {
          ev.preventDefault();
          selectTab(tabs[0].dataset.wbTab, true);
        } else if (ev.key === "End") {
          ev.preventDefault();
          selectTab(tabs[tabs.length - 1].dataset.wbTab, true);
        }
      });
    });

    togglesEl.addEventListener("click", ev => {
      const b = ev.target.closest("button[data-act]");
      if (!b) return;
      stopAutoplay();
      const a = b.dataset.act;
      if (a === "gb") { boundsGuard = "bad"; if (boundsIdx === 2) boundsIdx = 3; }
      else if (a === "gg") boundsGuard = "good";
      else if (a === "i4") boundsIdx = 4;
      else if (a === "i3") boundsIdx = 3;
      else if (a === "i2") { boundsGuard = "good"; boundsIdx = 2; }
      else if (a === "ob") overflowKey = "bug";
      else if (a === "of") overflowKey = "fixed";
      else if (a === "sb") secretKey = "bug";
      else if (a === "sf") secretKey = "fixed";
      render(true);
    });

    playBtn.addEventListener("click", () => {
      if (playing) {
        stopAutoplay();
        liveEl.textContent = "Autoplay paused.";
      } else {
        activeTab = "bounds";
        boundsGuard = STEPS[0].guard;
        boundsIdx = STEPS[0].idx;
        playing = true;
        elapsed = 0;
        lastTick = performance.now();
        playBtn.setAttribute("aria-pressed", "true");
        playBtn.textContent = "Pause";
        render(true);
        tick();
      }
    });

    copyBtn.addEventListener("click", async () => {
      clearTimeout(copyTimer);
      let ok = false;
      if (navigator.clipboard && navigator.clipboard.writeText) {
        try {
          await navigator.clipboard.writeText(rawSource);
          ok = true;
        } catch {}
      }
      if (!ok) {
        try {
          const ta = document.createElement("textarea");
          ta.value = rawSource;
          ta.setAttribute("readonly", "");
          ta.style.position = "fixed";
          ta.style.opacity = "0";
          document.body.appendChild(ta);
          ta.select();
          ok = document.execCommand("copy");
          document.body.removeChild(ta);
        } catch {}
      }
      copyBtn.textContent = ok ? "Copied!" : "Copy failed";
      copyTimer = setTimeout(() => { copyBtn.textContent = "Copy .rhn"; }, 1400);
    });

    wbEl.addEventListener("pointerenter", () => { hovered = true; });
    wbEl.addEventListener("pointerleave", () => { hovered = false; lastTick = performance.now(); });
    wbEl.addEventListener("focusin", () => { focused = true; });
    wbEl.addEventListener("focusout", ev => {
      if (!wbEl.contains(ev.relatedTarget)) {
        focused = false;
        lastTick = performance.now();
      }
    });

    if ("IntersectionObserver" in window) {
      const io = new IntersectionObserver(entries => {
        const vis = entries.some(e => e.isIntersecting);
        offscreen = !vis;
        if (vis) lastTick = performance.now();
      }, { threshold: 0.05 });
      io.observe(wbEl);
    }

    function tick() {
      if (!playing) return;
      const now = performance.now();
      if (!hovered && !focused && !offscreen) {
        elapsed = (elapsed + (now - lastTick)) % LOOP_MS;
      }
      lastTick = now;
      progEl.style.width = ((elapsed / LOOP_MS) * 100).toFixed(2) + "%";
      let want = STEPS[0];
      for (const s of STEPS) if (elapsed >= s.at) want = s;
      if (activeTab === "bounds" && (boundsGuard !== want.guard || boundsIdx !== want.idx)) {
        boundsGuard = want.guard;
        boundsIdx = want.idx;
        render(false);
      }
      rafId = requestAnimationFrame(tick);
    }

    render(false);
    if (playing) tick();
  }

  initTheme();
  initSidebarAndDrawer();
  initSearch();
  initCopy();
  initMath();
  initScrollSpy();
  initSymbolHovers();
  initHeroWorkbench();
})();
