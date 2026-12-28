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

  initTheme();
  initSidebarAndDrawer();
  initSearch();
  initCopy();
  initMath();
  initScrollSpy();
})();
