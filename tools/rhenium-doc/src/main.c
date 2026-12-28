/* Thin portable C11 I/O driver for `rhenium-doc`.
 * All Markdown parsing, KaTeX math preservation, Rhenium syntax highlighting,
 * builtins catalog parsing, BuiltinsCatalog.inc generation, RHNDOC1 API rendering,
 * HTML/JSON escaping, and doctest extraction execute inside the 6 proved zero-unsafe
 * Rhenium modules (`rdoc.buf`, `rdoc.highlight`, `rdoc.markdown`, `rdoc.builtins`,
 * `rdoc.extract`, `rdoc.site`).
 */
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

/* Auto-generated Rhenium C ABI header from `rheniumc --emit-header=doc_site.h` */
#include "doc_site.h"

static int mkdir_p(const char* path) {
    char tmp[2048];
    size_t len = strlen(path);
    if (len == 0 || len >= sizeof(tmp)) return -1;
    memcpy(tmp, path, len + 1);
    for (size_t i = 1; i < len; ++i) {
        if (tmp[i] == '/') {
            tmp[i] = '\0';
            if (mkdir(tmp, 0755) != 0 && errno != EEXIST) return -1;
            tmp[i] = '/';
        }
    }
    if (mkdir(tmp, 0755) != 0 && errno != EEXIST) return -1;
    return 0;
}

static int ensure_parent_dir(const char* file_path) {
    const char* slash = strrchr(file_path, '/');
    if (!slash || slash == file_path) return 0;
    char dir[2048];
    size_t n = (size_t)(slash - file_path);
    if (n >= sizeof(dir)) return -1;
    memcpy(dir, file_path, n);
    dir[n] = '\0';
    return mkdir_p(dir);
}

static uint8_t* read_file_all(const char* path, size_t* out_len) {
    FILE* f = fopen(path, "rb");
    if (!f) {
        fprintf(stderr, "rhenium-doc: cannot open `%s`: %s\n", path, strerror(errno));
        return NULL;
    }
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return NULL; }
    long sz = ftell(f);
    if (sz < 0) { fclose(f); return NULL; }
    rewind(f);
    uint8_t* buf = (uint8_t*)malloc((size_t)sz + 1);
    if (!buf) { fclose(f); return NULL; }
    if (sz > 0 && fread(buf, 1, (size_t)sz, f) != (size_t)sz) {
        free(buf);
        fclose(f);
        return NULL;
    }
    buf[sz] = 0;
    fclose(f);
    *out_len = (size_t)sz;
    return buf;
}

static int write_file_all(const char* path, const uint8_t* data, size_t len) {
    if (ensure_parent_dir(path) != 0) {
        fprintf(stderr, "rhenium-doc: cannot create parent dir for `%s`\n", path);
        return -1;
    }
    FILE* f = fopen(path, "wb");
    if (!f) {
        fprintf(stderr, "rhenium-doc: cannot write `%s`: %s\n", path, strerror(errno));
        return -1;
    }
    if (len > 0 && fwrite(data, 1, len, f) != len) {
        fclose(f);
        return -1;
    }
    if (fclose(f) != 0) return -1;
    return 0;
}

static int copy_file(const char* src, const char* dst) {
    size_t len = 0;
    uint8_t* buf = read_file_all(src, &len);
    if (!buf) return -1;
    int rc = write_file_all(dst, buf, len);
    free(buf);
    return rc;
}

typedef struct {
    char*  data;
    size_t len;
    size_t cap;
} StrBuf;

static void sb_init(StrBuf* sb, size_t cap) {
    sb->data = (char*)malloc(cap > 0 ? cap : 256);
    sb->len  = 0;
    sb->cap  = sb->data ? (cap > 0 ? cap : 256) : 0;
}

static void sb_append(StrBuf* sb, const char* s, size_t n) {
    if (n == 0) return;
    if (sb->len + n + 1 > sb->cap) {
        size_t ncap = sb->cap ? sb->cap * 2 : 1024;
        while (ncap < sb->len + n + 1) ncap *= 2;
        char* p = (char*)realloc(sb->data, ncap);
        if (!p) { fprintf(stderr, "rhenium-doc: out of memory\n"); exit(1); }
        sb->data = p;
        sb->cap  = ncap;
    }
    memcpy(sb->data + sb->len, s, n);
    sb->len += n;
    sb->data[sb->len] = '\0';
}

static void sb_puts(StrBuf* sb, const char* s) {
    sb_append(sb, s, strlen(s));
}

static void sb_free(StrBuf* sb) {
    free(sb->data);
    sb->data = NULL;
    sb->len = sb->cap = 0;
}

static void sb_put_html_esc(StrBuf* sb, const char* s) {
    for (const char* p = s; *p; ++p) {
        if (*p == '&') sb_puts(sb, "&amp;");
        else if (*p == '<') sb_puts(sb, "&lt;");
        else if (*p == '>') sb_puts(sb, "&gt;");
        else if (*p == '"') sb_puts(sb, "&quot;");
        else sb_append(sb, p, 1);
    }
}

typedef struct {
    char section[64];
    char slug[256];
    char title[256];
    char input_spec[512];
    char kind[32];
    char excerpt[512];
} PageEntry;

static int valid_slug(const char* slug) {
    if (!slug || slug[0] == '\0' || slug[0] == '/') return 0;
    size_t len = strlen(slug);
    if (slug[len - 1] == '/') return 0;
    int depth = 0;
    for (size_t i = 0; i < len; ++i) {
        char c = slug[i];
        int ok = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
                 (c >= '0' && c <= '9') || c == '-' || c == '_' || c == '/';
        if (!ok) return 0;
        if (c == '/' && i > 0 && slug[i - 1] == '/') return 0;
        if (c == '/') ++depth;
    }
    return depth <= 16;
}

static int parse_manifest(const char* text, PageEntry* out, int max_pages) {
    int count = 0;
    int lineno = 0;
    const char* p = text;
    while (*p) {
        ++lineno;
        const char* nl = strchr(p, '\n');
        size_t raw_len = nl ? (size_t)(nl - p) : strlen(p);
        size_t len = raw_len;
        while (len > 0 && (p[len - 1] == '\r' || p[len - 1] == ' ')) --len;
        if (len > 0 && p[0] != '#') {
            if (count >= max_pages) {
                fprintf(stderr, "rhenium-doc: manifest line %d exceeds %d page limit\n", lineno, max_pages);
                return -1;
            }
            char line[1600];
            if (len >= sizeof(line)) {
                fprintf(stderr, "rhenium-doc: manifest line %d exceeds %zu-byte line limit\n", lineno, sizeof(line) - 1);
                return -1;
            }
            memcpy(line, p, len);
            line[len] = '\0';
            char* fields[6] = {0};
            int nf = 0;
            char* cur = line;
            while (nf < 6) {
                fields[nf++] = cur;
                char* tab = strchr(cur, '\t');
                if (!tab) break;
                *tab = '\0';
                cur = tab + 1;
            }
            if (nf < 5) {
                fprintf(stderr, "rhenium-doc: manifest line %d has %d fields (need >= 5)\n", lineno, nf);
                return -1;
            }
            if (!valid_slug(fields[1])) {
                fprintf(stderr, "rhenium-doc: manifest line %d has invalid slug `%s`\n", lineno, fields[1]);
                return -1;
            }
            PageEntry* e = &out[count++];
            if (strlen(fields[0]) >= sizeof(e->section) ||
                strlen(fields[1]) >= sizeof(e->slug) ||
                strlen(fields[2]) >= sizeof(e->title) ||
                strlen(fields[3]) >= sizeof(e->input_spec) ||
                strlen(fields[4]) >= sizeof(e->kind) ||
                (nf >= 6 && strlen(fields[5]) >= sizeof(e->excerpt))) {
                fprintf(stderr, "rhenium-doc: manifest line %d has oversized field\n", lineno);
                return -1;
            }
            snprintf(e->section, sizeof(e->section), "%s", fields[0]);
            snprintf(e->slug, sizeof(e->slug), "%s", fields[1]);
            snprintf(e->title, sizeof(e->title), "%s", fields[2]);
            snprintf(e->input_spec, sizeof(e->input_spec), "%s", fields[3]);
            snprintf(e->kind, sizeof(e->kind), "%s", fields[4]);
            snprintf(e->excerpt, sizeof(e->excerpt), "%s", nf >= 6 ? fields[5] : "");
        }
        p = nl ? nl + 1 : p + raw_len;
    }
    return count;
}

static void root_prefix_for_slug(const char* slug, char* out, size_t out_sz) {
    int depth = 0;
    for (const char* p = slug; *p; ++p)
        if (*p == '/') ++depth;
    if (depth == 0) {
        snprintf(out, out_sz, "./");
        return;
    }
    out[0] = '\0';
    for (int i = 0; i < depth; ++i) {
        strncat(out, "../", out_sz - strlen(out) - 1);
    }
}

static const char* top_tab_for_section(const char* sec) {
    if (strcmp(sec, "Get Started") == 0) return "Get Started";
    if (strcmp(sec, "Tutorials") == 0)   return "Tutorials";
    if (strcmp(sec, "Concepts") == 0)    return "Concepts";
    return "Reference";
}

static void build_sidebar_html(
    StrBuf* sb,
    const PageEntry* pages,
    int npages,
    int active_idx,
    const char* root
) {
    static const char* kSections[] = {
        "Get Started", "Tutorials", "Concepts", "Builtins Reference", "API Reference"
    };
    for (size_t s = 0; s < sizeof(kSections) / sizeof(kSections[0]); ++s) {
        int any = 0, has_active = 0;
        for (int i = 0; i < npages; ++i) {
            if (strcmp(pages[i].section, kSections[s]) == 0) {
                any = 1;
                if (i == active_idx) has_active = 1;
            }
        }
        if (!any) continue;
        sb_puts(sb, "<details data-section=\"");
        sb_put_html_esc(sb, kSections[s]);
        sb_puts(sb, "\"");
        if (has_active || s < 3) sb_puts(sb, " open");
        sb_puts(sb, "><summary>");
        sb_put_html_esc(sb, kSections[s]);
        sb_puts(sb, "</summary><ul class=\"rhn-nav-list\">\n");
        for (int i = 0; i < npages; ++i) {
            if (strcmp(pages[i].section, kSections[s]) != 0) continue;
            sb_puts(sb, "<li><a href=\"");
            sb_puts(sb, root);
            sb_puts(sb, pages[i].slug);
            sb_puts(sb, ".html\"");
            if (i == active_idx) sb_puts(sb, " aria-current=\"page\"");
            sb_puts(sb, ">");
            sb_put_html_esc(sb, pages[i].title);
            sb_puts(sb, "</a></li>\n");
        }
        sb_puts(sb, "</ul></details>\n");
    }
}

static void emit_full_html_page(
    StrBuf* out,
    const PageEntry* pages,
    int npages,
    int idx,
    const uint8_t* body_html,
    size_t body_len,
    const uint8_t* toc_html,
    size_t toc_len,
    int has_math
) {
    char root[128];
    root_prefix_for_slug(pages[idx].slug, root, sizeof(root));
    const char* active_tab = top_tab_for_section(pages[idx].section);

    sb_puts(out, "<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n");
    sb_puts(out, "<meta name=\"viewport\" content=\"width=device-width,initial-scale=1\">\n");
    sb_puts(out, "<meta name=\"rhn-root\" content=\"");
    sb_puts(out, root);
    sb_puts(out, "\">\n<title>");
    sb_put_html_esc(out, pages[idx].title);
    sb_puts(out, " — Rhenium Documentation</title>\n");
    sb_puts(out, "<script>try{if(localStorage.getItem(\"rhn.theme\")===\"dark\")document.documentElement.dataset.theme=\"dark\";}catch{}</script>\n");
    sb_puts(out, "<link rel=\"stylesheet\" href=\"");
    sb_puts(out, root);
    sb_puts(out, "assets/rhenium-docs.css\">\n");
    if (has_math) {
        sb_puts(out, "<link rel=\"stylesheet\" href=\"");
        sb_puts(out, root);
        sb_puts(out, "assets/katex/katex.min.css\">\n<script defer src=\"");
        sb_puts(out, root);
        sb_puts(out, "assets/katex/katex.min.js\"></script>\n");
    }
    sb_puts(out, "<script defer src=\"");
    sb_puts(out, root);
    sb_puts(out, "assets/rhenium-docs.js\"></script>\n</head>\n<body>\n");
    sb_puts(out, "<a class=\"rhn-skip\" href=\"#main-content\">Skip to content</a>\n");

    /* Sticky 56px Top Navbar */
    sb_puts(out, "<header class=\"rhn-navbar\"><div class=\"rhn-nav-inner\">\n");
    sb_puts(out, "<button class=\"rhn-menu-btn\" type=\"button\" data-drawer-open aria-label=\"Open navigation\" aria-expanded=\"false\">");
    sb_puts(out, "<svg width=\"20\" height=\"20\" viewBox=\"0 0 24 24\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" aria-hidden=\"true\"><path d=\"M3 6h18M3 12h18M3 18h18\"/></svg></button>\n");
    sb_puts(out, "<a class=\"rhn-brand\" href=\"");
    sb_puts(out, root);
    sb_puts(out, "index.html\"><span class=\"rhn-brand-mark\">Re</span>Rhenium</a>\n");
    sb_puts(out, "<span class=\"rhn-version\">0.1</span>\n");

    sb_puts(out, "<nav class=\"rhn-tabs\" aria-label=\"Primary\">\n");
    struct { const char* label; const char* href; } tabs[] = {
        {"Get Started", "getting-started/installation.html"},
        {"Tutorials",   "tutorials/01-exact-types-and-contracts.html"},
        {"Concepts",    "concepts/01-prover-and-obligations.html"},
        {"Reference",   "reference/builtins-scalar.html"},
    };
    for (size_t t = 0; t < 4; ++t) {
        sb_puts(out, "<a href=\"");
        sb_puts(out, root);
        sb_puts(out, tabs[t].href);
        sb_puts(out, "\"");
        if (strcmp(active_tab, tabs[t].label) == 0 && idx != 0) sb_puts(out, " aria-current=\"true\"");
        sb_puts(out, ">");
        sb_puts(out, tabs[t].label);
        sb_puts(out, "</a>\n");
    }
    sb_puts(out, "</nav>\n<div class=\"rhn-nav-spacer\"></div>\n");
    sb_puts(out, "<button class=\"rhn-search-trigger\" type=\"button\" data-search-open aria-label=\"Search documentation\">");
    sb_puts(out, "<svg width=\"16\" height=\"16\" viewBox=\"0 0 24 24\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" aria-hidden=\"true\"><circle cx=\"11\" cy=\"11\" r=\"7\"/><path d=\"M20 20l-3.5-3.5\"/></svg>");
    sb_puts(out, "<span class=\"rhn-search-label\">Search docs</span><kbd>Ctrl K</kbd></button>\n");
    sb_puts(out, "<button class=\"rhn-icon-btn\" type=\"button\" data-theme-toggle aria-pressed=\"false\" aria-label=\"Switch to dark mode\">");
    sb_puts(out, "<svg class=\"rhn-icon-moon\" width=\"18\" height=\"18\" viewBox=\"0 0 24 24\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" aria-hidden=\"true\"><path d=\"M21 12.79A9 9 0 1 1 11.21 3 7 7 0 0 0 21 12.79z\"/></svg>");
    sb_puts(out, "<svg class=\"rhn-icon-sun\" width=\"18\" height=\"18\" viewBox=\"0 0 24 24\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"2\" aria-hidden=\"true\"><circle cx=\"12\" cy=\"12\" r=\"4\"/><path d=\"M12 2v2M12 20v2M4.93 4.93l1.41 1.41M17.66 17.66l1.41 1.41M2 12h2M20 12h2M4.93 19.07l1.41-1.41M17.66 6.34l1.41-1.41\"/></svg></button>\n");
    sb_puts(out, "<a class=\"rhn-icon-btn\" href=\"https://github.com/rhenium-lang/rhenium\" aria-label=\"Rhenium on GitHub\" rel=\"noopener\">");
    sb_puts(out, "<svg width=\"18\" height=\"18\" viewBox=\"0 0 24 24\" fill=\"currentColor\" aria-hidden=\"true\"><path d=\"M12 .5C5.65.5.5 5.65.5 12c0 5.08 3.29 9.39 7.86 10.91.57.1.78-.25.78-.55v-1.95c-3.2.7-3.87-1.54-3.87-1.54-.52-1.33-1.28-1.69-1.28-1.69-1.05-.72.08-.7.08-.7 1.16.08 1.77 1.19 1.77 1.19 1.03 1.77 2.7 1.26 3.36.96.1-.75.4-1.26.73-1.55-2.55-.29-5.23-1.28-5.23-5.68 0-1.25.45-2.28 1.19-3.08-.12-.29-.52-1.46.11-3.05 0 0 .97-.31 3.17 1.18a11 11 0 0 1 5.78 0c2.2-1.49 3.17-1.18 3.17-1.18.63 1.59.23 2.76.11 3.05.74.8 1.19 1.83 1.19 3.08 0 4.41-2.69 5.39-5.25 5.67.41.36.78 1.06.78 2.13v3.16c0 .31.21.66.79.55A11.51 11.51 0 0 0 23.5 12C23.5 5.65 18.35.5 12 .5z\"/></svg></a>\n");
    sb_puts(out, "</div></header>\n");

    /* 3-Column Shell */
    sb_puts(out, "<div class=\"rhn-layout\">\n");
    sb_puts(out, "<nav class=\"rhn-sidebar\" aria-label=\"Documentation sections\">\n");
    build_sidebar_html(out, pages, npages, idx, root);
    sb_puts(out, "</nav>\n");

    sb_puts(out, "<main class=\"rhn-main\" id=\"main-content\">\n");
    if (idx != 0) {
        sb_puts(out, "<nav class=\"rhn-breadcrumbs\" aria-label=\"Breadcrumb\"><ol>");
        sb_puts(out, "<li><a href=\"");
        sb_puts(out, root);
        sb_puts(out, "index.html\">Home</a></li><li>");
        sb_put_html_esc(out, pages[idx].section);
        sb_puts(out, "</li><li aria-current=\"page\">");
        sb_put_html_esc(out, pages[idx].title);
        sb_puts(out, "</li></ol></nav>\n");
    }

    if (toc_len > 28) {
        sb_puts(out, "<details class=\"rhn-inline-toc\"><summary>On this page</summary>");
        sb_append(out, (const char*)toc_html, toc_len);
        sb_puts(out, "</details>\n");
    }

    sb_puts(out, "<article class=\"rhn-article\">\n");
    sb_append(out, (const char*)body_html, body_len);
    sb_puts(out, "</article>\n");

    /* Prev / Next */
    sb_puts(out, "<nav class=\"rhn-prev-next\" aria-label=\"Pagination\">\n");
    if (idx > 0) {
        sb_puts(out, "<a rel=\"prev\" href=\"");
        sb_puts(out, root);
        sb_puts(out, pages[idx - 1].slug);
        sb_puts(out, ".html\"><span class=\"rhn-pn-dir\">Previous</span><span class=\"rhn-pn-title\">");
        sb_put_html_esc(out, pages[idx - 1].title);
        sb_puts(out, "</span></a>\n");
    }
    if (idx + 1 < npages) {
        sb_puts(out, "<a rel=\"next\" href=\"");
        sb_puts(out, root);
        sb_puts(out, pages[idx + 1].slug);
        sb_puts(out, ".html\"><span class=\"rhn-pn-dir\">Next</span><span class=\"rhn-pn-title\">");
        sb_put_html_esc(out, pages[idx + 1].title);
        sb_puts(out, "</span></a>\n");
    }
    sb_puts(out, "</nav>\n");

    sb_puts(out, "<footer class=\"rhn-footer\"><span>Built by <code>rhenium-doc</code> (verified Rhenium, zero <code>unsafe</code>).</span>");
    sb_puts(out, "<span><a href=\"");
    sb_puts(out, root);
    sb_puts(out, "llms.txt\">llms.txt</a> · <a href=\"");
    sb_puts(out, root);
    sb_puts(out, "llms-full.txt\">llms-full.txt</a></span></footer>\n");
    sb_puts(out, "</main>\n");

    sb_puts(out, "<aside class=\"rhn-toc\" aria-label=\"On this page\">\n");
    sb_puts(out, "<div class=\"rhn-toc-title\">On this page</div>\n");
    sb_append(out, (const char*)toc_html, toc_len);
    sb_puts(out, "</aside>\n</div>\n");

    /* Ctrl+K Search Modal */
    sb_puts(out, "<dialog class=\"rhn-search-dialog\" aria-label=\"Search documentation\">\n");
    sb_puts(out, "<div class=\"rhn-search-head\"><input class=\"rhn-search-input\" type=\"search\" aria-label=\"Search documentation\" role=\"combobox\" aria-expanded=\"true\" aria-controls=\"rhn-search-list\" placeholder=\"Search builtins, tutorials, contracts...\" autocomplete=\"off\">");
    sb_puts(out, "<button class=\"rhn-copy\" type=\"button\" data-search-close>Esc</button></div>\n");
    sb_puts(out, "<ul class=\"rhn-search-results\" id=\"rhn-search-list\" role=\"listbox\"></ul>\n");
    sb_puts(out, "<div class=\"rhn-search-status\" aria-live=\"polite\"></div>\n</dialog>\n");

    /* Mobile Navigation Drawer */
    sb_puts(out, "<dialog class=\"rhn-drawer\" aria-label=\"Navigation\">\n");
    sb_puts(out, "<div class=\"rhn-drawer-head\"><strong>Rhenium Docs</strong><button class=\"rhn-copy\" type=\"button\" data-drawer-close>Close</button></div>\n");
    sb_puts(out, "<div class=\"rhn-drawer-tabs\">");
    for (size_t t = 0; t < 4; ++t) {
        sb_puts(out, "<a href=\"");
        sb_puts(out, root);
        sb_puts(out, tabs[t].href);
        sb_puts(out, "\">");
        sb_puts(out, tabs[t].label);
        sb_puts(out, "</a>");
    }
    sb_puts(out, "</div><div data-drawer-nav></div></dialog>\n");
    sb_puts(out, "</body>\n</html>\n");
}

static int copy_katex_assets(const char* theme_dir, const char* site_dir) {
    static const char* kFonts[] = {
        "KaTeX_AMS-Regular.woff2",
        "KaTeX_Caligraphic-Bold.woff2",
        "KaTeX_Caligraphic-Regular.woff2",
        "KaTeX_Fraktur-Bold.woff2",
        "KaTeX_Fraktur-Regular.woff2",
        "KaTeX_Main-Bold.woff2",
        "KaTeX_Main-BoldItalic.woff2",
        "KaTeX_Main-Italic.woff2",
        "KaTeX_Main-Regular.woff2",
        "KaTeX_Math-BoldItalic.woff2",
        "KaTeX_Math-Italic.woff2",
        "KaTeX_SansSerif-Bold.woff2",
        "KaTeX_SansSerif-Italic.woff2",
        "KaTeX_SansSerif-Regular.woff2",
        "KaTeX_Script-Regular.woff2",
        "KaTeX_Size1-Regular.woff2",
        "KaTeX_Size2-Regular.woff2",
        "KaTeX_Size3-Regular.woff2",
        "KaTeX_Size4-Regular.woff2",
        "KaTeX_Typewriter-Regular.woff2",
    };
    char src[2048], dst[2048];
    snprintf(src, sizeof(src), "%s/katex/katex.min.css", theme_dir);
    snprintf(dst, sizeof(dst), "%s/assets/katex/katex.min.css", site_dir);
    if (copy_file(src, dst) != 0) return -1;
    snprintf(src, sizeof(src), "%s/katex/katex.min.js", theme_dir);
    snprintf(dst, sizeof(dst), "%s/assets/katex/katex.min.js", site_dir);
    if (copy_file(src, dst) != 0) return -1;
    for (size_t i = 0; i < sizeof(kFonts) / sizeof(kFonts[0]); ++i) {
        snprintf(src, sizeof(src), "%s/katex/fonts/%s", theme_dir, kFonts[i]);
        snprintf(dst, sizeof(dst), "%s/assets/katex/fonts/%s", site_dir, kFonts[i]);
        if (copy_file(src, dst) != 0) return -1;
    }
    return 0;
}

int main(int argc, char** argv) {
    if (argc == 4 && strcmp(argv[1], "--emit-builtins-inc") == 0) {
        size_t def_len = 0;
        uint8_t* def_buf = read_file_all(argv[2], &def_len);
        if (!def_buf) return 1;
        size_t cap = 512 * 1024;
        uint8_t* out_buf = (uint8_t*)malloc(cap);
        if (!out_buf) { free(def_buf); return 1; }
        int64_t written = rhn_doc_emit_builtins_inc(def_buf, def_len, out_buf, cap);
        if (written < 0) {
            fprintf(stderr, "rhenium-doc: emit_builtins_inc failed (%lld)\n", (long long)written);
            free(def_buf);
            free(out_buf);
            return 1;
        }
        int rc = write_file_all(argv[3], out_buf, (size_t)written);
        free(def_buf);
        free(out_buf);
        return rc == 0 ? 0 : 1;
    }

    const char* docs_dir     = NULL;
    const char* builtins_def = NULL;
    const char* theme_dir    = NULL;
    const char* out_site     = NULL;
    const char* out_agent    = NULL;
    const char* out_doctests = NULL;
    const char* doc_ir_dir   = NULL;

    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--build-site") == 0) continue;
        else if (strcmp(argv[i], "--docs-dir") == 0 && i + 1 < argc) docs_dir = argv[++i];
        else if (strcmp(argv[i], "--builtins") == 0 && i + 1 < argc) builtins_def = argv[++i];
        else if (strcmp(argv[i], "--theme") == 0 && i + 1 < argc) theme_dir = argv[++i];
        else if (strcmp(argv[i], "--out-site") == 0 && i + 1 < argc) out_site = argv[++i];
        else if (strcmp(argv[i], "--out-agent") == 0 && i + 1 < argc) out_agent = argv[++i];
        else if (strcmp(argv[i], "--out-doctests") == 0 && i + 1 < argc) out_doctests = argv[++i];
        else if (strcmp(argv[i], "--doc-ir-dir") == 0 && i + 1 < argc) doc_ir_dir = argv[++i];
        else {
            fprintf(stderr, "Usage:\n"
                            "  rhenium-doc --emit-builtins-inc <builtins.def> <out.inc>\n"
                            "  rhenium-doc --build-site --docs-dir DIR --builtins DEF --theme DIR\n"
                            "              --out-site DIR --out-agent DIR --out-doctests JSONL [--doc-ir-dir DIR]\n");
            return 2;
        }
    }
    if (!docs_dir || !builtins_def || !theme_dir || !out_site || !out_agent || !out_doctests) {
        fprintf(stderr, "rhenium-doc: missing required --build-site arguments\n");
        return 2;
    }

    char path_buf[2048];
    snprintf(path_buf, sizeof(path_buf), "%s/site.manifest", docs_dir);
    size_t man_len = 0;
    uint8_t* man_raw = read_file_all(path_buf, &man_len);
    if (!man_raw) return 1;
    PageEntry pages[128];
    int npages = parse_manifest((const char*)man_raw, pages, 128);
    free(man_raw);
    if (npages <= 0) {
        fprintf(stderr, "rhenium-doc: empty manifest `%s`\n", path_buf);
        return 1;
    }

    size_t def_len = 0;
    uint8_t* def_buf = read_file_all(builtins_def, &def_len);
    if (!def_buf) return 1;

    /* Copy theme assets (CSS, JS, self-hosted KaTeX) */
    char src_asset[2048], dst_asset[2048];
    snprintf(src_asset, sizeof(src_asset), "%s/rhenium-docs.css", theme_dir);
    snprintf(dst_asset, sizeof(dst_asset), "%s/assets/rhenium-docs.css", out_site);
    if (copy_file(src_asset, dst_asset) != 0) return 1;
    snprintf(src_asset, sizeof(src_asset), "%s/rhenium-docs.js", theme_dir);
    snprintf(dst_asset, sizeof(dst_asset), "%s/assets/rhenium-docs.js", out_site);
    if (copy_file(src_asset, dst_asset) != 0) return 1;
    if (copy_katex_assets(theme_dir, out_site) != 0) return 1;

    /* Scratch buffers for verified Rhenium modules */
    const size_t kHtmlCap   = 2 * 1024 * 1024;
    const size_t kTocCap    = 256 * 1024;
    const size_t kMdCap     = 2 * 1024 * 1024;
    const size_t kDtCap     = 1024 * 1024;
    const size_t kSearchCap = 1024 * 1024;
    uint8_t* html_buf   = (uint8_t*)malloc(kHtmlCap);
    uint8_t* toc_buf    = (uint8_t*)malloc(kTocCap);
    uint8_t* md_buf     = (uint8_t*)malloc(kMdCap);
    uint8_t* dt_buf     = (uint8_t*)malloc(kDtCap);
    uint8_t* search_buf = (uint8_t*)malloc(kSearchCap);
    if (!html_buf || !toc_buf || !md_buf || !dt_buf || !search_buf) return 1;

    StrBuf all_doctests, all_search_lines, llms_txt, llms_full;
    sb_init(&all_doctests, 65536);
    sb_init(&all_search_lines, 65536);
    sb_init(&llms_txt, 8192);
    sb_init(&llms_full, 262144);

    sb_puts(&llms_txt, "# Rhenium Programming Language Documentation\n\n");
    sb_puts(&llms_txt, "> Verified systems programming language with exact-width integers, portable SIMD,\n");
    sb_puts(&llms_txt, "> constant-time `secret` types, zero-runtime-overhead safety proofs, and C/C++ FFI.\n\n");

    char last_sec[64] = "";
    int total_doctests = 0;

    for (int i = 0; i < npages; ++i) {
        const PageEntry* pg = &pages[i];
        char page_url[320];
        snprintf(page_url, sizeof(page_url), "%s.html", pg->slug);

        if (strcmp(last_sec, pg->section) != 0) {
            memcpy(last_sec, pg->section, sizeof(last_sec));
            last_sec[sizeof(last_sec) - 1] = '\0';
            sb_puts(&llms_txt, "## ");
            sb_puts(&llms_txt, pg->section);
            sb_puts(&llms_txt, "\n\n");
        }
        sb_puts(&llms_txt, "- [");
        sb_puts(&llms_txt, pg->title);
        sb_puts(&llms_txt, "](");
        sb_puts(&llms_txt, pg->slug);
        sb_puts(&llms_txt, ".md): ");
        sb_puts(&llms_txt, pg->excerpt);
        sb_puts(&llms_txt, "\n");

        /* Add page-level search entry via verified Rhenium JSON escaper */
        int64_t se_n = rhn_doc_format_search_entry(
            (const uint8_t*)page_url, strlen(page_url),
            (const uint8_t*)pg->title, strlen(pg->title),
            (const uint8_t*)pg->section, strlen(pg->section),
            (const uint8_t*)pg->kind, strlen(pg->kind),
            (const uint8_t*)pg->excerpt, strlen(pg->excerpt),
            search_buf, kSearchCap
        );
        if (se_n < 0) { fprintf(stderr, "rhenium-doc: search entry failed\n"); return 1; }
        sb_append(&all_search_lines, (const char*)search_buf, (size_t)se_n);
        sb_puts(&all_search_lines, "\n");

        size_t html_len = 0, toc_len = 0;
        int has_math = 0;

        if (strcmp(pg->kind, "md") == 0) {
            snprintf(path_buf, sizeof(path_buf), "%s/%s", docs_dir, pg->input_spec);
            size_t in_len = 0;
            uint8_t* in_buf = read_file_all(path_buf, &in_len);
            if (!in_buf) return 1;

            uint32_t stats[8] = {0};
            int64_t n = rhn_doc_render_markdown_body(
                (const uint8_t*)pg->slug, strlen(pg->slug),
                in_buf, in_len,
                html_buf, kHtmlCap,
                toc_buf, kTocCap,
                dt_buf, kDtCap,
                stats, 8
            );
            if (n < 0) {
                fprintf(stderr, "rhenium-doc: markdown render failed on `%s` (code %lld)\n", path_buf, (long long)n);
                free(in_buf);
                return 1;
            }
            html_len = (size_t)n;
            toc_len  = stats[5];
            has_math = stats[4] != 0;
            total_doctests += (int)stats[3];
            if (stats[6] > 0) sb_append(&all_doctests, (const char*)dt_buf, stats[6]);

            /* Mirror clean Markdown to agent-docs/, public site (so llms.txt resolves), and llms-full.txt */
            snprintf(path_buf, sizeof(path_buf), "%s/%s.md", out_agent, pg->slug);
            if (write_file_all(path_buf, in_buf, in_len) != 0) { free(in_buf); return 1; }
            snprintf(path_buf, sizeof(path_buf), "%s/%s.md", out_site, pg->slug);
            if (write_file_all(path_buf, in_buf, in_len) != 0) { free(in_buf); return 1; }
            sb_puts(&llms_full, "\n---\n<!-- PAGE: ");
            sb_puts(&llms_full, pg->slug);
            sb_puts(&llms_full, " -->\n\n");
            sb_append(&llms_full, (const char*)in_buf, in_len);
            sb_puts(&llms_full, "\n");
            free(in_buf);
        } else if (strcmp(pg->kind, "builtins") == 0) {
            uint32_t lens[8] = {0};
            int64_t count = rhn_doc_render_builtins_category(
                def_buf, def_len,
                (const uint8_t*)pg->input_spec, strlen(pg->input_spec),
                (const uint8_t*)page_url, strlen(page_url),
                (const uint8_t*)pg->title, strlen(pg->title),
                html_buf, kHtmlCap,
                toc_buf, kTocCap,
                md_buf, kMdCap,
                dt_buf, kDtCap,
                search_buf, kSearchCap,
                lens, 8
            );
            if (count < 0) {
                fprintf(stderr, "rhenium-doc: builtins render failed for `%s` (code %lld)\n", pg->input_spec, (long long)count);
                return 1;
            }
            /* Prepend page H1 + intro paragraph before the `.rhn-api` cards */
            StrBuf prefixed;
            sb_init(&prefixed, lens[1] + 512);
            sb_puts(&prefixed, "<h1>");
            sb_put_html_esc(&prefixed, pg->title);
            sb_puts(&prefixed, "</h1>\n<p>");
            sb_put_html_esc(&prefixed, pg->excerpt);
            sb_puts(&prefixed, "</p>\n");
            sb_append(&prefixed, (const char*)html_buf, lens[1]);
            if (prefixed.len > kHtmlCap) { sb_free(&prefixed); return 1; }
            memcpy(html_buf, prefixed.data, prefixed.len);
            html_len = prefixed.len;
            sb_free(&prefixed);

            toc_len = lens[2];
            has_math = lens[6] != 0;
            if (lens[4] > 0) sb_append(&all_doctests, (const char*)dt_buf, lens[4]);
            if (lens[5] > 0) sb_append(&all_search_lines, (const char*)search_buf, lens[5]);

            StrBuf md_full;
            sb_init(&md_full, lens[3] + 512);
            sb_puts(&md_full, "# ");
            sb_puts(&md_full, pg->title);
            sb_puts(&md_full, "\n\n");
            sb_puts(&md_full, pg->excerpt);
            sb_puts(&md_full, "\n\n");
            sb_append(&md_full, (const char*)md_buf, lens[3]);
            snprintf(path_buf, sizeof(path_buf), "%s/%s.md", out_agent, pg->slug);
            if (write_file_all(path_buf, (const uint8_t*)md_full.data, md_full.len) != 0) {
                sb_free(&md_full);
                return 1;
            }
            snprintf(path_buf, sizeof(path_buf), "%s/%s.md", out_site, pg->slug);
            if (write_file_all(path_buf, (const uint8_t*)md_full.data, md_full.len) != 0) {
                sb_free(&md_full);
                return 1;
            }
            sb_puts(&llms_full, "\n---\n<!-- PAGE: ");
            sb_puts(&llms_full, pg->slug);
            sb_puts(&llms_full, " -->\n\n");
            sb_append(&llms_full, md_full.data, md_full.len);
            sb_free(&md_full);
        } else if (strcmp(pg->kind, "api") == 0) {
            if (!doc_ir_dir) {
                fprintf(stderr, "rhenium-doc: --doc-ir-dir required for api page `%s`\n", pg->slug);
                return 1;
            }
            snprintf(path_buf, sizeof(path_buf), "%s/%s", doc_ir_dir, pg->input_spec);
            size_t ir_len = 0;
            uint8_t* ir_buf = read_file_all(path_buf, &ir_len);
            if (!ir_buf) return 1;

            uint32_t lens[8] = {0};
            int64_t items = rhn_doc_render_module_api(
                ir_buf, ir_len,
                (const uint8_t*)page_url, strlen(page_url),
                (const uint8_t*)pg->title, strlen(pg->title),
                html_buf, kHtmlCap,
                toc_buf, kTocCap,
                md_buf, kMdCap,
                search_buf, kSearchCap,
                lens, 8
            );
            free(ir_buf);
            if (items < 0) {
                fprintf(stderr, "rhenium-doc: api render failed for `%s` (code %lld)\n", pg->input_spec, (long long)items);
                return 1;
            }
            html_len = lens[1];
            toc_len  = lens[2];
            has_math = lens[5] != 0;
            if (lens[4] > 0) sb_append(&all_search_lines, (const char*)search_buf, lens[4]);

            snprintf(path_buf, sizeof(path_buf), "%s/%s.md", out_agent, pg->slug);
            if (write_file_all(path_buf, md_buf, lens[3]) != 0) return 1;
            snprintf(path_buf, sizeof(path_buf), "%s/%s.md", out_site, pg->slug);
            if (write_file_all(path_buf, md_buf, lens[3]) != 0) return 1;
            sb_puts(&llms_full, "\n---\n<!-- PAGE: ");
            sb_puts(&llms_full, pg->slug);
            sb_puts(&llms_full, " -->\n\n");
            sb_append(&llms_full, (const char*)md_buf, lens[3]);
        } else {
            fprintf(stderr, "rhenium-doc: unknown manifest kind `%s`\n", pg->kind);
            return 1;
        }

        StrBuf page_html;
        sb_init(&page_html, html_len + 16384);
        emit_full_html_page(&page_html, pages, npages, i, html_buf, html_len, toc_buf, toc_len, has_math);
        snprintf(path_buf, sizeof(path_buf), "%s/%s.html", out_site, pg->slug);
        int wrc = write_file_all(path_buf, (const uint8_t*)page_html.data, page_html.len);
        sb_free(&page_html);
        if (wrc != 0) return 1;
    }

    /* Emit searchindex.json from JSONL lines */
    StrBuf search_json;
    sb_init(&search_json, all_search_lines.len + 256);
    sb_puts(&search_json, "{\"version\":1,\"entries\":[\n");
    const char* sp = all_search_lines.data;
    int first_entry = 1;
    while (sp && *sp) {
        const char* nl = strchr(sp, '\n');
        size_t n = nl ? (size_t)(nl - sp) : strlen(sp);
        if (n > 0) {
            if (!first_entry) sb_puts(&search_json, ",\n");
            first_entry = 0;
            sb_append(&search_json, sp, n);
        }
        sp = nl ? nl + 1 : sp + n;
    }
    sb_puts(&search_json, "\n]}\n");

    snprintf(path_buf, sizeof(path_buf), "%s/searchindex.json", out_site);
    if (write_file_all(path_buf, (const uint8_t*)search_json.data, search_json.len) != 0) return 1;
    snprintf(path_buf, sizeof(path_buf), "%s/llms.txt", out_site);
    if (write_file_all(path_buf, (const uint8_t*)llms_txt.data, llms_txt.len) != 0) return 1;
    snprintf(path_buf, sizeof(path_buf), "%s/llms-full.txt", out_site);
    if (write_file_all(path_buf, (const uint8_t*)llms_full.data, llms_full.len) != 0) return 1;
    snprintf(path_buf, sizeof(path_buf), "%s/llms.txt", out_agent);
    if (write_file_all(path_buf, (const uint8_t*)llms_txt.data, llms_txt.len) != 0) return 1;
    snprintf(path_buf, sizeof(path_buf), "%s/llms-full.txt", out_agent);
    if (write_file_all(path_buf, (const uint8_t*)llms_full.data, llms_full.len) != 0) return 1;
    if (write_file_all(out_doctests, (const uint8_t*)all_doctests.data, all_doctests.len) != 0) return 1;

    printf("rhenium-doc: generated %d pages (%zu bytes searchindex.json, %zu bytes llms-full.txt, %d md doctests)\n",
           npages, search_json.len, llms_full.len, total_doctests);

    sb_free(&search_json);
    sb_free(&all_doctests);
    sb_free(&all_search_lines);
    sb_free(&llms_txt);
    sb_free(&llms_full);
    free(html_buf);
    free(toc_buf);
    free(md_buf);
    free(dt_buf);
    free(search_buf);
    free(def_buf);
    return 0;
}
