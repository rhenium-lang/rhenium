# Third-Party Notices

Rhenium is dual-licensed under Apache-2.0 OR MIT. The compiler, verifier, SMT solver (`src/smt/`), layered standard library (`std/`), RFC 8259 JSON library (`libs/json/`), language server (`rhenium-lsp`), formatter (`rhenium-fmt`), and documentation generator (`rhenium-doc`) have **zero vendored C/C++ third-party libraries**.

The repository bundles only the static KaTeX web assets used by the HTML documentation theme and self-hosted Latin WOFF subsets of IBM Plex Sans and IBM Plex Mono for the product landing page, and builds against or dynamically loads the optional external open-source components listed in the second section.

---

## Bundled Documentation Assets

### IBM Plex Sans & IBM Plex Mono (`docs/landing/fonts/`)

- **Project:** https://github.com/IBM/plex
- **Usage:** Self-hosted Latin WOFF typography subsets for the `rhenium-lang.org` landing page (zero external CDN requests)
- **License:** SIL Open Font License 1.1 (Copyright © 2017 IBM Corp., with Reserved Font Name "IBM Plex")

### KaTeX (`tools/rhenium-doc/theme/katex/`)

- **Version:** 0.16.45
- **Project:** https://katex.org/ / https://github.com/KaTeX/KaTeX
- **Usage:** Client-side math rendering in generated HTML documentation pages (`rhenium-doc`)
- **License:** MIT License (JavaScript/CSS) and SIL Open Font License 1.1 / MIT (KaTeX WOFF2 web fonts derived from Computer Modern / AMS / TeX Gyre)

```text
The MIT License (MIT)

Copyright (c) 2013-2020 Khan Academy and other contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

---

## Build, Runtime, and Test Dependencies (Not Vendored in Source Tree)

| Component | License | Usage |
| --- | --- | --- |
| **LLVM / libLLVM** (`llvm-c/*.h`) | Apache-2.0 WITH LLVM-exception | Code generation C headers; `libLLVM` loaded dynamically at runtime (`STATIC_LLVM=0`) or optionally statically linked (`STATIC_LLVM=1`) |
| **Clang / libclang** (`clang-c/Index.h`) | Apache-2.0 WITH LLVM-exception | Optional; dynamically loaded by `rhenium-c-import` |
| **GoogleTest** | BSD-3-Clause | Unit and integration test suite (`make check` / `make test`) |
| **Google Benchmark** | Apache-2.0 | Optional microbenchmarks (`make bench`) |
| **backward-cpp** | MIT | Optional crash signal handler (`RHENIUM_ENABLE_BACKWARD` off by default) |
