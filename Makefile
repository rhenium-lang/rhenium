# Rhenium Public Build System (GNU Make 3.81+)
#
# Zero-network, zero-Python, zero-third-party-C++-library, four-stage non-circular bootstrap:
#   Stage 0: Host `gen_builtins` (spec/builtins.def -> $(BUILD_DIR)/generated/BuiltinsCatalog.inc)
#            + Solver-free C++17 seed (`rheniumc_stage0`, links SmtBackendNone.o; zero SMT linked)
#   Stage 1: Verified Rhenium SMT solver (`src/smt/*.rhn` -> `librhenium_smt.a` + `rhenium_smt.h`)
#   Stage 2: Final toolchain (`rheniumc`, `rhenium-fmt`, `rhenium-lsp`, `rhenium-verify-cert`,
#            optional `rhenium-c-import`, 100%-Rhenium `rhenium-doc`, C++17 `rhenium-doctest`)
#            + verified `std/` (`librhenium_std_core.a`, `librhenium_std_hosted.a`, opt-in
#            `librhenium_os_runtime.a`) + verified `libs/json/` (`librhenium_json.a`,
#            `rhenium_json.h`, `Rhenium::JsonValue`) + Stage-2 bit-exact fixed-point check
#   Stage 4: Full strict-kernel + translation-validation self-check & 23/23 `.rhcert` verification
#            (12 Stage-4 SMT + 8 `std.*` + 3 `libs/json/*`)
#
# GNU Make 3.81+ compatible syntax (primary hosts: Linux x86-64/AArch64; macOS arm64/x86-64
# portability enabled; Windows MinGW64 cross-compilation target).
# Copy `config.mk.example` to `config.mk` for persistent local overrides.

.DELETE_ON_ERROR:
.DEFAULT_GOAL := all

-include config.mk

# -------------------------------------------------------------------------
# User-Configurable Variables & Validation
# -------------------------------------------------------------------------
OPT          ?= -O2
STAGE0_OPT   ?= -O2
DEBUG        ?= 0
SANITIZE     ?= 0
STATIC_LLVM  ?= 0
WERROR       ?= 0
V            ?= 0
REQUIRE_NODE ?= 0
PREFIX       ?= /usr/local
DESTDIR      ?=
INSTALL      ?= install
INSTALLFLAGS ?=

override DEBUG        := $(strip $(DEBUG))
override SANITIZE     := $(strip $(SANITIZE))
override STATIC_LLVM  := $(strip $(STATIC_LLVM))
override WERROR       := $(strip $(WERROR))
override V            := $(strip $(V))
override REQUIRE_NODE := $(strip $(REQUIRE_NODE))

define VALIDATE_BOOL
ifneq ($$(words $$($(1))),1)
  $$(error $(1) must be 0 or 1 (got '$$($(1))'))
endif
ifeq ($$(filter 0 1,$$($(1))),)
  $$(error $(1) must be 0 or 1 (got '$$($(1))'))
endif
endef

$(eval $(call VALIDATE_BOOL,DEBUG))
$(eval $(call VALIDATE_BOOL,SANITIZE))
$(eval $(call VALIDATE_BOOL,STATIC_LLVM))
$(eval $(call VALIDATE_BOOL,WERROR))
$(eval $(call VALIDATE_BOOL,V))
$(eval $(call VALIDATE_BOOL,REQUIRE_NODE))

# -------------------------------------------------------------------------
# Goal Classification & Conflicting-Goal Guards
# -------------------------------------------------------------------------
EFFECTIVE_GOALS := $(or $(MAKECMDGOALS),all)
CLEAN_GOALS     := clean distclean
MAINT_GOALS     := clean distclean help uninstall

ifneq ($(filter $(CLEAN_GOALS),$(EFFECTIVE_GOALS)),)
  ifneq ($(filter-out $(CLEAN_GOALS) help,$(EFFECTIVE_GOALS)),)
    $(error Do not combine '$(filter $(CLEAN_GOALS),$(EFFECTIVE_GOALS))' with build/test/install goals in one invocation; run them sequentially)
  endif
endif
ifneq ($(filter install,$(EFFECTIVE_GOALS)),)
  ifneq ($(filter uninstall,$(EFFECTIVE_GOALS)),)
    $(error Do not combine 'install' and 'uninstall' in one invocation)
  endif
endif

MAINT_ONLY     := $(if $(filter-out $(MAINT_GOALS),$(EFFECTIVE_GOALS)),0,1)
NEED_BUILD_DIR := $(if $(filter-out $(MAINT_GOALS) test-vscode,$(EFFECTIVE_GOALS)),1,0)

# -------------------------------------------------------------------------
# Safe BUILD_DIR Normalization & Ownership Protection
# -------------------------------------------------------------------------
ifeq ($(origin BUILD_DIR),undefined)
  ifeq ($(SANITIZE),1)
    _RAW_BUILD_DIR := build-asan
  else
    _RAW_BUILD_DIR := build
  endif
else
  _RAW_BUILD_DIR := $(BUILD_DIR)
endif

ifneq ($(words $(_RAW_BUILD_DIR)),1)
  $(error BUILD_DIR must be a single non-empty path without whitespace (got '$(_RAW_BUILD_DIR)'))
endif

_BUILD_DIR := $(strip $(shell printf '%s\n' "$(_RAW_BUILD_DIR)" | sed 's:/*$$::'))
ifeq ($(_BUILD_DIR),)
  $(error BUILD_DIR must not be empty or '/')
endif
ifneq ($(filter . .. src include smt std libs runtime tests tools docs examples spec scripts benchmarks .agents .github .git,$(_BUILD_DIR)),)
  $(error Refusing to use unsafe BUILD_DIR='$(_BUILD_DIR)')
endif
_BUILD_DIR_SAFE := $(strip $(shell \
  b="$(_BUILD_DIR)"; \
  if [ "$$(printf '%s' "$$b" | cut -c1)" = "/" ]; then raw="$$b"; else raw="$(CURDIR)/$$b"; fi; \
  cur="$$(CDPATH= cd -- "$(CURDIR)" 2>/dev/null && pwd -P)"; \
  probe="$$raw"; suffix=""; \
  while [ ! -d "$$probe" ]; do \
    base="$$(basename "$$probe")"; parent="$$(dirname "$$probe")"; \
    if [ -n "$$base" ] && [ "$$base" != "." ] && [ "$$base" != "/" ]; then suffix="/$$base$$suffix"; fi; \
    [ "$$parent" = "$$probe" ] && break; \
    probe="$$parent"; \
  done; \
  res="$$(CDPATH= cd -- "$$probe" 2>/dev/null && pwd -P)"; \
  if [ "$$res" = "/" ]; then abs="$${suffix:-/}"; else abs="$$res$$suffix"; fi; \
  is_ancestor="$$(awk -v s="$$cur" -v p="$$abs/" 'BEGIN { print (index(s, p) == 1) ? 1 : 0 }')"; \
  if [ -z "$$abs" ] || [ "$$abs" = "/" ] || [ "$$abs" = "$$cur" ] || [ "$$is_ancestor" = "1" ]; then \
    echo bad; \
  else \
    bad=0; \
    for d in src include smt std libs runtime tests tools docs examples spec scripts benchmarks .agents .github .git; do \
      in_dir="$$(awk -v s="$$abs" -v p="$$cur/$$d/" 'BEGIN { print (index(s, p) == 1) ? 1 : 0 }')"; \
      if [ "$$abs" = "$$cur/$$d" ] || [ "$$in_dir" = "1" ]; then bad=1; break; fi; \
    done; \
    if [ "$$bad" = "1" ]; then \
      echo bad; \
    elif [ -d "$$abs" ] && [ ! -f "$$abs/.rhenium-build-dir" ] && [ -n "$$(ls -A "$$abs" 2>/dev/null)" ]; then \
      echo nonempty_unmarked; \
    else \
      echo ok; \
    fi; \
  fi))
ifeq ($(_BUILD_DIR_SAFE),nonempty_unmarked)
  $(error Refusing to claim existing non-empty BUILD_DIR='$(_BUILD_DIR)' without .rhenium-build-dir ownership marker)
else ifneq ($(_BUILD_DIR_SAFE),ok)
  $(error Refusing to use unsafe BUILD_DIR='$(_BUILD_DIR)' (matches or overlaps checkout root/source tree))
endif

BUILD_MARKER := $(_BUILD_DIR)/.rhenium-build-dir
DRY_RUN_MODE := $(if $(findstring n,$(firstword -$(MAKEFLAGS))),1,0)

NEED_GTEST     := $(if $(filter check test check-gtest test-% compile_commands.json $(_BUILD_DIR)/tests/% $(_BUILD_DIR)/obj/tests/%,$(EFFECTIVE_GOALS)),1,0)
NEED_BENCHMARK := $(if $(filter bench compile_commands.json $(_BUILD_DIR)/bench/%,$(EFFECTIVE_GOALS)),1,0)

# Quiet/verbose build output
ifeq ($(V),1)
  Q :=
  LOG =
else
  Q := @
  LOG = @printf '  %-10s %s\n' "$(1)" "$(2)"
endif

# -------------------------------------------------------------------------
# Host Platform Detection (Linux / macOS / Windows MSYS2-MinGW64)
# -------------------------------------------------------------------------
UNAME_S := $(shell uname -s 2>/dev/null || echo Unknown)
ifneq (,$(findstring MINGW,$(UNAME_S))$(findstring MSYS,$(UNAME_S))$(findstring CYGWIN,$(UNAME_S)))
  HOST_OS               := windows
  EXE                   := .exe
  DL_LIBS               :=
  PTHREAD_LIBS          := -pthread
  RPATH_FLAG             =
  GC_SECTIONS_LDFLAGS   := -Wl,--gc-sections
  DARWIN_STACK_LDFLAGS  :=
  WINDOWS_STACK_LDFLAGS := -Wl,--stack,16777216
  WINDRES               ?= $(or $(shell command -v llvm-windres 2>/dev/null),$(shell command -v windres 2>/dev/null),windres)
  WINDOWS_RES_OBJ        = $(OBJ_SRC_DIR)/rhenium_win_res.o
else ifeq ($(UNAME_S),Darwin)
  HOST_OS               := darwin
  EXE                   :=
  DL_LIBS               :=
  PTHREAD_LIBS          := -pthread
  RPATH_FLAG             = -Wl,-rpath,$(1)
  GC_SECTIONS_LDFLAGS   := -Wl,-dead_strip
  DARWIN_STACK_LDFLAGS  := -Wl,-stack_size,0x1000000
  WINDOWS_STACK_LDFLAGS :=
  WINDOWS_RES_OBJ       :=
else
  HOST_OS               := linux
  EXE                   :=
  DL_LIBS               := -ldl
  PTHREAD_LIBS          := -pthread
  RPATH_FLAG             = -Wl,-rpath,$(1)
  GC_SECTIONS_LDFLAGS   := -Wl,--gc-sections
  DARWIN_STACK_LDFLAGS  :=
  WINDOWS_STACK_LDFLAGS :=
  WINDOWS_RES_OBJ       :=
endif

# -------------------------------------------------------------------------
# LLVM & libclang C Header Discovery (deferred validation so TCB-only
# targets like rhenium-verify-cert and librhenium_proof_kernel.a build
# without LLVM installed)
# -------------------------------------------------------------------------
LLVM_AVAILABLE     := 0
LIBCLANG_AVAILABLE := 0
LLVM_STATIC_SRC_OK := 0
LLVM_STATIC_OK     := 0
LLVM_STATIC_ERR    :=

ifeq ($(MAINT_ONLY),0)
  ifeq ($(strip $(LLVM_CONFIG)),)
    LLVM_CONFIG := $(strip $(shell \
      for cand in llvm-config-22 llvm-config-21 llvm-config-20 llvm-config-19 llvm-config \
                  /opt/homebrew/opt/llvm@22/bin/llvm-config /opt/homebrew/opt/llvm@21/bin/llvm-config \
                  /opt/homebrew/opt/llvm@20/bin/llvm-config /opt/homebrew/opt/llvm@19/bin/llvm-config \
                  /opt/homebrew/opt/llvm/bin/llvm-config \
                  /usr/local/opt/llvm@22/bin/llvm-config /usr/local/opt/llvm@21/bin/llvm-config \
                  /usr/local/opt/llvm@20/bin/llvm-config /usr/local/opt/llvm@19/bin/llvm-config \
                  /usr/local/opt/llvm/bin/llvm-config; do \
        if command -v "$$cand" >/dev/null 2>&1; then command -v "$$cand"; break; fi; \
        if [ -x "$$cand" ]; then printf '%s\n' "$$cand"; break; fi; \
      done))
  endif

  ifeq ($(strip $(LLVM_INCDIR)),)
    ifneq ($(strip $(LLVM_CONFIG)),)
      LLVM_INCDIR := $(strip $(shell "$(LLVM_CONFIG)" --includedir 2>/dev/null | tr -d '\r'))
    endif
  endif
  ifeq ($(strip $(LLVM_INCDIR)),)
    LLVM_INCDIR := $(strip $(shell \
      for d in /usr/include /usr/local/include /opt/homebrew/opt/llvm/include /clang64/include /ucrt64/include /mingw64/include; do \
        if [ -f "$$d/llvm-c/Core.h" ]; then printf '%s\n' "$$d"; break; fi; \
      done))
  endif

  ifeq ($(strip $(LLVM_LIBDIR)),)
    ifneq ($(strip $(LLVM_CONFIG)),)
      LLVM_LIBDIR := $(strip $(shell "$(LLVM_CONFIG)" --libdir 2>/dev/null | tr -d '\r'))
    endif
  endif

  ifneq ($(strip $(LLVM_CONFIG)),)
    LLVM_BINDIR := $(strip $(shell "$(LLVM_CONFIG)" --bindir 2>/dev/null | tr -d '\r'))
  endif

  ifneq ($(wildcard $(LLVM_INCDIR)/llvm-c/Core.h),)
    LLVM_AVAILABLE := 1
  endif

  ifeq ($(strip $(LIBCLANG_INCDIR)),)
    LIBCLANG_INCDIR := $(strip $(shell \
      for d in "$(LLVM_INCDIR)" /usr/include /usr/local/include /opt/homebrew/opt/llvm/include /clang64/include /ucrt64/include /mingw64/include; do \
        if [ -n "$$d" ] && [ -f "$$d/clang-c/Index.h" ]; then printf '%s\n' "$$d"; break; fi; \
      done))
  endif

  ifneq ($(wildcard $(LIBCLANG_INCDIR)/clang-c/Index.h),)
    LIBCLANG_AVAILABLE := 1
  endif

  ifeq ($(origin ENABLE_C_IMPORT),undefined)
    ENABLE_C_IMPORT := $(LIBCLANG_AVAILABLE)
  else
    override ENABLE_C_IMPORT := $(strip $(ENABLE_C_IMPORT))
    $(eval $(call VALIDATE_BOOL,ENABLE_C_IMPORT))
  endif
else
  ENABLE_C_IMPORT ?= 0
  override ENABLE_C_IMPORT := $(strip $(ENABLE_C_IMPORT))
endif

# Never pass `-isystem` for a C standard library include directory (such as
# `/usr/include` on Linux or `/clang64/include` / `D:/.../clang64/include` on
# MSYS2 CLANG64): placing the C header directory ahead of `c++/v1` or `libstdc++`
# breaks `#include_next <stdlib.h>` / `<string.h>`.
ISYSTEM_IF_NON_SYS  = $(if $(and $(strip $(1)),$(if $(wildcard $(strip $(1))/stdio.h),,1)),-isystem $(strip $(1)))
ISYSTEM_FROM_CFLAGS = $(foreach f,$(1),$(if $(filter -I%,$(f)),$(call ISYSTEM_IF_NON_SYS,$(patsubst -I%,%,$(f))),$(f)))

LLVM_CPPFLAGS     := $(call ISYSTEM_IF_NON_SYS,$(LLVM_INCDIR))
LIBCLANG_CPPFLAGS := $(call ISYSTEM_IF_NON_SYS,$(LIBCLANG_INCDIR))
LLVM_RPATH        := $(if $(strip $(LLVM_LIBDIR)),$(call RPATH_FLAG,$(LLVM_LIBDIR)))
LIBCLANG_RPATH    := $(if $(and $(filter 1,$(STATIC_LLVM)),$(filter darwin,$(HOST_OS))),,$(if $(strip $(LIBCLANG_LIBDIR)),$(call RPATH_FLAG,$(LIBCLANG_LIBDIR)),$(LLVM_RPATH)))

# Optional static LLVM linking for rheniumc (default: STATIC_LLVM=0 uses dlopen).
# When STATIC_LLVM=1, compiles codegen with -DRHENIUM_STATIC_LLVM -ffunction-sections -fdata-sections
# and links rheniumc/rheniumc_stage0 against static LLVM archives (--link-static --libfiles
# core target passes scalaropts x86 aarch64 [riscv] + --system-libs) with --gc-sections / -dead_strip.
# On macOS (Darwin), normalizes Homebrew llvm-config flags so static libzstd.a is linked instead
# of Homebrew dylibs and Homebrew libc++/libunwind/rpath flags never leak into the binary.
LLVM_STATIC_CPPFLAGS :=
LLVM_STATIC_RISCV_CPPFLAGS :=
LLVM_STATIC_WASM_CPPFLAGS :=
LLVM_STATIC_CXXFLAGS :=
LLVM_STATIC_LDFLAGS  :=
LLVM_STATIC_LIBFILES :=
LLVM_STATIC_SYSLIBS  :=
LLVM_STATIC_ZSTD_LIB ?=
ifeq ($(STATIC_LLVM),1)
  ifeq ($(MAINT_ONLY),0)
    LLVM_STATIC_SRC_OK := $(strip $(shell grep -q RHENIUM_STATIC_LLVM src/LLVMDynamic.h src/LLVMDynamic.cpp 2>/dev/null && echo 1))
    ifeq ($(LLVM_STATIC_SRC_OK),)
      LLVM_STATIC_ERR := STATIC_LLVM=1 requires RHENIUM_STATIC_LLVM support in src/LLVMDynamic.{h,cpp} (not yet present in this source tree). Build with default STATIC_LLVM=0 (dlopen).
    else ifeq ($(strip $(LLVM_CONFIG)),)
      LLVM_STATIC_ERR := STATIC_LLVM=1 requires llvm-config (pass LLVM_CONFIG=...).
    else
      _LLVM_TARGETS_BUILT := $(strip $(shell out="$$("$(LLVM_CONFIG)" --targets-built 2>/dev/null)" && printf '%s\n' "$$out" | tr -d '\r'))
      _LLVM_STATIC_COMPONENTS := core target passes scalaropts x86 aarch64
      ifneq ($(filter RISCV,$(_LLVM_TARGETS_BUILT)),)
        _LLVM_RISCV_OK := $(strip $(shell out="$$("$(LLVM_CONFIG)" --link-static --libfiles core target passes scalaropts x86 aarch64 riscv 2>/dev/null)" && out="$$(printf '%s' "$$out" | tr -d '\r')" && [ -n "$$out" ] && { ok=1; for f in $$out; do [ -r "$$f" ] || { ok=0; break; }; done; [ "$$ok" = "1" ]; } && echo 1))
        ifeq ($(_LLVM_RISCV_OK),1)
          _LLVM_STATIC_COMPONENTS += riscv
          LLVM_STATIC_RISCV_CPPFLAGS := -DRHENIUM_LLVM_HAS_RISCV
        endif
      endif
      ifneq ($(filter WebAssembly,$(_LLVM_TARGETS_BUILT)),)
        _LLVM_WASM_OK := $(strip $(shell out="$$("$(LLVM_CONFIG)" --link-static --libfiles core target passes scalaropts x86 aarch64 webassembly 2>/dev/null)" && out="$$(printf '%s' "$$out" | tr -d '\r')" && [ -n "$$out" ] && { ok=1; for f in $$out; do [ -r "$$f" ] || { ok=0; break; }; done; [ "$$ok" = "1" ]; } && echo 1))
        ifeq ($(_LLVM_WASM_OK),1)
          _LLVM_STATIC_COMPONENTS += webassembly
          LLVM_STATIC_WASM_CPPFLAGS := -DRHENIUM_LLVM_HAS_WEBASSEMBLY
        endif
      endif
      _LLVM_LD_RAW  := $(strip $(shell out="$$("$(LLVM_CONFIG)" --ldflags 2>/dev/null)" && printf '%s __OK__' "$$out" | tr -d '\r'))
      _LLVM_LF_RAW  := $(strip $(shell out="$$("$(LLVM_CONFIG)" --link-static --libfiles $(_LLVM_STATIC_COMPONENTS) 2>/dev/null)" && printf '%s __OK__' "$$out" | tr -d '\r'))
      _LLVM_SYS_RAW := $(strip $(shell out="$$("$(LLVM_CONFIG)" --link-static --system-libs $(_LLVM_STATIC_COMPONENTS) 2>/dev/null)" && printf '%s __OK__' "$$out" | tr -d '\r'))
      ifeq ($(filter __OK__,$(_LLVM_LD_RAW)),)
        LLVM_STATIC_ERR := STATIC_LLVM=1 failed: "$(LLVM_CONFIG) --ldflags" exited non-zero.
      else ifeq ($(filter __OK__,$(_LLVM_LF_RAW)),)
        LLVM_STATIC_ERR := STATIC_LLVM=1 failed: "$(LLVM_CONFIG) --link-static --libfiles $(_LLVM_STATIC_COMPONENTS)" failed (install static LLVM archives or build with STATIC_LLVM=0).
      else ifeq ($(filter __OK__,$(_LLVM_SYS_RAW)),)
        LLVM_STATIC_ERR := STATIC_LLVM=1 failed: "$(LLVM_CONFIG) --link-static --system-libs $(_LLVM_STATIC_COMPONENTS)" exited non-zero.
      else
        LLVM_STATIC_LDFLAGS  := $(filter-out __OK__,$(_LLVM_LD_RAW))
        LLVM_STATIC_LIBFILES := $(filter-out __OK__,$(_LLVM_LF_RAW))
        LLVM_STATIC_SYSLIBS  := $(filter-out __OK__,$(_LLVM_SYS_RAW))
        _LLVM_DARWIN_NORM_OK := 1
        ifeq ($(HOST_OS),darwin)
          _LLVM_ZSTD_ARG := $(if $(strip $(LLVM_STATIC_ZSTD_LIB)),--zstd-lib "$(LLVM_STATIC_ZSTD_LIB)")
          _LLVM_LD_NORM  := $(strip $(shell sh scripts/darwin-static-llvm-flags.sh $(_LLVM_ZSTD_ARG) --ldflags -- $(LLVM_STATIC_LDFLAGS)))
          _LLVM_SYS_NORM := $(strip $(shell sh scripts/darwin-static-llvm-flags.sh $(_LLVM_ZSTD_ARG) --system-libs -- $(LLVM_STATIC_SYSLIBS)))
          ifeq ($(filter __OK__,$(_LLVM_LD_NORM)),)
            _LLVM_DARWIN_NORM_OK := 0
            LLVM_STATIC_ERR := STATIC_LLVM=1 on macOS failed to normalize LLVM --ldflags via scripts/darwin-static-llvm-flags.sh.
          else ifeq ($(filter __OK__,$(_LLVM_SYS_NORM)),)
            _LLVM_DARWIN_NORM_OK := 0
            LLVM_STATIC_ERR := STATIC_LLVM=1 on macOS failed to normalize LLVM --system-libs (ensure static libzstd.a is available or pass LLVM_STATIC_ZSTD_LIB=/path/to/libzstd.a).
          else
            LLVM_STATIC_LDFLAGS := $(filter-out __OK__,$(_LLVM_LD_NORM))
            LLVM_STATIC_SYSLIBS := $(filter-out __OK__,$(_LLVM_SYS_NORM))
          endif
        endif
        ifeq ($(HOST_OS),windows)
          _LLVM_WIN_SYS_NORM := $(strip $(shell sh packaging/windows/windows-static-llvm-flags.sh --libdir "$(LLVM_LIBDIR)" -- $(LLVM_STATIC_SYSLIBS)))
          ifeq ($(filter __OK__,$(_LLVM_WIN_SYS_NORM)),)
            _LLVM_DARWIN_NORM_OK := 0
            LLVM_STATIC_ERR := STATIC_LLVM=1 on Windows failed to normalize LLVM --system-libs via packaging/windows/windows-static-llvm-flags.sh (install static libzstd.a / libz.a).
          else
            LLVM_STATIC_SYSLIBS := $(filter-out __OK__,$(_LLVM_WIN_SYS_NORM))
          endif
        endif
        ifeq ($(_LLVM_DARWIN_NORM_OK),1)
          ifeq ($(LLVM_STATIC_LIBFILES),)
            LLVM_STATIC_ERR := STATIC_LLVM=1 failed: llvm-config returned an empty static library list.
          else
            LLVM_STATIC_OK := 1
          endif
        endif
      endif
    endif
  endif
  LLVM_STATIC_CPPFLAGS := -DRHENIUM_STATIC_LLVM $(LLVM_STATIC_RISCV_CPPFLAGS) $(LLVM_STATIC_WASM_CPPFLAGS)
  LLVM_STATIC_CXXFLAGS := -ffunction-sections -fdata-sections
  LLVM_CODEGEN_LDFLAGS := $(LLVM_STATIC_LDFLAGS) $(GC_SECTIONS_LDFLAGS)
  LLVM_CODEGEN_LDLIBS  := $(LLVM_STATIC_LIBFILES) $(LLVM_STATIC_SYSLIBS)
else
  LLVM_CODEGEN_LDFLAGS := $(LLVM_RPATH)
  LLVM_CODEGEN_LDLIBS  := $(DL_LIBS)
endif

.PHONY: require-llvm require-libclang require-static-llvm
require-llvm:
ifeq ($(LLVM_AVAILABLE),1)
	@true
else
	@printf 'ERROR: Could not locate llvm-c/Core.h (LLVM 19-22 required). Install llvm-dev / llvm-devel or pass LLVM_CONFIG=... / LLVM_INCDIR=...\n' >&2; exit 1
endif

require-libclang:
ifeq ($(LIBCLANG_AVAILABLE),1)
	@true
else
	@printf 'ERROR: ENABLE_C_IMPORT=1 requested, but clang-c/Index.h was not found. Install libclang-dev or set LIBCLANG_INCDIR=...\n' >&2; exit 1
endif

require-static-llvm:
ifeq ($(STATIC_LLVM),1)
  ifeq ($(LLVM_STATIC_OK),1)
	@true
  else
	@printf 'ERROR: %s\n' "$(LLVM_STATIC_ERR)" >&2; exit 1
  endif
else
	@true
endif

# -------------------------------------------------------------------------
# Portable Deterministic Archiver Discovery (GNU ar / llvm-ar / BSD ar)
# Independent of LLVM header requirements so TCB-only builds still select ar.
# -------------------------------------------------------------------------
ifeq ($(MAINT_ONLY),0)
  AR_HAS_D := $(strip $(shell LC_ALL=C "$(AR)" --help 2>&1 | grep -Eq '\[D\]|deterministic' && echo 1))
  ifeq ($(AR_HAS_D),)
    ifeq ($(origin AR),default)
      LLVM_AR_CAND := $(strip $(shell \
        for cand in $(if $(strip $(LLVM_BINDIR)),"$(LLVM_BINDIR)/llvm-ar") llvm-ar-22 llvm-ar-21 llvm-ar-20 llvm-ar-19 llvm-ar; do \
          if [ -n "$$cand" ] && [ -x "$$cand" ]; then printf '%s\n' "$$cand"; break; fi; \
          if command -v "$$cand" >/dev/null 2>&1; then command -v "$$cand"; break; fi; \
        done))
      ifneq ($(LLVM_AR_CAND),)
        AR       := $(LLVM_AR_CAND)
        AR_HAS_D := $(strip $(shell LC_ALL=C "$(AR)" --help 2>&1 | grep -Eq '\[D\]|deterministic' && echo 1))
      endif
    endif
  endif
  ifeq ($(AR_HAS_D),1)
    ARFLAGS_DET := rcsD
  else
    ARFLAGS_DET := rcs
  endif
else
  ARFLAGS_DET := rcs
endif

# -------------------------------------------------------------------------
# Compiler & Linker Flags (including HOSTCXX for build-time codegen tools)
# -------------------------------------------------------------------------
HOSTCXX      ?= $(CXX)
HOSTCXXFLAGS ?= -std=c++17 -O2 -Wall -Wextra -Wpedantic -fno-rtti

WARN_FLAGS := -Wall -Wextra -Wpedantic -fno-rtti
C11_WARN   := -Wall -Wextra -Wpedantic
ifeq ($(WERROR),1)
  WARN_FLAGS   += -Werror
  C11_WARN     += -Werror
  HOSTCXXFLAGS += -Werror
endif

MODE_FLAGS := $(OPT)
ifeq ($(DEBUG),1)
  MODE_FLAGS += -g
else ifneq ($(SANITIZE),1)
  MODE_FLAGS += -DNDEBUG
endif

SAN_FLAGS :=
ifeq ($(SANITIZE),1)
  SAN_FLAGS := -fsanitize=address,undefined -fno-omit-frame-pointer -g
endif

GENERATED_DIR         := $(_BUILD_DIR)/generated
BUILTINS_CATALOG_INC  := $(GENERATED_DIR)/BuiltinsCatalog.inc
BASE_CPPFLAGS         := -Isrc -I$(GENERATED_DIR)
PROOF_KERNEL_CXXFLAGS := -std=c++17 $(MODE_FLAGS) $(WARN_FLAGS) $(SAN_FLAGS) $(PTHREAD_LIBS) $(CXXFLAGS) $(EXTRA_CXXFLAGS)
BASE_CXXFLAGS         := $(PROOF_KERNEL_CXXFLAGS) $(LLVM_STATIC_CXXFLAGS)
BASE_CFLAGS           := -std=c11 $(MODE_FLAGS) $(C11_WARN) $(SAN_FLAGS) $(CFLAGS) $(EXTRA_CFLAGS)
BASE_LDFLAGS          := $(SAN_FLAGS) $(PTHREAD_LIBS) $(DARWIN_STACK_LDFLAGS) $(WINDOWS_STACK_LDFLAGS) $(LDFLAGS) $(EXTRA_LDFLAGS)

# Stage-0 bootstrap compiler (`rheniumc_stage0`) is ALWAYS built optimized (`STAGE0_OPT`,
# default `-O2`) without sanitizers or dev `-O0 -g` flags so compiling the 12 Stage-1
# `src/smt/*.rhn` modules stays fast even during `-O0 -g` / `DEBUG=1` / `SANITIZE=1` dev builds.
# When Stage-0 and Stage-2 flags are identical (standard `-O2` release builds), Stage 0
# reuses `obj/src/` with zero duplicate compilation; otherwise Stage 0 compiles into
# `obj_stage0/` so Stage 2 retains the requested dev/debug/sanitizer flags.
STAGE0_NDEBUG      := $(if $(filter -O0,$(STAGE0_OPT)),,-DNDEBUG)
STAGE0_PK_CXXFLAGS := -std=c++17 $(STAGE0_OPT) $(STAGE0_NDEBUG) $(WARN_FLAGS) $(PTHREAD_LIBS) $(STAGE0_EXTRA_CXXFLAGS)
STAGE0_CXXFLAGS    := $(STAGE0_PK_CXXFLAGS) $(LLVM_STATIC_CXXFLAGS)
STAGE0_LDFLAGS     := $(PTHREAD_LIBS) $(DARWIN_STACK_LDFLAGS) $(WINDOWS_STACK_LDFLAGS) $(STAGE0_EXTRA_LDFLAGS)

STAGE0_SEPARATE := 1
ifeq ($(strip $(STAGE0_CXXFLAGS)),$(strip $(BASE_CXXFLAGS)))
  ifeq ($(strip $(STAGE0_PK_CXXFLAGS)),$(strip $(PROOF_KERNEL_CXXFLAGS)))
    ifeq ($(strip $(STAGE0_LDFLAGS)),$(strip $(BASE_LDFLAGS)))
      STAGE0_SEPARATE := 0
    endif
  endif
endif

DEP_FLAGS              = -MMD -MP -MF "$(@:.o=.d.tmp)"
DEP_COMMIT             = && mv -f "$(@:.o=.d.tmp)" "$(@:.o=.d)"

# -------------------------------------------------------------------------
# Directory Layout & Build-Configuration Invalidation Stamp
# -------------------------------------------------------------------------
BIN_DIR             := $(_BUILD_DIR)/bin
LIB_DIR             := $(_BUILD_DIR)/lib
OBJ_SRC_DIR         := $(_BUILD_DIR)/obj/src
OBJ_STAGE0_DIR      := $(_BUILD_DIR)/obj_stage0
OBJ_TOOL_DIR        := $(_BUILD_DIR)/obj/tools
OBJ_TEST_DIR        := $(_BUILD_DIR)/obj/tests
OBJ_BENCH_DIR       := $(_BUILD_DIR)/obj/benchmarks
GTEST_BUILD         := $(_BUILD_DIR)/gtest
STD_DIR             := $(_BUILD_DIR)/std
STD_IFACE_DIR       := $(_BUILD_DIR)/std/ifaces
JSON_DIR            := $(_BUILD_DIR)/json
JSON_IFACE_DIR      := $(_BUILD_DIR)/json/ifaces
RDOC_DIR            := $(_BUILD_DIR)/rhenium-doc
RDOC_IFACE_DIR      := $(_BUILD_DIR)/rhenium-doc/ifaces
TEST_BRIDGE_DIR     := $(_BUILD_DIR)/test-bridges
DOCS_OUT_DIR        := $(_BUILD_DIR)/docs-out
TEST_BIN_DIR        := $(_BUILD_DIR)/tests
TEST_LOG_DIR        := $(_BUILD_DIR)/test-logs
BENCH_DIR           := $(_BUILD_DIR)/bench
CONFIG_STAMP        := $(_BUILD_DIR)/.config.stamp
STAGE0_CONFIG_STAMP := $(_BUILD_DIR)/.stage0-config.stamp
GTEST_CONFIG_STAMP  := $(_BUILD_DIR)/.gtest-config.stamp

ALL_DIRS := $(sort \
  $(BIN_DIR) $(LIB_DIR) $(GENERATED_DIR) \
  $(OBJ_SRC_DIR) $(OBJ_STAGE0_DIR) $(OBJ_TOOL_DIR) $(OBJ_TEST_DIR) $(OBJ_BENCH_DIR) $(GTEST_BUILD) \
  $(STD_DIR) $(STD_IFACE_DIR) $(JSON_DIR) $(JSON_IFACE_DIR) \
  $(RDOC_DIR) $(RDOC_IFACE_DIR) $(TEST_BRIDGE_DIR) \
  $(TEST_BIN_DIR) $(TEST_LOG_DIR) $(BENCH_DIR) \
  $(_BUILD_DIR)/smt_stage1 $(_BUILD_DIR)/smt_stage1/ifaces \
  $(_BUILD_DIR)/smt_stage2 $(_BUILD_DIR)/smt_stage2/ifaces \
  $(_BUILD_DIR)/smt_stage4 $(_BUILD_DIR)/smt_stage4/ifaces)

$(ALL_DIRS):
	$(Q)mkdir -p "$@"
	$(Q)if [ ! -f "$(BUILD_MARKER)" ]; then printf 'rhenium-build-dir\n' > "$(BUILD_MARKER)"; fi

_SQ     := '
_SQ_ESC := '\''
CONFIG_SIG    := CXX=$(CXX)|CC=$(CC)|AR=$(AR)|HOSTCXX=$(HOSTCXX)|HOSTCXXFLAGS=$(HOSTCXXFLAGS)|OPT=$(OPT)|DEBUG=$(DEBUG)|SANITIZE=$(SANITIZE)|STATIC_LLVM=$(STATIC_LLVM)|LLVM_STATIC_RISCV=$(LLVM_STATIC_RISCV_CPPFLAGS)|LLVM_STATIC_ZSTD_LIB=$(LLVM_STATIC_ZSTD_LIB)|WERROR=$(WERROR)|ENABLE_C_IMPORT=$(ENABLE_C_IMPORT)|LLVM_INCDIR=$(LLVM_INCDIR)|LLVM_LIBDIR=$(LLVM_LIBDIR)|LIBCLANG_INCDIR=$(LIBCLANG_INCDIR)|LIBCLANG_LIBDIR=$(LIBCLANG_LIBDIR)|CFLAGS=$(CFLAGS)|CXXFLAGS=$(CXXFLAGS)|LDFLAGS=$(LDFLAGS)|EXTRA_CFLAGS=$(EXTRA_CFLAGS)|EXTRA_CXXFLAGS=$(EXTRA_CXXFLAGS)|EXTRA_LDFLAGS=$(EXTRA_LDFLAGS)
_CONFIG_SIG_Q := $(subst $(_SQ),$(_SQ_ESC),$(CONFIG_SIG))

STAGE0_CONFIG_SIG    := CXX=$(CXX)|STAGE0_OPT=$(STAGE0_OPT)|STATIC_LLVM=$(STATIC_LLVM)|LLVM_STATIC_RISCV=$(LLVM_STATIC_RISCV_CPPFLAGS)|LLVM_STATIC_ZSTD_LIB=$(LLVM_STATIC_ZSTD_LIB)|WERROR=$(WERROR)|LLVM_INCDIR=$(LLVM_INCDIR)|LLVM_LIBDIR=$(LLVM_LIBDIR)|STAGE0_EXTRA_CXXFLAGS=$(STAGE0_EXTRA_CXXFLAGS)|STAGE0_EXTRA_LDFLAGS=$(STAGE0_EXTRA_LDFLAGS)
_STAGE0_CONFIG_SIG_Q := $(subst $(_SQ),$(_SQ_ESC),$(STAGE0_CONFIG_SIG))

ifeq ($(NEED_BUILD_DIR),1)
ifeq ($(DRY_RUN_MODE),0)
  _CONFIG_SYNC := $(shell \
    if mkdir -p "$(_BUILD_DIR)"; then \
      [ -f "$(BUILD_MARKER)" ] || printf 'rhenium-build-dir\n' > "$(BUILD_MARKER)"; \
      cur=""; [ -f "$(CONFIG_STAMP)" ] && cur="$$(cat "$(CONFIG_STAMP)")"; \
      if [ "$$cur" != '$(_CONFIG_SIG_Q)' ]; then \
        printf '%s\n' '$(_CONFIG_SIG_Q)' > "$(CONFIG_STAMP).tmp" && mv -f "$(CONFIG_STAMP).tmp" "$(CONFIG_STAMP)"; \
      fi; \
      s0cur=""; [ -f "$(STAGE0_CONFIG_STAMP)" ] && s0cur="$$(cat "$(STAGE0_CONFIG_STAMP)")"; \
      if [ "$$s0cur" != '$(_STAGE0_CONFIG_SIG_Q)' ]; then \
        printf '%s\n' '$(_STAGE0_CONFIG_SIG_Q)' > "$(STAGE0_CONFIG_STAMP).tmp" && mv -f "$(STAGE0_CONFIG_STAMP).tmp" "$(STAGE0_CONFIG_STAMP)"; \
      fi; \
    fi)
else
$(CONFIG_STAMP):
	@true
$(STAGE0_CONFIG_STAMP):
	@true
endif
endif

# -------------------------------------------------------------------------
# Source Lists & Explicit TCB Isolation
# -------------------------------------------------------------------------
# 1. Isolated Proof Kernel (TCB): MUST depend ONLY on ProofKernel.cpp + Source.cpp.
#    Zero frontend, solver, std, json, codegen, or LLVM dependencies.
PROOF_KERNEL_SRCS := src/ProofKernel.cpp src/Source.cpp
PROOF_KERNEL_OBJS := $(patsubst src/%.cpp,$(OBJ_SRC_DIR)/%.o,$(PROOF_KERNEL_SRCS))
PROOF_KERNEL_LIB  := $(LIB_DIR)/librhenium_proof_kernel.a

# 2. Solver-independent SMT common layer (typed IR, wire codec, proof checker)
# Heaviest translation units first for parallel critical-path scheduling.
SMT_COMMON_SRCS := src/SmtProofChecker.cpp src/SmtCommon.cpp src/SmtWire.cpp
SMT_COMMON_OBJS := $(patsubst src/%.cpp,$(OBJ_SRC_DIR)/%.o,$(SMT_COMMON_SRCS))
SMT_COMMON_LIB  := $(LIB_DIR)/librhenium_smt_common.a

# 3. Solver-independent frontend core shared between Stage 0 and Stage 2
# Heaviest translation units first so `make -j` launches them at t=0.
FRONTEND_CORE_SRCS := \
  src/VerificationProver.cpp \
  src/Semantics.cpp \
  src/VerificationIR.cpp \
  src/Parser.cpp \
  src/ModuleInterface.cpp \
  src/Lexer.cpp \
  src/ForeignABI.cpp \
  src/DocComments.cpp \
  src/Literals.cpp \
  src/ProofCache.cpp
FRONTEND_CORE_OBJS := $(patsubst src/%.cpp,$(OBJ_SRC_DIR)/%.o,$(FRONTEND_CORE_SRCS))
FRONTEND_CORE_LIB  := $(LIB_DIR)/librhenium_frontend_core.a

# 4. Stage-0 solver-free stub (excludes all SMT solver implementations; links SmtCommon types only)
STAGE0_SMT_OBJ := $(OBJ_SRC_DIR)/SmtBackendNone.o

# 5. Shared backend & driver libraries (compiled once; Stage 0 vs Stage 2 differs only at link time)
TV_LIB           := $(LIB_DIR)/librhenium_translation_validator.a
CODEGEN_LIB      := $(LIB_DIR)/librhenium_codegen.a
COMPILER_LIB     := $(LIB_DIR)/librhenium_compiler.a
COMPILER_CLI_LIB := $(LIB_DIR)/librhenium_compiler_cli.a
FMTTER_LIB       := $(LIB_DIR)/librhenium_fmtter.a
FMTTER_CLI_LIB   := $(LIB_DIR)/librhenium_fmtter_cli.a
LSP_LIB          := $(LIB_DIR)/librhenium_lsp.a
C_IMPORTER_LIB   := $(LIB_DIR)/librhenium_c_importer.a

# 6. Stage-2 SMT backend (depends on Stage-1 generated rhenium_smt.h & librhenium_smt.a)
SMT_BACKEND_SRCS := src/SmtFactory.cpp src/SmtBackendRhenium.cpp src/SmtSolver.cpp
SMT_BACKEND_OBJS := $(patsubst src/%.cpp,$(OBJ_SRC_DIR)/%.o,$(SMT_BACKEND_SRCS))
SMT_BACKEND_LIB  := $(LIB_DIR)/librhenium_smt_backend.a

# 7. Standard library (`std.*`: freestanding + opt-in hosted) + opt-in C11 OS runtime shim
STD_CORE_LIB     := $(LIB_DIR)/librhenium_std_core.a
STD_HOSTED_LIB   := $(LIB_DIR)/librhenium_std_hosted.a
OS_RUNTIME_OBJ   := $(OBJ_SRC_DIR)/rhenium_os.o
OS_RUNTIME_LIB   := $(LIB_DIR)/librhenium_os_runtime.a

# 8. Verified Rhenium JSON library (`libs/json/*` -> `librhenium_json.a` + `rhenium_json.h` + `src/Json.cpp`)
JSON_HEADER      := $(JSON_DIR)/rhenium_json.h
JSON_ARCHIVE     := $(JSON_DIR)/librhenium_json.a
JSON_CPP_LIB     := $(LIB_DIR)/librhenium_json_cpp.a
JSON_LIBS        := $(JSON_CPP_LIB) $(JSON_ARCHIVE) $(STD_CORE_LIB)

# -------------------------------------------------------------------------
# Executables
# -------------------------------------------------------------------------
GEN_BUILTINS_BIN := $(BIN_DIR)/gen_builtins$(EXE)
STAGE0_BIN       := $(BIN_DIR)/rheniumc_stage0$(EXE)
RHENIUMC_BIN     := $(BIN_DIR)/rheniumc$(EXE)
FMT_BIN          := $(BIN_DIR)/rhenium-fmt$(EXE)
LSP_BIN          := $(BIN_DIR)/rhenium-lsp$(EXE)
VERIFY_CERT_BIN  := $(BIN_DIR)/rhenium-verify-cert$(EXE)
C_IMPORT_BIN     := $(BIN_DIR)/rhenium-c-import$(EXE)
RDOC_BIN         := $(BIN_DIR)/rhenium-doc$(EXE)
DOCTEST_BIN      := $(BIN_DIR)/rhenium-doctest$(EXE)
LSP_ANNOTATE_BIN := $(BIN_DIR)/rhenium-lsp-annotate$(EXE)

INSTALL_BINS := $(RHENIUMC_BIN) $(FMT_BIN) $(LSP_BIN) $(VERIFY_CERT_BIN) $(RDOC_BIN)
ifeq ($(ENABLE_C_IMPORT),1)
  INSTALL_BINS += $(C_IMPORT_BIN)
endif

# -------------------------------------------------------------------------
# Build-Time Host Builtins Generator (spec/builtins.def -> BuiltinsCatalog.inc)
# Compiled with HOSTCXX (defaults to CXX for native builds; override HOSTCXX=g++
# when cross-compiling). Note: full GNU Make bootstrap executes Stage-0/2 host
# compiler binaries to target cross-triples via `rheniumc --target=...`.
# -------------------------------------------------------------------------
$(GEN_BUILTINS_BIN): tools/gen_builtins.cpp $(CONFIG_STAMP) | $(BIN_DIR)
	$(call LOG,HOSTCXX,$<)
	$(Q)$(HOSTCXX) $(HOSTCXXFLAGS) "$<" -o "$@"

$(BUILTINS_CATALOG_INC): spec/builtins.def $(GEN_BUILTINS_BIN) | $(GENERATED_DIR)
	$(call LOG,GEN,$@)
	$(Q)"$(GEN_BUILTINS_BIN)" "$<" "$@"

# -------------------------------------------------------------------------
# Generic & Specialized C / C++ Object Rules
# -------------------------------------------------------------------------
$(OBJ_SRC_DIR)/%.o: src/%.cpp $(CONFIG_STAMP) | $(OBJ_SRC_DIR)
	$(call LOG,CXX,$<)
	$(Q)$(CXX) $(BASE_CPPFLAGS) $(BASE_CXXFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

# Explicit prerequisite edges for every object including BuiltinsCatalog.inc
# (directly or via src/StandardLibrary.h) so parallel `make -j` is 100% race-free.
$(OBJ_SRC_DIR)/Semantics.o: $(BUILTINS_CATALOG_INC)
$(OBJ_SRC_DIR)/VerificationIR.o: $(BUILTINS_CATALOG_INC)

# Isolated Proof Kernel objects (no LLVM/static-section pollution, zero gen_builtins dep)
$(OBJ_SRC_DIR)/ProofKernel.o: src/ProofKernel.cpp $(CONFIG_STAMP) | $(OBJ_SRC_DIR)
	$(call LOG,CXX,$<)
	$(Q)$(CXX) -Isrc $(PROOF_KERNEL_CXXFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

$(OBJ_SRC_DIR)/Source.o: src/Source.cpp $(CONFIG_STAMP) | $(OBJ_SRC_DIR)
	$(call LOG,CXX,$<)
	$(Q)$(CXX) -Isrc $(PROOF_KERNEL_CXXFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

$(OBJ_SRC_DIR)/rhenium-verify-cert-main.o: src/rhenium-verify-cert-main.cpp $(CONFIG_STAMP) | $(OBJ_SRC_DIR)
	$(call LOG,CXX,$<)
	$(Q)$(CXX) -Isrc $(PROOF_KERNEL_CXXFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

# LLVM C API headers (needed ONLY by codegen)
$(OBJ_SRC_DIR)/LLVMCodeGenerator.o: src/LLVMCodeGenerator.cpp $(BUILTINS_CATALOG_INC) $(CONFIG_STAMP) | require-llvm require-static-llvm $(OBJ_SRC_DIR)
	$(call LOG,CXX,$<)
	$(Q)$(CXX) $(BASE_CPPFLAGS) $(LLVM_CPPFLAGS) $(LLVM_STATIC_CPPFLAGS) $(BASE_CXXFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

$(OBJ_SRC_DIR)/LLVMDynamic.o: src/LLVMDynamic.cpp $(CONFIG_STAMP) | require-llvm require-static-llvm $(OBJ_SRC_DIR)
	$(call LOG,CXX,$<)
	$(Q)$(CXX) $(BASE_CPPFLAGS) $(LLVM_CPPFLAGS) $(LLVM_STATIC_CPPFLAGS) $(BASE_CXXFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

# Stage-1 generated C ABI header (needed ONLY by SmtBackendRhenium)
$(OBJ_SRC_DIR)/SmtBackendRhenium.o: src/SmtBackendRhenium.cpp $(_BUILD_DIR)/smt_stage1/rhenium_smt.h $(CONFIG_STAMP) | $(OBJ_SRC_DIR)
	$(call LOG,CXX,$<)
	$(Q)$(CXX) $(BASE_CPPFLAGS) -I$(_BUILD_DIR)/smt_stage1 $(BASE_CXXFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

# Verified Rhenium JSON C++17 wrapper (depends on libs/json generated rhenium_json.h)
$(OBJ_SRC_DIR)/Json.o: src/Json.cpp $(JSON_HEADER) libs/json/rhenium_json_constants.h $(CONFIG_STAMP) | $(OBJ_SRC_DIR)
	$(call LOG,CXX,$<)
	$(Q)$(CXX) $(BASE_CPPFLAGS) -I$(JSON_DIR) -Ilibs/json $(BASE_CXXFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

# LSP sources (backed by verified Rhenium::JsonValue — zero third-party JSON library)
$(OBJ_SRC_DIR)/LspSourceText.o: src/LspSourceText.cpp $(CONFIG_STAMP) | $(OBJ_SRC_DIR)
	$(call LOG,CXX,$<)
	$(Q)$(CXX) -Isrc $(BASE_CXXFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

$(OBJ_SRC_DIR)/LSP.o: src/LSP.cpp $(BUILTINS_CATALOG_INC) $(CONFIG_STAMP) | $(OBJ_SRC_DIR)
	$(call LOG,CXX,$<)
	$(Q)$(CXX) $(BASE_CPPFLAGS) $(BASE_CXXFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

# Optional libclang C header (needed ONLY by CImporter; explicit LIBCLANG_INCDIR takes precedence)
$(OBJ_SRC_DIR)/CImporter.o: src/CImporter.cpp $(CONFIG_STAMP) | require-libclang $(OBJ_SRC_DIR)
	$(call LOG,CXX,$<)
	$(Q)$(CXX) $(BASE_CPPFLAGS) $(LIBCLANG_CPPFLAGS) $(LLVM_CPPFLAGS) $(BASE_CXXFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

# Opt-in portable C11 OS runtime shim (`runtime/rhenium_os.c`, never linked by core-only targets)
$(OS_RUNTIME_OBJ): runtime/rhenium_os.c runtime/rhenium_os.h $(CONFIG_STAMP) | $(OBJ_SRC_DIR)
	$(call LOG,CC,$<)
	$(Q)$(CC) -Iruntime $(BASE_CFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

# -------------------------------------------------------------------------
# Static Libraries (strictly acyclic DAG, atomic archive replacement)
# -------------------------------------------------------------------------
$(PROOF_KERNEL_LIB): $(PROOF_KERNEL_OBJS) | $(LIB_DIR)
	$(call LOG,AR,$@)
	$(Q)rm -f "$@.tmp" && $(AR) $(ARFLAGS_DET) "$@.tmp" $^ && mv -f "$@.tmp" "$@"

$(SMT_COMMON_LIB): $(SMT_COMMON_OBJS) | $(LIB_DIR)
	$(call LOG,AR,$@)
	$(Q)rm -f "$@.tmp" && $(AR) $(ARFLAGS_DET) "$@.tmp" $^ && mv -f "$@.tmp" "$@"

$(FRONTEND_CORE_LIB): $(FRONTEND_CORE_OBJS) | $(LIB_DIR)
	$(call LOG,AR,$@)
	$(Q)rm -f "$@.tmp" && $(AR) $(ARFLAGS_DET) "$@.tmp" $^ && mv -f "$@.tmp" "$@"

$(SMT_BACKEND_LIB): $(SMT_BACKEND_OBJS) | $(LIB_DIR)
	$(call LOG,AR,$@)
	$(Q)rm -f "$@.tmp" && $(AR) $(ARFLAGS_DET) "$@.tmp" $^ && mv -f "$@.tmp" "$@"

$(TV_LIB): $(OBJ_SRC_DIR)/TranslationValidator.o | $(LIB_DIR)
	$(call LOG,AR,$@)
	$(Q)rm -f "$@.tmp" && $(AR) $(ARFLAGS_DET) "$@.tmp" $^ && mv -f "$@.tmp" "$@"

$(CODEGEN_LIB): $(OBJ_SRC_DIR)/LLVMCodeGenerator.o $(OBJ_SRC_DIR)/LLVMDynamic.o | $(LIB_DIR)
	$(call LOG,AR,$@)
	$(Q)rm -f "$@.tmp" && $(AR) $(ARFLAGS_DET) "$@.tmp" $^ && mv -f "$@.tmp" "$@"

$(COMPILER_LIB): $(OBJ_SRC_DIR)/Compiler.o | $(LIB_DIR)
	$(call LOG,AR,$@)
	$(Q)rm -f "$@.tmp" && $(AR) $(ARFLAGS_DET) "$@.tmp" $^ && mv -f "$@.tmp" "$@"

$(COMPILER_CLI_LIB): $(OBJ_SRC_DIR)/CompilerCLI.o | $(LIB_DIR)
	$(call LOG,AR,$@)
	$(Q)rm -f "$@.tmp" && $(AR) $(ARFLAGS_DET) "$@.tmp" $^ && mv -f "$@.tmp" "$@"

$(FMTTER_LIB): $(OBJ_SRC_DIR)/Formatter.o | $(LIB_DIR)
	$(call LOG,AR,$@)
	$(Q)rm -f "$@.tmp" && $(AR) $(ARFLAGS_DET) "$@.tmp" $^ && mv -f "$@.tmp" "$@"

$(FMTTER_CLI_LIB): $(OBJ_SRC_DIR)/FormatterCLI.o | $(LIB_DIR)
	$(call LOG,AR,$@)
	$(Q)rm -f "$@.tmp" && $(AR) $(ARFLAGS_DET) "$@.tmp" $^ && mv -f "$@.tmp" "$@"

$(LSP_LIB): $(OBJ_SRC_DIR)/LSP.o $(OBJ_SRC_DIR)/LspSourceText.o | $(LIB_DIR)
	$(call LOG,AR,$@)
	$(Q)rm -f "$@.tmp" && $(AR) $(ARFLAGS_DET) "$@.tmp" $^ && mv -f "$@.tmp" "$@"

$(C_IMPORTER_LIB): $(OBJ_SRC_DIR)/CImporter.o | $(LIB_DIR)
	$(call LOG,AR,$@)
	$(Q)rm -f "$@.tmp" && $(AR) $(ARFLAGS_DET) "$@.tmp" $^ && mv -f "$@.tmp" "$@"

$(OS_RUNTIME_LIB): $(OS_RUNTIME_OBJ) | $(LIB_DIR)
	$(call LOG,AR,$@)
	$(Q)rm -f "$@.tmp" && $(AR) $(ARFLAGS_DET) "$@.tmp" $^ && mv -f "$@.tmp" "$@"

$(JSON_CPP_LIB): $(OBJ_SRC_DIR)/Json.o | $(LIB_DIR)
	$(call LOG,AR,$@)
	$(Q)rm -f "$@.tmp" && $(AR) $(ARFLAGS_DET) "$@.tmp" $^ && mv -f "$@.tmp" "$@"

ifeq ($(HOST_OS),windows)
$(OBJ_SRC_DIR)/rhenium_win_res.o: packaging/windows/rhenium.rc packaging/windows/rhenium.manifest packaging/windows/rhenium.ico $(CONFIG_STAMP) | $(OBJ_SRC_DIR)
	$(call LOG,WINDRES,$<)
	$(Q)$(WINDRES) -I packaging/windows "$<" -O coff -o "$@"
endif

# -------------------------------------------------------------------------
# Standalone TCB Proof-Certificate Verifier (links ONLY librhenium_proof_kernel.a)
# -------------------------------------------------------------------------
$(VERIFY_CERT_BIN): $(OBJ_SRC_DIR)/rhenium-verify-cert-main.o $(PROOF_KERNEL_LIB) $(WINDOWS_RES_OBJ) | $(BIN_DIR)
	$(call LOG,LD,$@)
	$(Q)$(CXX) $(BASE_LDFLAGS) $^ -o "$@"

# -------------------------------------------------------------------------
# STAGE 0: Solver-Free Bootstrap Compiler (links SmtBackendNone.o; zero SMT solver)
# Always built at `STAGE0_OPT` (`-O2`) even when Stage 2 uses `-O0 -g` / `SANITIZE=1`.
# -------------------------------------------------------------------------
ifeq ($(STAGE0_SEPARATE),0)
STAGE0_LIBS := \
  $(COMPILER_CLI_LIB) $(COMPILER_LIB) $(CODEGEN_LIB) $(TV_LIB) \
  $(FRONTEND_CORE_LIB) $(STAGE0_SMT_OBJ) $(SMT_COMMON_LIB) $(PROOF_KERNEL_LIB)

# Schedule gen_builtins + heaviest Stage-0 libraries first while preserving exact left-to-right link order.
$(STAGE0_BIN): $(BUILTINS_CATALOG_INC) $(PROOF_KERNEL_LIB) $(FRONTEND_CORE_LIB) $(CODEGEN_LIB) $(SMT_COMMON_LIB) $(OBJ_SRC_DIR)/rheniumc-main.o $(STAGE0_LIBS) | require-static-llvm $(BIN_DIR)
	$(call LOG,LD,$@)
	$(Q)$(CXX) $(STAGE0_LDFLAGS) $(LLVM_CODEGEN_LDFLAGS) $(OBJ_SRC_DIR)/rheniumc-main.o $(STAGE0_LIBS) $(LLVM_CODEGEN_LDLIBS) -o "$@"
else
STAGE0_ALL_SRCS := \
  $(PROOF_KERNEL_SRCS) \
  $(FRONTEND_CORE_SRCS) \
  src/LLVMCodeGenerator.cpp \
  $(SMT_COMMON_SRCS) \
  src/TranslationValidator.cpp \
  src/Compiler.cpp \
  src/CompilerCLI.cpp \
  src/LLVMDynamic.cpp \
  src/SmtBackendNone.cpp \
  src/rheniumc-main.cpp
STAGE0_OBJS := $(patsubst src/%.cpp,$(OBJ_STAGE0_DIR)/%.o,$(STAGE0_ALL_SRCS))

$(OBJ_STAGE0_DIR)/%.o: src/%.cpp $(STAGE0_CONFIG_STAMP) | $(OBJ_STAGE0_DIR)
	$(call LOG,CXX[s0],$<)
	$(Q)$(CXX) $(BASE_CPPFLAGS) $(STAGE0_CXXFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

$(OBJ_STAGE0_DIR)/Semantics.o: $(BUILTINS_CATALOG_INC)
$(OBJ_STAGE0_DIR)/VerificationIR.o: $(BUILTINS_CATALOG_INC)

$(OBJ_STAGE0_DIR)/ProofKernel.o: src/ProofKernel.cpp $(STAGE0_CONFIG_STAMP) | $(OBJ_STAGE0_DIR)
	$(call LOG,CXX[s0],$<)
	$(Q)$(CXX) -Isrc $(STAGE0_PK_CXXFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

$(OBJ_STAGE0_DIR)/Source.o: src/Source.cpp $(STAGE0_CONFIG_STAMP) | $(OBJ_STAGE0_DIR)
	$(call LOG,CXX[s0],$<)
	$(Q)$(CXX) -Isrc $(STAGE0_PK_CXXFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

$(OBJ_STAGE0_DIR)/LLVMCodeGenerator.o: src/LLVMCodeGenerator.cpp $(BUILTINS_CATALOG_INC) $(STAGE0_CONFIG_STAMP) | require-llvm require-static-llvm $(OBJ_STAGE0_DIR)
	$(call LOG,CXX[s0],$<)
	$(Q)$(CXX) $(BASE_CPPFLAGS) $(LLVM_CPPFLAGS) $(LLVM_STATIC_CPPFLAGS) $(STAGE0_CXXFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

$(OBJ_STAGE0_DIR)/LLVMDynamic.o: src/LLVMDynamic.cpp $(STAGE0_CONFIG_STAMP) | require-llvm require-static-llvm $(OBJ_STAGE0_DIR)
	$(call LOG,CXX[s0],$<)
	$(Q)$(CXX) $(BASE_CPPFLAGS) $(LLVM_CPPFLAGS) $(LLVM_STATIC_CPPFLAGS) $(STAGE0_CXXFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

$(STAGE0_BIN): $(STAGE0_OBJS) $(STAGE0_CONFIG_STAMP) | require-static-llvm $(BIN_DIR)
	$(call LOG,LD[s0],$@)
	$(Q)$(CXX) $(STAGE0_LDFLAGS) $(LLVM_CODEGEN_LDFLAGS) $(STAGE0_OBJS) $(LLVM_CODEGEN_LDLIBS) -o "$@"
endif

# -------------------------------------------------------------------------
# Shared Missing-Output Phony Trigger (race-free incremental recovery on Make 3.81+)
# -------------------------------------------------------------------------
.PHONY: rhn-missing-output
rhn-missing-output:
	@true

# -------------------------------------------------------------------------
# Verified Rhenium SMT Solver Modules (12 src/smt/*.rhn modules in topological DAG)
# -------------------------------------------------------------------------
SMT_MODULES := \
  status wire sat_cdcl bv_aig bv_solver \
  bigint lia_simplex lia_eval lia_solver uf_array bool_solver entry

SMT_DEPS_status      :=
SMT_DEPS_bigint      :=
SMT_DEPS_wire        := status
SMT_DEPS_bv_aig      := status
SMT_DEPS_sat_cdcl    := status wire
SMT_DEPS_bool_solver := sat_cdcl status wire
SMT_DEPS_bv_solver   := bv_aig sat_cdcl status wire
SMT_DEPS_lia_simplex := bigint status wire
SMT_DEPS_lia_eval    := bigint bv_aig bv_solver lia_simplex sat_cdcl status wire
SMT_DEPS_lia_solver  := bigint bv_aig bv_solver lia_eval lia_simplex sat_cdcl status wire
SMT_DEPS_uf_array    := bigint bv_aig bv_solver lia_eval lia_simplex lia_solver sat_cdcl status wire
SMT_DEPS_entry       := bigint bool_solver bv_aig bv_solver lia_eval lia_simplex lia_solver sat_cdcl status uf_array wire

define DEFINE_SMT_STAGE_META
SMT_$(1)_DIR       := $(_BUILD_DIR)/smt_$(1)
SMT_$(1)_IFACE_DIR := $(_BUILD_DIR)/smt_$(1)/ifaces
SMT_$(1)_STAMPS    := $$(addprefix $$(SMT_$(1)_DIR)/smt.,$$(addsuffix .stamp,$$(SMT_MODULES)))
SMT_$(1)_OBJS      := $$(addprefix $$(SMT_$(1)_DIR)/smt.,$$(addsuffix .o,$$(SMT_MODULES)))
SMT_$(1)_IFACES    := $$(addprefix $$(SMT_$(1)_IFACE_DIR)/smt.,$$(addsuffix .rhi,$$(SMT_MODULES)))
SMT_$(1)_CERTS     := $$(addprefix $$(SMT_$(1)_DIR)/smt.,$$(addsuffix .rhcert,$$(SMT_MODULES)))
SMT_$(1)_HEADER    := $$(SMT_$(1)_DIR)/rhenium_smt.h
SMT_$(1)_ARCHIVE   := $$(SMT_$(1)_DIR)/$(2)

$$(SMT_$(1)_HEADER): $$(SMT_$(1)_DIR)/smt.entry.stamp
	$$(Q)test -f "$$(SMT_$(1)_DIR)/rhenium_smt.h.gen" && cp "$$(SMT_$(1)_DIR)/rhenium_smt.h.gen" "$$@.tmp" && mv -f "$$@.tmp" "$$@"

$$(SMT_$(1)_ARCHIVE): $$(SMT_$(1)_STAMPS) | $$(SMT_$(1)_DIR)
	$$(call LOG,AR[$(1)],$$@)
	$$(Q)rm -f "$$@.tmp" && $$(AR) $$(ARFLAGS_DET) "$$@.tmp" $$(SMT_$(1)_OBJS) && mv -f "$$@.tmp" "$$@"
endef

define DEFINE_SMT_MODULE
SMT_$(1)_$(2)_STAMP := $(SMT_$(1)_DIR)/smt.$(2).stamp
SMT_$(1)_$(2)_OUTS  := $(SMT_$(1)_DIR)/smt.$(2).o $(SMT_$(1)_IFACE_DIR)/smt.$(2).rhi $(SMT_$(1)_DIR)/smt.$(2).rhcert $(if $(filter entry,$(2)),$(SMT_$(1)_DIR)/rhenium_smt.h.gen)

ifneq ($$(wildcard $$(SMT_$(1)_$(2)_STAMP)),)
  ifneq ($$(words $$(wildcard $$(SMT_$(1)_$(2)_OUTS))),$$(words $$(SMT_$(1)_$(2)_OUTS)))
$$(SMT_$(1)_$(2)_STAMP): rhn-missing-output
  endif
endif

$$(SMT_$(1)_$(2)_STAMP): src/smt/$(2).rhn $(3) $(addprefix $(SMT_$(1)_DIR)/smt.,$(addsuffix .stamp,$(SMT_DEPS_$(2)))) | $(SMT_$(1)_DIR) $(SMT_$(1)_IFACE_DIR)
	$$(call LOG,RHN[$(1)],smt.$(2))
	$$(Q)rm -f "$$@" $(SMT_$(1)_DIR)/smt.$(2).o $(SMT_$(1)_IFACE_DIR)/smt.$(2).rhi $(SMT_$(1)_IFACE_DIR)/smt.$(2).rhidoc $(SMT_$(1)_DIR)/smt.$(2).rhcert $(if $(filter entry,$(2)),$(SMT_$(1)_DIR)/rhenium_smt.h.gen)
	$$(Q)RHENIUM_PROOF_CACHE= $(3) -O2 --smt-solver=$(4) --no-abort-alloc $(5) \
		-I "$(SMT_$(1)_IFACE_DIR)" \
		--emit-obj="$(SMT_$(1)_DIR)/smt.$(2).o" \
		--emit-interface="$(SMT_$(1)_IFACE_DIR)/smt.$(2).rhi" \
		--emit-certificate="$(SMT_$(1)_DIR)/smt.$(2).rhcert" \
		$(if $(filter entry,$(2)),--emit-header="$(SMT_$(1)_DIR)/rhenium_smt.h.gen") \
		"$$<" || { rm -f "$$@" $(SMT_$(1)_DIR)/smt.$(2).o $(SMT_$(1)_IFACE_DIR)/smt.$(2).rhi $(SMT_$(1)_IFACE_DIR)/smt.$(2).rhidoc $(SMT_$(1)_DIR)/smt.$(2).rhcert $(if $(filter entry,$(2)),$(SMT_$(1)_DIR)/rhenium_smt.h.gen); exit 1; }
	$$(Q)for f in $$(SMT_$(1)_$(2)_OUTS); do test -f "$$$$f" || { printf 'ERROR: expected SMT output missing: %s\n' "$$$$f" >&2; exit 1; }; done
	$$(Q)touch "$$@"
endef

# Stage 1: solver-free seed compiles src/smt/*.rhn -> librhenium_smt.a + rhenium_smt.h
$(eval $(call DEFINE_SMT_STAGE_META,stage1,librhenium_smt.a))
$(foreach m,$(SMT_MODULES),$(eval $(call DEFINE_SMT_MODULE,stage1,$(m),$(STAGE0_BIN),none,--allow-prover-steps)))

# Stage 2: final rheniumc recompiles src/smt/*.rhn with --smt-solver=none (fixed-point check)
$(eval $(call DEFINE_SMT_STAGE_META,stage2,librhenium_smt_stage2.a))
$(foreach m,$(SMT_MODULES),$(eval $(call DEFINE_SMT_MODULE,stage2,$(m),$(RHENIUMC_BIN),none,--allow-prover-steps)))

# Stage 4: final rheniumc self-verifies src/smt/*.rhn with --smt-solver=rhenium --minimal-tcb --verify-translation
$(eval $(call DEFINE_SMT_STAGE_META,stage4,librhenium_smt_stage4.a))
$(foreach m,$(SMT_MODULES),$(eval $(call DEFINE_SMT_MODULE,stage4,$(m),$(RHENIUMC_BIN),rhenium,--minimal-tcb --verify-translation)))

# -------------------------------------------------------------------------
# STAGE 2A: Compiler, Formatter, and C-Importer (no dependency on std/ or libs/json/)
# -------------------------------------------------------------------------
FRONTEND_LIBS     := $(FRONTEND_CORE_LIB) $(SMT_BACKEND_LIB) $(SMT_COMMON_LIB) $(PROOF_KERNEL_LIB) $(SMT_stage1_ARCHIVE)
TV_LIBS           := $(TV_LIB) $(FRONTEND_LIBS)
CODEGEN_LIBS      := $(CODEGEN_LIB) $(TV_LIBS)
COMPILER_LIBS     := $(COMPILER_LIB) $(CODEGEN_LIBS)
COMPILER_CLI_LIBS := $(COMPILER_CLI_LIB) $(COMPILER_LIBS)
FMTTER_LIBS       := $(FMTTER_LIB) $(FRONTEND_LIBS)
FMTTER_CLI_LIBS   := $(FMTTER_CLI_LIB) $(FMTTER_LIBS)
LSP_LIBS          := $(LSP_LIB) $(FMTTER_LIBS) $(JSON_LIBS)
C_IMPORTER_LIBS   := $(C_IMPORTER_LIB) $(FRONTEND_LIBS)

# Schedule Stage-1 SMT archive first so `rheniumc_stage0` starts compiling at t=0.
$(RHENIUMC_BIN): $(SMT_stage1_ARCHIVE) $(OBJ_SRC_DIR)/rheniumc-main.o $(COMPILER_CLI_LIBS) $(WINDOWS_RES_OBJ) | require-static-llvm $(BIN_DIR)
	$(call LOG,LD,$@)
	$(Q)$(CXX) $(BASE_LDFLAGS) $(LLVM_CODEGEN_LDFLAGS) $(OBJ_SRC_DIR)/rheniumc-main.o $(COMPILER_CLI_LIBS) $(WINDOWS_RES_OBJ) $(LLVM_CODEGEN_LDLIBS) -o "$@"

$(FMT_BIN): $(OBJ_SRC_DIR)/rhenium-fmt-main.o $(FMTTER_CLI_LIBS) $(WINDOWS_RES_OBJ) | $(BIN_DIR)
	$(call LOG,LD,$@)
	$(Q)$(CXX) $(BASE_LDFLAGS) $^ -o "$@"

$(C_IMPORT_BIN): $(OBJ_SRC_DIR)/rhenium-c-import-main.o $(C_IMPORTER_LIBS) $(WINDOWS_RES_OBJ) | $(BIN_DIR)
	$(call LOG,LD,$@)
	$(Q)$(CXX) $(BASE_LDFLAGS) $(LIBCLANG_RPATH) $^ $(DL_LIBS) -o "$@"

# -------------------------------------------------------------------------
# STANDARD LIBRARY (`std.*`: 6 freestanding modules + 2 opt-in hosted modules)
# All 8 modules verified with `--smt-solver=rhenium --minimal-tcb --verify-translation`.
# Archives stay explicitly split (`librhenium_std_core.a`, `librhenium_std_hosted.a`,
# `librhenium_os_runtime.a`) so freestanding targets never link OS code.
# -------------------------------------------------------------------------
STD_CORE_MODULES   := span ascii math utf8 buf fmt
STD_HOSTED_MODULES := io os
STD_ALL_MODULES    := $(STD_CORE_MODULES) $(STD_HOSTED_MODULES)

STD_SRC_span  := std/span.rhn
STD_SRC_ascii := std/ascii.rhn
STD_SRC_math  := std/math.rhn
STD_SRC_utf8  := std/utf8.rhn
STD_SRC_buf   := std/buf.rhn
STD_SRC_fmt   := std/fmt.rhn
STD_SRC_io    := std/io.rhn
STD_SRC_os    := std/os.rhn

STD_MOD_span  := std.span
STD_MOD_ascii := std.ascii
STD_MOD_math  := std.math
STD_MOD_utf8  := std.utf8
STD_MOD_buf   := std.buf
STD_MOD_fmt   := std.fmt
STD_MOD_io    := std.io
STD_MOD_os    := std.os

STD_DEPS_span  :=
STD_DEPS_ascii :=
STD_DEPS_math  :=
STD_DEPS_utf8  :=
STD_DEPS_buf   := span
STD_DEPS_fmt   := buf span
STD_DEPS_io    :=
STD_DEPS_os    :=

STD_CORE_STAMPS   := $(foreach m,$(STD_CORE_MODULES),$(STD_DIR)/$(STD_MOD_$(m)).stamp)
STD_CORE_OBJS     := $(foreach m,$(STD_CORE_MODULES),$(STD_DIR)/$(STD_MOD_$(m)).o)
STD_HOSTED_STAMPS := $(foreach m,$(STD_HOSTED_MODULES),$(STD_DIR)/$(STD_MOD_$(m)).stamp)
STD_HOSTED_OBJS   := $(foreach m,$(STD_HOSTED_MODULES),$(STD_DIR)/$(STD_MOD_$(m)).o)
STD_STAMPS        := $(STD_CORE_STAMPS) $(STD_HOSTED_STAMPS)
STD_CERTS         := $(foreach m,$(STD_ALL_MODULES),$(STD_DIR)/$(STD_MOD_$(m)).rhcert)

define DEFINE_STD_MODULE
STD_$(1)_MOD   := $(STD_MOD_$(1))
STD_$(1)_STAMP := $(STD_DIR)/$(STD_MOD_$(1)).stamp
STD_$(1)_OUTS  := $(STD_DIR)/$(STD_MOD_$(1)).o $(STD_IFACE_DIR)/$(STD_MOD_$(1)).rhi $(STD_DIR)/$(STD_MOD_$(1)).rhcert

ifneq ($$(wildcard $$(STD_$(1)_STAMP)),)
  ifneq ($$(words $$(wildcard $$(STD_$(1)_OUTS))),$$(words $$(STD_$(1)_OUTS)))
$$(STD_$(1)_STAMP): rhn-missing-output
  endif
endif

$$(STD_$(1)_STAMP): $(STD_SRC_$(1)) $(RHENIUMC_BIN) $(foreach d,$(STD_DEPS_$(1)),$(STD_DIR)/$(STD_MOD_$(d)).stamp) | $(STD_DIR) $(STD_IFACE_DIR)
	$$(call LOG,RHN[std],$(STD_MOD_$(1)))
	$$(Q)rm -f "$$@" $(STD_DIR)/$(STD_MOD_$(1)).o $(STD_IFACE_DIR)/$(STD_MOD_$(1)).rhi $(STD_IFACE_DIR)/$(STD_MOD_$(1)).rhidoc $(STD_DIR)/$(STD_MOD_$(1)).rhcert
	$$(Q)RHENIUM_PROOF_CACHE= $(RHENIUMC_BIN) -O2 --smt-solver=rhenium --no-abort-alloc --minimal-tcb --verify-translation \
		-I "$(STD_IFACE_DIR)" \
		--emit-obj="$(STD_DIR)/$(STD_MOD_$(1)).o" \
		--emit-interface="$(STD_IFACE_DIR)/$(STD_MOD_$(1)).rhi" \
		--emit-certificate="$(STD_DIR)/$(STD_MOD_$(1)).rhcert" \
		"$$<" || { rm -f "$$@" $(STD_DIR)/$(STD_MOD_$(1)).o $(STD_IFACE_DIR)/$(STD_MOD_$(1)).rhi $(STD_IFACE_DIR)/$(STD_MOD_$(1)).rhidoc $(STD_DIR)/$(STD_MOD_$(1)).rhcert; exit 1; }
	$$(Q)for f in $$(STD_$(1)_OUTS); do test -f "$$$$f" || { printf 'ERROR: expected std output missing: %s\n' "$$$$f" >&2; exit 1; }; done
	$$(Q)touch "$$@"
endef

$(foreach m,$(STD_ALL_MODULES),$(eval $(call DEFINE_STD_MODULE,$(m))))

$(STD_CORE_LIB): $(STD_CORE_STAMPS) | $(LIB_DIR)
	$(call LOG,AR[std],$@)
	$(Q)rm -f "$@.tmp" && $(AR) $(ARFLAGS_DET) "$@.tmp" $(STD_CORE_OBJS) && mv -f "$@.tmp" "$@"

$(STD_HOSTED_LIB): $(STD_HOSTED_STAMPS) | $(LIB_DIR)
	$(call LOG,AR[std],$@)
	$(Q)rm -f "$@.tmp" && $(AR) $(ARFLAGS_DET) "$@.tmp" $(STD_HOSTED_OBJS) && mv -f "$@.tmp" "$@"

# -------------------------------------------------------------------------
# VERIFIED RHENIUM JSON LIBRARY (`libs/json/*` -> `librhenium_json.a` + `rhenium_json.h`)
# All 3 modules verified with `--smt-solver=rhenium --minimal-tcb --verify-translation`.
# -------------------------------------------------------------------------
JSON_MODULES := string number codec

JSON_STD_DEPS_string := buf utf8 span
JSON_STD_DEPS_number := buf fmt span
JSON_STD_DEPS_codec  := buf span
JSON_MOD_DEPS_string :=
JSON_MOD_DEPS_number :=
JSON_MOD_DEPS_codec  := string number

JSON_STAMPS := $(foreach m,$(JSON_MODULES),$(JSON_DIR)/json.$(m).stamp)
JSON_OBJS   := $(foreach m,$(JSON_MODULES),$(JSON_DIR)/json.$(m).o)
JSON_CERTS  := $(foreach m,$(JSON_MODULES),$(JSON_DIR)/json.$(m).rhcert)

define DEFINE_JSON_MODULE
JSON_$(1)_STAMP := $(JSON_DIR)/json.$(1).stamp
JSON_$(1)_OUTS  := $(JSON_DIR)/json.$(1).o $(JSON_IFACE_DIR)/json.$(1).rhi $(JSON_DIR)/json.$(1).rhcert $(if $(filter codec,$(1)),$(JSON_DIR)/rhenium_json.h.gen)

ifneq ($$(wildcard $$(JSON_$(1)_STAMP)),)
  ifneq ($$(words $$(wildcard $$(JSON_$(1)_OUTS))),$$(words $$(JSON_$(1)_OUTS)))
$$(JSON_$(1)_STAMP): rhn-missing-output
  endif
endif

$$(JSON_$(1)_STAMP): libs/json/$(1).rhn $(RHENIUMC_BIN) $(foreach d,$(JSON_STD_DEPS_$(1)),$(STD_DIR)/$(STD_MOD_$(d)).stamp) $(foreach d,$(JSON_MOD_DEPS_$(1)),$(JSON_DIR)/json.$(d).stamp) | $(JSON_DIR) $(JSON_IFACE_DIR)
	$$(call LOG,RHN[json],json.$(1))
	$$(Q)rm -f "$$@" $(JSON_DIR)/json.$(1).o $(JSON_IFACE_DIR)/json.$(1).rhi $(JSON_IFACE_DIR)/json.$(1).rhidoc $(JSON_DIR)/json.$(1).rhcert $(if $(filter codec,$(1)),$(JSON_DIR)/rhenium_json.h.gen)
	$$(Q)RHENIUM_PROOF_CACHE= $(RHENIUMC_BIN) -O2 --smt-solver=rhenium --no-abort-alloc --minimal-tcb --verify-translation \
		-I "$(STD_IFACE_DIR)" -I "$(JSON_IFACE_DIR)" \
		--emit-obj="$(JSON_DIR)/json.$(1).o" \
		--emit-interface="$(JSON_IFACE_DIR)/json.$(1).rhi" \
		--emit-certificate="$(JSON_DIR)/json.$(1).rhcert" \
		$(if $(filter codec,$(1)),--emit-header="$(JSON_DIR)/rhenium_json.h.gen") \
		"$$<" || { rm -f "$$@" $(JSON_DIR)/json.$(1).o $(JSON_IFACE_DIR)/json.$(1).rhi $(JSON_IFACE_DIR)/json.$(1).rhidoc $(JSON_DIR)/json.$(1).rhcert $(if $(filter codec,$(1)),$(JSON_DIR)/rhenium_json.h.gen); exit 1; }
	$$(Q)for f in $$(JSON_$(1)_OUTS); do test -f "$$$$f" || { printf 'ERROR: expected json output missing: %s\n' "$$$$f" >&2; exit 1; }; done
	$$(Q)touch "$$@"
endef

$(foreach m,$(JSON_MODULES),$(eval $(call DEFINE_JSON_MODULE,$(m))))

$(JSON_HEADER): $(JSON_DIR)/json.codec.stamp
	$(Q)test -f "$(JSON_DIR)/rhenium_json.h.gen" && cp "$(JSON_DIR)/rhenium_json.h.gen" "$@.tmp" && mv -f "$@.tmp" "$@"

$(JSON_ARCHIVE): $(JSON_STAMPS) | $(JSON_DIR)
	$(call LOG,AR[json],$@)
	$(Q)rm -f "$@.tmp" && $(AR) $(ARFLAGS_DET) "$@.tmp" $(JSON_OBJS) && mv -f "$@.tmp" "$@"

# -------------------------------------------------------------------------
# STAGE 2B: Language Server (`rhenium-lsp`, backed by verified `Rhenium::JsonValue`)
# -------------------------------------------------------------------------
$(LSP_BIN): $(OBJ_SRC_DIR)/rhenium-lsp-main.o $(LSP_LIBS) $(WINDOWS_RES_OBJ) | $(BIN_DIR)
	$(call LOG,LD,$@)
	$(Q)$(CXX) $(BASE_LDFLAGS) $^ -o "$@"

# -------------------------------------------------------------------------
# 100%-RHENIUM `rhenium-doc` (8 Rhenium modules + `json.string.o` + `std.*` + `rhenium_os.c`)
# Reuses already-built verified `std.*` and `json.string` modules with zero duplicate builds.
# -------------------------------------------------------------------------
RDOC_MODULES := buf highlight annotations markdown builtins extract site main

RDOC_SRC_buf         := tools/rhenium-doc/src/doc_buf.rhn
RDOC_SRC_highlight   := tools/rhenium-doc/src/rhn_highlight.rhn
RDOC_SRC_annotations := tools/rhenium-doc/src/annotations.rhn
RDOC_SRC_markdown    := tools/rhenium-doc/src/md_parser.rhn
RDOC_SRC_builtins    := tools/rhenium-doc/src/builtins_parser.rhn
RDOC_SRC_extract     := tools/rhenium-doc/src/rhn_doc_extract.rhn
RDOC_SRC_site        := tools/rhenium-doc/src/doc_site.rhn
RDOC_SRC_main        := tools/rhenium-doc/src/main.rhn

RDOC_DEPS_buf         :=
RDOC_DEPS_highlight   := buf
RDOC_DEPS_annotations := buf highlight
RDOC_DEPS_markdown    := buf highlight annotations
RDOC_DEPS_builtins    := buf highlight annotations markdown
RDOC_DEPS_extract     := buf highlight markdown
RDOC_DEPS_site        := buf annotations builtins extract highlight markdown
RDOC_DEPS_main        := buf annotations site

RDOC_EXTRA_DEPS_buf         := $(JSON_DIR)/json.string.stamp $(STD_DIR)/std.ascii.stamp $(STD_DIR)/std.buf.stamp $(STD_DIR)/std.fmt.stamp $(STD_DIR)/std.span.stamp
RDOC_EXTRA_DEPS_annotations := $(JSON_DIR)/json.string.stamp $(STD_DIR)/std.buf.stamp $(STD_DIR)/std.span.stamp
RDOC_EXTRA_DEPS_main        := $(STD_DIR)/std.ascii.stamp $(STD_DIR)/std.buf.stamp $(STD_DIR)/std.fmt.stamp $(STD_DIR)/std.span.stamp $(STD_DIR)/std.utf8.stamp $(STD_DIR)/std.io.stamp $(STD_DIR)/std.os.stamp

RDOC_STAMPS := $(foreach m,$(RDOC_MODULES),$(RDOC_DIR)/rdoc.$(m).stamp)
RDOC_OBJS   := $(foreach m,$(RDOC_MODULES),$(RDOC_DIR)/rdoc.$(m).o)

define DEFINE_RDOC_MODULE
RDOC_$(1)_STAMP := $(RDOC_DIR)/rdoc.$(1).stamp
RDOC_$(1)_OUTS  := $(RDOC_DIR)/rdoc.$(1).o $(if $(filter main,$(1)),,$(RDOC_IFACE_DIR)/rdoc.$(1).rhi)

ifneq ($$(wildcard $$(RDOC_$(1)_STAMP)),)
  ifneq ($$(words $$(wildcard $$(RDOC_$(1)_OUTS))),$$(words $$(RDOC_$(1)_OUTS)))
$$(RDOC_$(1)_STAMP): rhn-missing-output
  endif
endif

$$(RDOC_$(1)_STAMP): $(RDOC_SRC_$(1)) $(RHENIUMC_BIN) $(foreach d,$(RDOC_DEPS_$(1)),$(RDOC_DIR)/rdoc.$(d).stamp) $(RDOC_EXTRA_DEPS_$(1)) | $(RDOC_DIR) $(RDOC_IFACE_DIR)
	$$(call LOG,RHN[doc],rdoc.$(1))
	$$(Q)rm -f "$$@" $(RDOC_DIR)/rdoc.$(1).o $(if $(filter main,$(1)),,$(RDOC_IFACE_DIR)/rdoc.$(1).rhi $(RDOC_IFACE_DIR)/rdoc.$(1).rhidoc)
	$$(Q)RHENIUM_PROOF_CACHE= $(RHENIUMC_BIN) -O2 -g --smt-solver=rhenium --no-abort-alloc --verify-translation \
		-I "$(STD_IFACE_DIR)" -I "$(JSON_IFACE_DIR)" -I "$(RDOC_IFACE_DIR)" \
		--emit-obj="$(RDOC_DIR)/rdoc.$(1).o" \
		$(if $(filter main,$(1)),,--emit-interface="$(RDOC_IFACE_DIR)/rdoc.$(1).rhi") \
		"$$<" || { rm -f "$$@" $(RDOC_DIR)/rdoc.$(1).o $(if $(filter main,$(1)),,$(RDOC_IFACE_DIR)/rdoc.$(1).rhi $(RDOC_IFACE_DIR)/rdoc.$(1).rhidoc); exit 1; }
	$$(Q)for f in $$(RDOC_$(1)_OUTS); do test -f "$$$$f" || { printf 'ERROR: expected rdoc output missing: %s\n' "$$$$f" >&2; exit 1; }; done
	$$(Q)touch "$$@"
endef

$(foreach m,$(RDOC_MODULES),$(eval $(call DEFINE_RDOC_MODULE,$(m))))

$(RDOC_BIN): $(RDOC_STAMPS) $(JSON_DIR)/json.string.stamp $(STD_HOSTED_LIB) $(STD_CORE_LIB) $(OS_RUNTIME_LIB) $(WINDOWS_RES_OBJ) | $(BIN_DIR)
	$(call LOG,LD,$@)
	$(Q)$(CC) $(SAN_FLAGS) $(DARWIN_STACK_LDFLAGS) $(WINDOWS_STACK_LDFLAGS) $(LDFLAGS) $(EXTRA_LDFLAGS) $(RDOC_OBJS) $(JSON_DIR)/json.string.o $(STD_HOSTED_LIB) $(STD_CORE_LIB) $(OS_RUNTIME_LIB) $(WINDOWS_RES_OBJ) -o "$@"

# -------------------------------------------------------------------------
# Zero-Python C++17 Doctest Runner (`tools/rhenium_doctest.cpp`)
# -------------------------------------------------------------------------
$(OBJ_TOOL_DIR)/rhenium_doctest.o: tools/rhenium_doctest.cpp $(CONFIG_STAMP) | $(OBJ_TOOL_DIR)
	$(call LOG,CXX[tool],$<)
	$(Q)$(CXX) $(BASE_CPPFLAGS) $(BASE_CXXFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

$(DOCTEST_BIN): $(OBJ_TOOL_DIR)/rhenium_doctest.o $(JSON_LIBS) $(WINDOWS_RES_OBJ) | $(BIN_DIR)
	$(call LOG,LD[tool],$@)
	$(Q)$(CXX) $(BASE_LDFLAGS) $^ -o "$@"

# -------------------------------------------------------------------------
# Zero-Python C++17 Static LSP Hover Annotator (`tools/rhenium_lsp_annotate.cpp`)
# -------------------------------------------------------------------------
$(OBJ_TOOL_DIR)/rhenium_lsp_annotate.o: tools/rhenium_lsp_annotate.cpp $(CONFIG_STAMP) | $(OBJ_TOOL_DIR)
	$(call LOG,CXX[tool],$<)
	$(Q)$(CXX) $(BASE_CPPFLAGS) $(BASE_CXXFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

$(LSP_ANNOTATE_BIN): $(OBJ_TOOL_DIR)/rhenium_lsp_annotate.o $(JSON_LIBS) $(WINDOWS_RES_OBJ) | $(BIN_DIR)
	$(call LOG,LD[tool],$@)
	$(Q)$(CXX) $(BASE_LDFLAGS) $^ -o "$@"

# -------------------------------------------------------------------------
# Test Bridges for `std_core_test` and `std_io_os_test`
# -------------------------------------------------------------------------
STD_CORE_BRIDGE_STAMP  := $(TEST_BRIDGE_DIR)/std_core_test_bridge.stamp
STD_CORE_BRIDGE_OBJ    := $(TEST_BRIDGE_DIR)/std_core_test_bridge.o
STD_CORE_BRIDGE_LIB    := $(TEST_BRIDGE_DIR)/libstd_core_test_bridge.a
STD_CORE_BRIDGE_HEADER := $(TEST_BRIDGE_DIR)/std_core_test_bridge.h
STD_CORE_BRIDGE_OUTS   := $(STD_CORE_BRIDGE_OBJ) $(TEST_BRIDGE_DIR)/std_core_test_bridge.h.gen

ifneq ($(wildcard $(STD_CORE_BRIDGE_STAMP)),)
  ifneq ($(words $(wildcard $(STD_CORE_BRIDGE_OUTS))),$(words $(STD_CORE_BRIDGE_OUTS)))
$(STD_CORE_BRIDGE_STAMP): rhn-missing-output
  endif
endif

$(STD_CORE_BRIDGE_STAMP): tests/std_core_test_bridge.rhn $(RHENIUMC_BIN) $(STD_CORE_STAMPS) | $(TEST_BRIDGE_DIR)
	$(call LOG,RHN[test],std_core_test_bridge)
	$(Q)rm -f "$@" $(STD_CORE_BRIDGE_OBJ) $(TEST_BRIDGE_DIR)/std_core_test_bridge.h.gen
	$(Q)RHENIUM_PROOF_CACHE= $(RHENIUMC_BIN) -O2 --smt-solver=rhenium --no-abort-alloc --minimal-tcb --verify-translation \
		-I "$(STD_IFACE_DIR)" \
		--emit-obj="$(STD_CORE_BRIDGE_OBJ)" \
		--emit-header="$(TEST_BRIDGE_DIR)/std_core_test_bridge.h.gen" \
		"$<" || { rm -f "$@" $(STD_CORE_BRIDGE_OBJ) $(TEST_BRIDGE_DIR)/std_core_test_bridge.h.gen; exit 1; }
	$(Q)for f in $(STD_CORE_BRIDGE_OUTS); do test -f "$$f" || { printf 'ERROR: expected bridge output missing: %s\n' "$$f" >&2; exit 1; }; done
	$(Q)touch "$@"

$(STD_CORE_BRIDGE_HEADER): $(STD_CORE_BRIDGE_STAMP)
	$(Q)test -f "$(TEST_BRIDGE_DIR)/std_core_test_bridge.h.gen" && cp "$(TEST_BRIDGE_DIR)/std_core_test_bridge.h.gen" "$@.tmp" && mv -f "$@.tmp" "$@"

$(STD_CORE_BRIDGE_LIB): $(STD_CORE_BRIDGE_STAMP) | $(TEST_BRIDGE_DIR)
	$(call LOG,AR[test],$@)
	$(Q)rm -f "$@.tmp" && $(AR) $(ARFLAGS_DET) "$@.tmp" $(STD_CORE_BRIDGE_OBJ) && mv -f "$@.tmp" "$@"

STD_IO_OS_BRIDGE_STAMP  := $(TEST_BRIDGE_DIR)/std_io_os_test_bridge.stamp
STD_IO_OS_BRIDGE_OBJ    := $(TEST_BRIDGE_DIR)/std_io_os_test_bridge.o
STD_IO_OS_BRIDGE_LIB    := $(TEST_BRIDGE_DIR)/libstd_io_os_test_bridge.a
STD_IO_OS_BRIDGE_HEADER := $(TEST_BRIDGE_DIR)/std_io_os_test_bridge.h
STD_IO_OS_BRIDGE_OUTS   := $(STD_IO_OS_BRIDGE_OBJ) $(TEST_BRIDGE_DIR)/std_io_os_test_bridge.h.gen

ifneq ($(wildcard $(STD_IO_OS_BRIDGE_STAMP)),)
  ifneq ($(words $(wildcard $(STD_IO_OS_BRIDGE_OUTS))),$(words $(STD_IO_OS_BRIDGE_OUTS)))
$(STD_IO_OS_BRIDGE_STAMP): rhn-missing-output
  endif
endif

$(STD_IO_OS_BRIDGE_STAMP): tests/std_io_os_test_bridge.rhn $(RHENIUMC_BIN) $(STD_HOSTED_STAMPS) | $(TEST_BRIDGE_DIR)
	$(call LOG,RHN[test],std_io_os_test_bridge)
	$(Q)rm -f "$@" $(STD_IO_OS_BRIDGE_OBJ) $(TEST_BRIDGE_DIR)/std_io_os_test_bridge.h.gen
	$(Q)RHENIUM_PROOF_CACHE= $(RHENIUMC_BIN) -O2 --smt-solver=rhenium --no-abort-alloc --minimal-tcb --verify-translation \
		-I "$(STD_IFACE_DIR)" \
		--emit-obj="$(STD_IO_OS_BRIDGE_OBJ)" \
		--emit-header="$(TEST_BRIDGE_DIR)/std_io_os_test_bridge.h.gen" \
		"$<" || { rm -f "$@" $(STD_IO_OS_BRIDGE_OBJ) $(TEST_BRIDGE_DIR)/std_io_os_test_bridge.h.gen; exit 1; }
	$(Q)for f in $(STD_IO_OS_BRIDGE_OUTS); do test -f "$$f" || { printf 'ERROR: expected bridge output missing: %s\n' "$$f" >&2; exit 1; }; done
	$(Q)touch "$@"

$(STD_IO_OS_BRIDGE_HEADER): $(STD_IO_OS_BRIDGE_STAMP)
	$(Q)test -f "$(TEST_BRIDGE_DIR)/std_io_os_test_bridge.h.gen" && cp "$(TEST_BRIDGE_DIR)/std_io_os_test_bridge.h.gen" "$@.tmp" && mv -f "$@.tmp" "$@"

$(STD_IO_OS_BRIDGE_LIB): $(STD_IO_OS_BRIDGE_STAMP) | $(TEST_BRIDGE_DIR)
	$(call LOG,AR[test],$@)
	$(Q)rm -f "$@.tmp" && $(AR) $(ARFLAGS_DET) "$@.tmp" $(STD_IO_OS_BRIDGE_OBJ) && mv -f "$@.tmp" "$@"

# -------------------------------------------------------------------------
# Pure C11 OS Runtime API Test (`tests/rhenium_os_c11_api_test.c`)
# -------------------------------------------------------------------------
$(OBJ_TEST_DIR)/rhenium_os_c11_api_test.o: tests/rhenium_os_c11_api_test.c runtime/rhenium_os.h $(CONFIG_STAMP) | $(OBJ_TEST_DIR)
	$(call LOG,CC[test],$<)
	$(Q)$(CC) -std=c11 $(MODE_FLAGS) -Wall -Wextra -Wpedantic -Werror $(SAN_FLAGS) -Iruntime $(CFLAGS) $(EXTRA_CFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

$(TEST_BIN_DIR)/rhenium_os_c11_api_test$(EXE): $(OBJ_TEST_DIR)/rhenium_os_c11_api_test.o $(OS_RUNTIME_LIB) | $(TEST_BIN_DIR)
	$(call LOG,LD[test],$@)
	$(Q)$(CC) $(SAN_FLAGS) $(LDFLAGS) $(EXTRA_LDFLAGS) $^ -o "$@"

.PHONY: test-rhenium_os_c11_api_test
test-rhenium_os_c11_api_test: $(TEST_BIN_DIR)/rhenium_os_c11_api_test$(EXE) | $(TEST_LOG_DIR)
	$(Q)if "$(TEST_BIN_DIR)/rhenium_os_c11_api_test$(EXE)" >"$(TEST_LOG_DIR)/rhenium_os_c11_api_test.log" 2>&1; then \
		printf '  PASS    %-38s %s\n' "rhenium_os_c11_api_test" "[  PASSED  ] 1 test (strict C11)"; \
	else \
		printf '  FAIL    %s\n' "rhenium_os_c11_api_test" >&2; \
		cat "$(TEST_LOG_DIR)/rhenium_os_c11_api_test.log" >&2; \
		exit 1; \
	fi

# -------------------------------------------------------------------------
# GoogleTest Discovery (used ONLY by test/check/compile_commands targets;
# never required or probed during `make` / `make all` / `make stage0`)
# -------------------------------------------------------------------------
GTEST_MODE      := none
GTEST_SRC_ROOT  :=
GTEST_CPPFLAGS  :=
GTEST_LDFLAGS   :=
GTEST_LDLIBS    :=
GTEST_DEP_LIBS  :=

ifeq ($(NEED_GTEST),1)
  ifneq ($(strip $(GTEST_DIR)),)
    ifneq ($(wildcard $(GTEST_DIR)/googletest/src/gtest-all.cc),)
      GTEST_MODE     := source
      GTEST_SRC_ROOT := $(GTEST_DIR)/googletest
    else ifneq ($(wildcard $(GTEST_DIR)/src/gtest-all.cc),)
      GTEST_MODE     := source
      GTEST_SRC_ROOT := $(GTEST_DIR)
    else ifneq ($(wildcard $(GTEST_DIR)/include/gtest/gtest.h),)
      GTEST_PREFIX_LIB := $(strip $(shell \
        for d in "$(GTEST_DIR)/lib64" "$(GTEST_DIR)/lib"; do \
          if [ -f "$$d/libgtest_main.a" ] || [ -f "$$d/libgtest_main.so" ] || [ -f "$$d/libgtest_main.dylib" ] || [ -f "$$d/libgtest_main.dll.a" ]; then \
            printf '%s\n' "$$d"; break; \
          fi; \
        done))
      ifneq ($(GTEST_PREFIX_LIB),)
        GTEST_MODE     := prefix
        GTEST_CPPFLAGS := $(call ISYSTEM_IF_NON_SYS,$(GTEST_DIR)/include)
        GTEST_LDFLAGS  := -L$(GTEST_PREFIX_LIB) $(if $(filter-out /usr/lib /usr/lib64,$(GTEST_PREFIX_LIB)),$(call RPATH_FLAG,$(GTEST_PREFIX_LIB)))
        GTEST_LDLIBS   := -lgtest_main -lgtest
      else
        GTEST_MODE     := invalid_dir
      endif
    else
      GTEST_MODE     := invalid_dir
    endif
  else ifneq ($(wildcard .deps/googletest/googletest/src/gtest-all.cc),)
    GTEST_MODE     := source
    GTEST_SRC_ROOT := .deps/googletest/googletest
  else ifeq ($(shell pkg-config --exists gtest_main 2>/dev/null && echo 1),1)
    GTEST_MODE     := pkgconfig
    GTEST_RAW_CF   := $(shell pkg-config --cflags gtest_main 2>/dev/null)
    GTEST_CPPFLAGS := $(call ISYSTEM_FROM_CFLAGS,$(GTEST_RAW_CF))
    GTEST_LDLIBS   := $(shell pkg-config --libs gtest_main 2>/dev/null)
  else ifneq ($(wildcard /usr/src/googletest/googletest/src/gtest-all.cc),)
    GTEST_MODE     := source
    GTEST_SRC_ROOT := /usr/src/googletest/googletest
  else ifneq ($(wildcard /usr/src/gtest/src/gtest-all.cc),)
    GTEST_MODE     := source
    GTEST_SRC_ROOT := /usr/src/gtest
  else
    GTEST_SYS_INC := $(strip $(shell \
      for d in /usr/include /usr/local/include /opt/homebrew/include /clang64/include /ucrt64/include /mingw64/include; do \
        if [ -f "$$d/gtest/gtest.h" ]; then printf '%s\n' "$$d"; break; fi; \
      done))
    GTEST_SYS_LIB := $(strip $(shell \
      for d in /usr/lib64 /usr/lib /usr/local/lib /opt/homebrew/lib /clang64/lib /ucrt64/lib /mingw64/lib; do \
        if [ -f "$$d/libgtest_main.a" ] || [ -f "$$d/libgtest_main.so" ] || [ -f "$$d/libgtest_main.dylib" ] || [ -f "$$d/libgtest_main.dll.a" ]; then \
          printf '%s\n' "$$d"; break; \
        fi; \
      done))
    ifneq ($(GTEST_SYS_INC),)
      ifneq ($(GTEST_SYS_LIB),)
        GTEST_MODE     := system
        GTEST_CPPFLAGS := $(call ISYSTEM_IF_NON_SYS,$(GTEST_SYS_INC))
        GTEST_LDFLAGS  := -L$(GTEST_SYS_LIB) $(if $(filter-out /usr/lib /usr/lib64,$(GTEST_SYS_LIB)),$(call RPATH_FLAG,$(GTEST_SYS_LIB)))
        GTEST_LDLIBS   := -lgtest_main -lgtest
      endif
    endif
  endif
endif

ifeq ($(GTEST_MODE),source)
  GTEST_CPPFLAGS := -isystem $(GTEST_SRC_ROOT)/include
  GTEST_DEP_LIBS := $(GTEST_BUILD)/libgtest_main.a
  GTEST_LDLIBS   :=
endif

ifeq ($(NEED_GTEST),1)
ifeq ($(DRY_RUN_MODE),0)
  _GTEST_SIG   := MODE=$(GTEST_MODE)|DIR=$(GTEST_DIR)|SRC=$(GTEST_SRC_ROOT)|CPP=$(GTEST_CPPFLAGS)|LD=$(GTEST_LDFLAGS)|LIBS=$(GTEST_LDLIBS)
  _GTEST_SIG_Q := $(subst $(_SQ),$(_SQ_ESC),$(_GTEST_SIG))
  _GTEST_SYNC  := $(shell \
    if mkdir -p "$(_BUILD_DIR)"; then \
      [ -f "$(BUILD_MARKER)" ] || printf 'rhenium-build-dir\n' > "$(BUILD_MARKER)"; \
      cur=""; [ -f "$(GTEST_CONFIG_STAMP)" ] && cur="$$(cat "$(GTEST_CONFIG_STAMP)")"; \
      if [ "$$cur" != '$(_GTEST_SIG_Q)' ]; then \
        printf '%s\n' '$(_GTEST_SIG_Q)' > "$(GTEST_CONFIG_STAMP).tmp" && mv -f "$(GTEST_CONFIG_STAMP).tmp" "$(GTEST_CONFIG_STAMP)"; \
      fi; \
    fi)
else
$(GTEST_CONFIG_STAMP):
	@true
endif
endif

ifeq ($(GTEST_MODE),source)
$(GTEST_BUILD)/gtest-all.o: $(GTEST_SRC_ROOT)/src/gtest-all.cc $(CONFIG_STAMP) $(GTEST_CONFIG_STAMP) | $(GTEST_BUILD)
	$(call LOG,CXX[gtest],gtest-all.cc)
	$(Q)$(CXX) -std=c++17 $(OPT) $(SAN_FLAGS) $(PTHREAD_LIBS) -I$(GTEST_SRC_ROOT) -I$(GTEST_SRC_ROOT)/include $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

$(GTEST_BUILD)/gtest_main.o: $(GTEST_SRC_ROOT)/src/gtest_main.cc $(CONFIG_STAMP) $(GTEST_CONFIG_STAMP) | $(GTEST_BUILD)
	$(call LOG,CXX[gtest],gtest_main.cc)
	$(Q)$(CXX) -std=c++17 $(OPT) $(SAN_FLAGS) $(PTHREAD_LIBS) -I$(GTEST_SRC_ROOT) -I$(GTEST_SRC_ROOT)/include $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

$(GTEST_BUILD)/libgtest_main.a: $(GTEST_BUILD)/gtest-all.o $(GTEST_BUILD)/gtest_main.o | $(GTEST_BUILD)
	$(call LOG,AR[gtest],$@)
	$(Q)rm -f "$@.tmp" && $(AR) $(ARFLAGS_DET) "$@.tmp" $^ && mv -f "$@.tmp" "$@"
endif

.PHONY: require-gtest
require-gtest:
ifeq ($(GTEST_MODE),invalid_dir)
	@printf "ERROR: GTEST_DIR='%s' does not contain GoogleTest sources or matching include/gtest/gtest.h + libgtest_main\n" "$(GTEST_DIR)" >&2; exit 1
else ifeq ($(GTEST_MODE),none)
	@printf 'ERROR: GoogleTest not found. Install system gtest (libgtest-dev / gtest-devel / brew install googletest), pass GTEST_DIR=..., or run ./scripts/fetch-gtest.sh\n' >&2; exit 1
else
	@true
endif

# -------------------------------------------------------------------------
# Unit & Integration Tests (36 GoogleTest Suites + 1 Strict C11 OS API Test)
# -------------------------------------------------------------------------
GTEST_SUITES := \
  lsp_source_text_test \
  frontend_test \
  frontend_allocation_test \
  lexer_test \
  literals_test \
  parser_test \
  doc_comments_test \
  builtins_catalog_test \
  diagnostic_test \
  formatter_test \
  formatter_cli_test \
  semantics_test \
  type_checker_test \
  verification_ir_test \
  verification_prover_test \
  codegen_test \
  module_interface_test \
  smt_solver_test \
  smt_bootstrap_test \
  smt_proof_checker_test \
  proof_cache_test \
  proof_kernel_test \
  differential_fuzz_test \
  foreign_abi_test \
  llvm_loader_error_test \
  compiler_test \
  compiler_cli_test \
  freestanding_target_test \
  examples_test \
  translation_validator_test \
  translation_validation_codegen_test \
  lsp_server_test \
  json_test \
  std_core_test \
  std_io_os_test \
  rhenium_doc_test

ifeq ($(ENABLE_C_IMPORT),1)
  GTEST_SUITES += c_importer_test
endif

# Allow running a subset: `make check-gtest TESTS="proof_kernel_test json_test"`
TESTS ?= $(GTEST_SUITES)

ifeq ($(NEED_GTEST),1)
  ifeq ($(strip $(TESTS)),)
    $(error TESTS must not be empty)
  endif
  _UNKNOWN_TESTS := $(filter-out $(GTEST_SUITES),$(TESTS))
  ifneq ($(_UNKNOWN_TESTS),)
    $(error Unknown test suite(s) in TESTS: $(_UNKNOWN_TESTS))
  endif
endif

# Extra flags for c_importer_test without duplicating LLVM_RPATH / DL_LIBS in dynamic mode
ifeq ($(STATIC_LLVM),1)
  C_IMPORTER_TEST_LDFLAGS := $(LIBCLANG_RPATH) $(LLVM_CODEGEN_LDFLAGS)
  C_IMPORTER_TEST_LDLIBS  := $(LLVM_CODEGEN_LDLIBS) $(DL_LIBS)
else
  C_IMPORTER_TEST_LDFLAGS := $(if $(filter-out $(LLVM_RPATH),$(LIBCLANG_RPATH)),$(LIBCLANG_RPATH)) $(LLVM_CODEGEN_LDFLAGS)
  C_IMPORTER_TEST_LDLIBS  := $(LLVM_CODEGEN_LDLIBS)
endif

# Registry of GTest suites for both compilation rules and compile_commands.json
GTEST_MANIFEST :=

# Helper macro: $(call DEFINE_GTEST,name,src,extra_cppflags,extra_deps,lib_deps,extra_ldflags,extra_ldlibs,run_deps,run_env)
define DEFINE_GTEST
GTEST_MANIFEST += $(1):$(2):$(if $(filter -Isrc,$(3)),Isrc,)|$(if $(filter -Ilibs/json,$(3)),JSONHDR,)|$(if $(filter -I$(TEST_BRIDGE_DIR),$(3)),BRIDGE,)|$(if $(filter -DRHENIUM_STATIC_LLVM,$(3)),STATIC,)

$(OBJ_TEST_DIR)/$(1).o: $(2) $(4) $(CONFIG_STAMP) $(GTEST_CONFIG_STAMP) | require-gtest $(OBJ_TEST_DIR)
	$$(call LOG,CXX[test],$$<)
	$$(Q)$$(CXX) $$(BASE_CPPFLAGS) $(3) $$(GTEST_CPPFLAGS) $$(BASE_CXXFLAGS) $$(DEP_FLAGS) -c "$$<" -o "$$@" $$(DEP_COMMIT)

$(TEST_BIN_DIR)/$(1)$(EXE): $(OBJ_TEST_DIR)/$(1).o $(5) $$(GTEST_DEP_LIBS) | $(TEST_BIN_DIR)
	$$(call LOG,LD[test],$$@)
	$$(Q)$$(CXX) $$(BASE_LDFLAGS) $(6) $$(GTEST_LDFLAGS) $$^ $(7) $$(GTEST_LDLIBS) -o "$$@"

.PHONY: test-$(1)
test-$(1): $(TEST_BIN_DIR)/$(1)$(EXE) $(8) | $(TEST_LOG_DIR)
	$$(Q)if $(9) "$(TEST_BIN_DIR)/$(1)$(EXE)" --gtest_color=no >"$(TEST_LOG_DIR)/$(1).log" 2>&1; then \
		passed="$$$$(grep -Eo '\[  PASSED  \] [1-9][0-9]* tests?' "$(TEST_LOG_DIR)/$(1).log" | tail -n1)"; \
		if [ -z "$$$$passed" ]; then \
			printf '  FAIL    %s (0 tests executed or unparseable gtest output)\n' "$(1)" >&2; \
			cat "$(TEST_LOG_DIR)/$(1).log" >&2; \
			exit 1; \
		fi; \
		printf '  PASS    %-38s %s\n' "$(1)" "$$$$passed"; \
	else \
		printf '  FAIL    %s\n' "$(1)" >&2; \
		cat "$(TEST_LOG_DIR)/$(1).log" >&2; \
		exit 1; \
	fi
endef

$(eval $(call DEFINE_GTEST,lsp_source_text_test,tests/LspSourceText_test.cpp,,,$(OBJ_SRC_DIR)/LspSourceText.o,,,,))
$(eval $(call DEFINE_GTEST,frontend_test,tests/Frontend_test.cpp,,,$(FRONTEND_LIBS),,,,))
$(eval $(call DEFINE_GTEST,frontend_allocation_test,tests/FrontendAllocation_test.cpp,,,$(FRONTEND_LIBS),,,,))
$(eval $(call DEFINE_GTEST,lexer_test,tests/Lexer_test.cpp,,,$(FRONTEND_LIBS),,,,))
$(eval $(call DEFINE_GTEST,literals_test,tests/Literals_test.cpp,,,$(FRONTEND_LIBS),,,,))
$(eval $(call DEFINE_GTEST,parser_test,tests/Parser_test.cpp,,,$(FRONTEND_LIBS),,,,))
$(eval $(call DEFINE_GTEST,doc_comments_test,tests/DocComments_test.cpp,,,$(COMPILER_LIB) $(CODEGEN_LIB) $(TV_LIB) $(LSP_LIB) $(FMTTER_LIB) $(FRONTEND_LIBS) $(JSON_LIBS),$(LLVM_CODEGEN_LDFLAGS),$(LLVM_CODEGEN_LDLIBS),, ))
$(eval $(call DEFINE_GTEST,builtins_catalog_test,tests/BuiltinsCatalog_test.cpp,,$(BUILTINS_CATALOG_INC),$(LSP_LIBS),,,$(GEN_BUILTINS_BIN),RHENIUM_RESOURCE_ROOT=. RHENIUM_GEN_BUILTINS="$(abspath $(GEN_BUILTINS_BIN))"))
$(eval $(call DEFINE_GTEST,diagnostic_test,tests/Diagnostic_test.cpp,,,$(FRONTEND_LIBS),,,,))
$(eval $(call DEFINE_GTEST,formatter_test,tests/Formatter_test.cpp,,,$(FMTTER_LIBS),,,,))
$(eval $(call DEFINE_GTEST,formatter_cli_test,tests/FormatterCLI_test.cpp,,,$(FMTTER_CLI_LIBS),,,,))
$(eval $(call DEFINE_GTEST,semantics_test,tests/Semantics_test.cpp,,,$(FRONTEND_LIBS),,,,))
$(eval $(call DEFINE_GTEST,type_checker_test,tests/TypeChecker_test.cpp,,,$(FRONTEND_LIBS),,,,))
$(eval $(call DEFINE_GTEST,verification_ir_test,tests/VerificationIR_test.cpp,,,$(FRONTEND_LIBS),,,,))
$(eval $(call DEFINE_GTEST,verification_prover_test,tests/VerificationProver_test.cpp,,,$(FRONTEND_LIBS),,,,))
$(eval $(call DEFINE_GTEST,codegen_test,tests/LLVMCodeGenerator_test.cpp,,,$(CODEGEN_LIBS),$(LLVM_CODEGEN_LDFLAGS),$(LLVM_CODEGEN_LDLIBS),,))
$(eval $(call DEFINE_GTEST,module_interface_test,tests/ModuleInterface_test.cpp,,,$(FRONTEND_LIBS),,,,))
$(eval $(call DEFINE_GTEST,smt_solver_test,tests/SmtSolver_test.cpp,,,$(FRONTEND_LIBS),,,,))
$(eval $(call DEFINE_GTEST,smt_bootstrap_test,tests/SmtBootstrap_test.cpp,,,$(FRONTEND_LIBS),,,,))
$(eval $(call DEFINE_GTEST,smt_proof_checker_test,tests/SmtProofChecker_test.cpp,,,$(FRONTEND_LIBS),,,,))
$(eval $(call DEFINE_GTEST,proof_cache_test,tests/ProofCache_test.cpp,,,$(FRONTEND_LIBS),,,,))
$(eval $(call DEFINE_GTEST,proof_kernel_test,tests/ProofKernel_test.cpp,,,$(COMPILER_CLI_LIBS),$(LLVM_CODEGEN_LDFLAGS),$(LLVM_CODEGEN_LDLIBS),,))
$(eval $(call DEFINE_GTEST,differential_fuzz_test,tests/DifferentialFuzz_test.cpp,,,$(COMPILER_CLI_LIBS),$(LLVM_CODEGEN_LDFLAGS),$(LLVM_CODEGEN_LDLIBS),,))
$(eval $(call DEFINE_GTEST,foreign_abi_test,tests/ForeignABI_test.cpp,,,$(FRONTEND_LIBS),,,,))
$(eval $(call DEFINE_GTEST,llvm_loader_error_test,tests/LLVMLoaderError_test.cpp,$(LLVM_STATIC_CPPFLAGS),,$(COMPILER_LIBS),$(LLVM_CODEGEN_LDFLAGS),$(LLVM_CODEGEN_LDLIBS),,))
$(eval $(call DEFINE_GTEST,compiler_test,tests/Compiler_test.cpp,,,$(COMPILER_LIBS),$(LLVM_CODEGEN_LDFLAGS),$(LLVM_CODEGEN_LDLIBS),,))
$(eval $(call DEFINE_GTEST,compiler_cli_test,tests/CompilerCLI_test.cpp,,,$(COMPILER_CLI_LIBS),$(LLVM_CODEGEN_LDFLAGS),$(LLVM_CODEGEN_LDLIBS),$(RHENIUMC_BIN),RHENIUMC_BIN="$(abspath $(RHENIUMC_BIN))"))
$(eval $(call DEFINE_GTEST,freestanding_target_test,tests/FreestandingTarget_test.cpp,,,$(COMPILER_CLI_LIBS),$(LLVM_CODEGEN_LDFLAGS),$(LLVM_CODEGEN_LDLIBS),,))
$(eval $(call DEFINE_GTEST,examples_test,tests/Examples_test.cpp,,,$(COMPILER_LIB) $(CODEGEN_LIB) $(TV_LIB) $(FMTTER_LIB) $(FRONTEND_LIBS),$(LLVM_CODEGEN_LDFLAGS),$(LLVM_CODEGEN_LDLIBS),,))
$(eval $(call DEFINE_GTEST,translation_validator_test,tests/TranslationValidator_test.cpp,,,$(TV_LIBS),,,,))
$(eval $(call DEFINE_GTEST,translation_validation_codegen_test,tests/TranslationValidationCodegen_test.cpp,,,$(COMPILER_CLI_LIBS),$(LLVM_CODEGEN_LDFLAGS),$(LLVM_CODEGEN_LDLIBS),,))
$(eval $(call DEFINE_GTEST,lsp_server_test,tests/LSP_test.cpp,,,$(LSP_LIBS),,,,))
$(eval $(call DEFINE_GTEST,json_test,tests/Json_test.cpp,-I$(JSON_DIR) -Ilibs/json,$(JSON_HEADER) libs/json/rhenium_json_constants.h,$(JSON_LIBS),,,,))
$(eval $(call DEFINE_GTEST,std_core_test,tests/StdCore_test.cpp,-I$(TEST_BRIDGE_DIR),$(STD_CORE_BRIDGE_HEADER),$(STD_CORE_BRIDGE_LIB) $(STD_CORE_LIB),,,,))
$(eval $(call DEFINE_GTEST,std_io_os_test,tests/StdIoOs_test.cpp,-I$(TEST_BRIDGE_DIR),$(STD_IO_OS_BRIDGE_HEADER),$(STD_IO_OS_BRIDGE_LIB) $(STD_HOSTED_LIB) $(OS_RUNTIME_LIB) $(COMPILER_LIBS),$(LLVM_CODEGEN_LDFLAGS),$(LLVM_CODEGEN_LDLIBS),$(STD_HOSTED_STAMPS),RHENIUM_STD_IFACE_DIR="$(abspath $(STD_IFACE_DIR))"))
$(eval $(call DEFINE_GTEST,rhenium_doc_test,tests/RheniumDoc_test.cpp,,,$(JSON_LIBS),,,$(RDOC_BIN) $(DOCTEST_BIN) $(LSP_BIN) $(LSP_ANNOTATE_BIN),RHENIUM_DOC="$(abspath $(RDOC_BIN))" RHENIUM_DOCTEST="$(abspath $(DOCTEST_BIN))" RHENIUM_LSP="$(abspath $(LSP_BIN))" RHENIUM_LSP_ANNOTATE="$(abspath $(LSP_ANNOTATE_BIN))"))
ifeq ($(ENABLE_C_IMPORT),1)
$(eval $(call DEFINE_GTEST,c_importer_test,tests/CImporter_test.cpp,,,$(C_IMPORTER_LIB) $(COMPILER_CLI_LIBS),$(C_IMPORTER_TEST_LDFLAGS),$(C_IMPORTER_TEST_LDLIBS),,))
endif

# -------------------------------------------------------------------------
# Stage-2 Fixed-Point Check & 23/23 Strict-Kernel Certificate Verification
# (12 Stage-4 SMT + 8 `std.*` + 3 `libs/json/*`)
# -------------------------------------------------------------------------
SMT_MODULE_COUNT := $(words $(SMT_MODULES))
ALL_STRICT_CERTS := $(SMT_stage4_CERTS) $(STD_CERTS) $(JSON_CERTS)
ALL_CERT_COUNT   := $(words $(ALL_STRICT_CERTS))

.PHONY: verify-fixed-point verify-certs
verify-fixed-point: \
  $(SMT_stage1_STAMPS) $(SMT_stage1_HEADER) $(SMT_stage1_ARCHIVE) \
  $(SMT_stage2_STAMPS) $(SMT_stage2_HEADER) $(SMT_stage2_ARCHIVE)
	$(Q)set -eu; count=0; \
	expected=$$(( $(SMT_MODULE_COUNT) * 2 + 1 )); \
	for m in $(SMT_MODULES); do \
		cmp -s "$(SMT_stage1_DIR)/smt.$$m.o" "$(SMT_stage2_DIR)/smt.$$m.o" || { echo "FIXED-POINT MISMATCH: smt.$$m.o" >&2; exit 1; }; \
		cmp -s "$(SMT_stage1_IFACE_DIR)/smt.$$m.rhi" "$(SMT_stage2_IFACE_DIR)/smt.$$m.rhi" || { echo "FIXED-POINT MISMATCH: smt.$$m.rhi" >&2; exit 1; }; \
		count=$$((count + 2)); \
	done; \
	cmp -s "$(SMT_stage1_HEADER)" "$(SMT_stage2_HEADER)" || { echo "FIXED-POINT MISMATCH: rhenium_smt.h" >&2; exit 1; }; \
	count=$$((count + 1)); \
	if [ "$(AR_HAS_D)" = "1" ]; then \
		cmp -s "$(SMT_stage1_ARCHIVE)" "$(SMT_stage2_ARCHIVE)" || { echo "FIXED-POINT MISMATCH: librhenium_smt.a" >&2; exit 1; }; \
		count=$$((count + 1)); \
		expected=$$((expected + 1)); \
	else \
		printf '  NOTE    Non-deterministic ar (%s); skipped archive header cmp (objects/interfaces/header verified)\n' "$(AR)"; \
	fi; \
	test "$$count" -eq "$$expected" || { echo "FIXED-POINT COUNT ERROR: $$count != $$expected" >&2; exit 1; }; \
	printf '  PASS    Stage-1 == Stage-2 fixed-point (%s/%s bit-exact artifacts)\n' "$$count" "$$expected"

verify-certs: \
  $(VERIFY_CERT_BIN) \
  $(SMT_stage1_STAMPS) $(SMT_stage1_HEADER) $(SMT_stage1_ARCHIVE) \
  $(SMT_stage4_STAMPS) $(SMT_stage4_HEADER) $(SMT_stage4_ARCHIVE) \
  $(STD_STAMPS) $(STD_CORE_LIB) $(JSON_STAMPS)
	$(Q)set -eu; count=0; \
	expected=$$(( $(SMT_MODULE_COUNT) * 2 + 1 )); \
	for m in $(SMT_MODULES); do \
		cmp -s "$(SMT_stage1_DIR)/smt.$$m.o" "$(SMT_stage4_DIR)/smt.$$m.o" || { echo "STAGE-4 PARITY MISMATCH: smt.$$m.o" >&2; exit 1; }; \
		cmp -s "$(SMT_stage1_IFACE_DIR)/smt.$$m.rhi" "$(SMT_stage4_IFACE_DIR)/smt.$$m.rhi" || { echo "STAGE-4 PARITY MISMATCH: smt.$$m.rhi" >&2; exit 1; }; \
		count=$$((count + 2)); \
	done; \
	cmp -s "$(SMT_stage1_HEADER)" "$(SMT_stage4_HEADER)" || { echo "STAGE-4 PARITY MISMATCH: rhenium_smt.h" >&2; exit 1; }; \
	count=$$((count + 1)); \
	if [ "$(AR_HAS_D)" = "1" ]; then \
		cmp -s "$(SMT_stage1_ARCHIVE)" "$(SMT_stage4_ARCHIVE)" || { echo "STAGE-4 PARITY MISMATCH: librhenium_smt.a" >&2; exit 1; }; \
		count=$$((count + 1)); \
		expected=$$((expected + 1)); \
	else \
		printf '  NOTE    Non-deterministic ar (%s); skipped Stage-4 archive header cmp (objects/interfaces/header verified)\n' "$(AR)"; \
	fi; \
	test "$$count" -eq "$$expected" || { echo "STAGE-4 PARITY COUNT ERROR: $$count != $$expected" >&2; exit 1; }; \
	printf '  PASS    Stage-1 == Stage-4 parity (%s/%s bit-exact artifacts)\n' "$$count" "$$expected"; \
	certs=0; \
	for c in $(ALL_STRICT_CERTS); do \
		"$(VERIFY_CERT_BIN)" "$$c" >/dev/null; \
		"$(VERIFY_CERT_BIN)" --minimal-tcb "$$c" >/dev/null; \
		certs=$$((certs + 1)); \
	done; \
	test "$$certs" -eq "$(ALL_CERT_COUNT)" || { echo "CERT COUNT ERROR: $$certs != $(ALL_CERT_COUNT)" >&2; exit 1; }; \
	printf '  PASS    rhenium-verify-cert (%s/%s .rhcert certificates: %s SMT + %s std + %s json)\n' \
		"$$certs" "$(ALL_CERT_COUNT)" "$(SMT_MODULE_COUNT)" "$(words $(STD_ALL_MODULES))" "$(words $(JSON_MODULES))"; \
	bad_syms="$$(nm -u "$(STD_CORE_LIB)" 2>/dev/null | awk '/^[[:space:]]*U[[:space:]]+/ { sym = $$2; if (sym !~ /^_?(memcpy|memset|memmove|memcmp|bcmp|__rhn_3std(3buf|4span|5ascii|4math|4utf8|3fmt)__.*)$$/ ) print sym }' | sort -u)"; \
	if [ -n "$$bad_syms" ]; then \
		printf 'ERROR: freestanding %s has unexpected external/hosted symbol(s):\n%s\n' "$(STD_CORE_LIB)" "$$bad_syms" >&2; \
		exit 1; \
	fi; \
	printf '  PASS    Freestanding %s symbol audit (0 OS/hosted symbols)\n' "$(notdir $(STD_CORE_LIB))"

# -------------------------------------------------------------------------
# Documentation Site, Doctests & VS Code Extension Tests
# -------------------------------------------------------------------------
.PHONY: docs test-vscode
docs: $(RHENIUMC_BIN) $(RDOC_BIN) $(DOCTEST_BIN) $(LSP_BIN) $(LSP_ANNOTATE_BIN) $(STD_STAMPS) $(JSON_STAMPS)
	$(call LOG,DOCS,$(DOCS_OUT_DIR))
	$(Q)RHENIUMC="$(abspath $(RHENIUMC_BIN))" \
		RHENIUM_DOC="$(abspath $(RDOC_BIN))" \
		RHENIUM_DOCTEST="$(abspath $(DOCTEST_BIN))" \
		RHENIUM_LSP="$(abspath $(LSP_BIN))" \
		RHENIUM_LSP_ANNOTATE="$(abspath $(LSP_ANNOTATE_BIN))" \
		STD_IFACE_DIR="$(abspath $(STD_IFACE_DIR))" \
		JSON_IFACE_DIR="$(abspath $(JSON_IFACE_DIR))" \
		PLAYGROUND_WASM_DIR="$(PLAYGROUND_WASM_DIR)" \
		RHENIUM_SMT_SOLVER=rhenium \
		RHENIUM_PROOF_CACHE= \
		./tools/rhenium-doc/build_site.sh "$(abspath $(DOCS_OUT_DIR))"

test-vscode:
	$(Q)if command -v node >/dev/null 2>&1; then \
		node tools/vscode-rhenium/test/extension.test.js || exit $$?; \
		printf '  PASS    vscode-rhenium extension tests\n'; \
	elif [ "$(REQUIRE_NODE)" = "1" ]; then \
		printf '  FAIL    vscode-rhenium extension tests (node not found and REQUIRE_NODE=1)\n' >&2; \
		exit 1; \
	else \
		printf '  SKIP    vscode-rhenium extension tests (node not found)\n'; \
	fi

# -------------------------------------------------------------------------
# Optional Benchmarks (`make bench`, probed only when needed)
# -------------------------------------------------------------------------
BENCHMARK_MODE     := none
BENCHMARK_CPPFLAGS :=
BENCHMARK_LDFLAGS  :=
BENCHMARK_LDLIBS   :=

ifeq ($(NEED_BENCHMARK),1)
  ifneq ($(strip $(BENCHMARK_DIR)),)
    ifneq ($(wildcard $(BENCHMARK_DIR)/include/benchmark/benchmark.h),)
      BENCH_PREFIX_LIB := $(strip $(shell \
        for d in "$(BENCHMARK_DIR)/lib64" "$(BENCHMARK_DIR)/lib"; do \
          if [ -f "$$d/libbenchmark.a" ] || [ -f "$$d/libbenchmark.so" ] || [ -f "$$d/libbenchmark.dylib" ]; then \
            printf '%s\n' "$$d"; break; \
          fi; \
        done))
      ifneq ($(BENCH_PREFIX_LIB),)
        BENCHMARK_MODE     := prefix
        BENCHMARK_CPPFLAGS := $(call ISYSTEM_IF_NON_SYS,$(BENCHMARK_DIR)/include)
        BENCHMARK_LDFLAGS  := -L$(BENCH_PREFIX_LIB) $(if $(filter-out /usr/lib /usr/lib64,$(BENCH_PREFIX_LIB)),$(call RPATH_FLAG,$(BENCH_PREFIX_LIB)))
        BENCHMARK_LDLIBS   := -lbenchmark_main -lbenchmark
      else
        $(error BENCHMARK_DIR='$(BENCHMARK_DIR)' has include/benchmark/benchmark.h but no libbenchmark in lib/ or lib64/)
      endif
    else
      $(error BENCHMARK_DIR='$(BENCHMARK_DIR)' does not contain include/benchmark/benchmark.h)
    endif
  else ifeq ($(shell pkg-config --exists benchmark_main 2>/dev/null && echo 1),1)
    BENCHMARK_MODE     := pkgconfig
    BENCH_RAW_CF       := $(shell pkg-config --cflags benchmark_main 2>/dev/null)
    BENCHMARK_CPPFLAGS := $(call ISYSTEM_FROM_CFLAGS,$(BENCH_RAW_CF))
    BENCHMARK_LDLIBS   := $(shell pkg-config --libs benchmark_main 2>/dev/null)
  else ifeq ($(shell pkg-config --exists benchmark 2>/dev/null && echo 1),1)
    BENCHMARK_MODE     := pkgconfig
    BENCH_RAW_CF       := $(shell pkg-config --cflags benchmark 2>/dev/null)
    BENCHMARK_CPPFLAGS := $(call ISYSTEM_FROM_CFLAGS,$(BENCH_RAW_CF))
    BENCHMARK_LDLIBS   := -lbenchmark_main $(shell pkg-config --libs benchmark 2>/dev/null)
  else ifneq ($(wildcard /usr/include/benchmark/benchmark.h),)
    BENCHMARK_MODE     := system
    BENCHMARK_LDLIBS   := -lbenchmark_main -lbenchmark
  endif
endif

$(OBJ_BENCH_DIR)/smt_parity_driver.o: benchmarks/smt/smt_parity_driver.cpp $(CONFIG_STAMP) | $(OBJ_BENCH_DIR)
	$(call LOG,CXX[bench],$<)
	$(Q)$(CXX) $(BASE_CPPFLAGS) $(BASE_CXXFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

$(BENCH_DIR)/smt_parity_driver$(EXE): $(OBJ_BENCH_DIR)/smt_parity_driver.o $(FRONTEND_LIBS) | $(BENCH_DIR)
	$(call LOG,LD[bench],$@)
	$(Q)$(CXX) $(BASE_LDFLAGS) $^ -o "$@"

$(OBJ_BENCH_DIR)/editor_bench.o: benchmarks/editor/editor_bench.cpp $(CONFIG_STAMP) | $(OBJ_BENCH_DIR)
	$(call LOG,CXX[bench],$<)
	$(Q)$(CXX) $(BASE_CPPFLAGS) $(BENCHMARK_CPPFLAGS) -std=c++17 $(MODE_FLAGS) $(SAN_FLAGS) $(PTHREAD_LIBS) $(CXXFLAGS) $(EXTRA_CXXFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

$(BENCH_DIR)/editor_bench$(EXE): $(OBJ_BENCH_DIR)/editor_bench.o $(LSP_LIBS) | $(BENCH_DIR)
	$(call LOG,LD[bench],$@)
	$(Q)$(CXX) $(BASE_LDFLAGS) $(BENCHMARK_LDFLAGS) $^ $(BENCHMARK_LDLIBS) -o "$@"

$(OBJ_BENCH_DIR)/smt_proof_checker_bench.o: benchmarks/smt/smt_proof_checker_bench.cpp $(CONFIG_STAMP) | $(OBJ_BENCH_DIR)
	$(call LOG,CXX[bench],$<)
	$(Q)$(CXX) $(BASE_CPPFLAGS) $(BENCHMARK_CPPFLAGS) $(BASE_CXXFLAGS) $(DEP_FLAGS) -c "$<" -o "$@" $(DEP_COMMIT)

$(BENCH_DIR)/smt_proof_checker_bench$(EXE): $(OBJ_BENCH_DIR)/smt_proof_checker_bench.o $(FRONTEND_LIBS) | $(BENCH_DIR)
	$(call LOG,LD[bench],$@)
	$(Q)$(CXX) $(BASE_LDFLAGS) $(BENCHMARK_LDFLAGS) $^ $(BENCHMARK_LDLIBS) -o "$@"

.PHONY: bench
ifeq ($(BENCHMARK_MODE),none)
bench: $(BENCH_DIR)/smt_parity_driver$(EXE)
	@printf '  NOTE    Built smt_parity_driver only (Google Benchmark not found; install libbenchmark-dev or pass BENCHMARK_DIR=... for editor_bench & smt_proof_checker_bench)\n'
else
bench: $(BENCH_DIR)/smt_parity_driver$(EXE) $(BENCH_DIR)/editor_bench$(EXE) $(BENCH_DIR)/smt_proof_checker_bench$(EXE)
	@printf '  DONE    Built benchmarks in %s\n' "$(BENCH_DIR)"
endif

# -------------------------------------------------------------------------
# IDE Support: compile_commands.json (no `bear` required, Make 3.81+, atomic write)
# -------------------------------------------------------------------------
ALL_PLAIN_SRCS := \
  $(SMT_COMMON_SRCS) $(FRONTEND_CORE_SRCS) \
  src/SmtBackendNone.cpp src/SmtFactory.cpp src/SmtSolver.cpp \
  src/TranslationValidator.cpp src/Compiler.cpp src/CompilerCLI.cpp \
  src/Formatter.cpp src/FormatterCLI.cpp \
  src/rheniumc-main.cpp src/rhenium-fmt-main.cpp src/rhenium-lsp-main.cpp

ifeq ($(ENABLE_C_IMPORT),1)
  ALL_PLAIN_SRCS += src/rhenium-c-import-main.cpp
endif

.PHONY: compile_commands.json
compile_commands.json:
	$(call LOG,GEN,$@)
	$(Q)RHN_CURDIR="$(CURDIR)" \
	RHN_CXX="$(CXX)" \
	RHN_CC="$(CC)" \
	RHN_BASE_CPP="$(BASE_CPPFLAGS)" \
	RHN_PK_CXX="$(PROOF_KERNEL_CXXFLAGS)" \
	RHN_BASE_CXX="$(BASE_CXXFLAGS)" \
	RHN_BASE_CFLAGS="$(BASE_CFLAGS)" \
	RHN_LLVM_CPP="$(LLVM_CPPFLAGS)" \
	RHN_LLVM_STATIC_CPP="$(LLVM_STATIC_CPPFLAGS)" \
	RHN_CLANG_CPP="$(LIBCLANG_CPPFLAGS)" \
	RHN_GTEST_CPP="$(GTEST_CPPFLAGS)" \
	RHN_BENCH_CPP="$(BENCHMARK_CPPFLAGS)" \
	RHN_BENCH_MODE="$(BENCHMARK_MODE)" \
	RHN_BUILD_DIR="$(_BUILD_DIR)" \
	RHN_JSON_DIR="$(JSON_DIR)" \
	RHN_BRIDGE_DIR="$(TEST_BRIDGE_DIR)" \
	RHN_ENABLE_C_IMPORT="$(ENABLE_C_IMPORT)" \
	RHN_PLAIN_SRCS="$(ALL_PLAIN_SRCS)" \
	RHN_GTEST_MANIFEST="$(GTEST_MANIFEST)" \
	python3 -c '\
import json, os, pathlib, shlex; \
root = pathlib.Path(os.environ["RHN_CURDIR"]).resolve(); \
cxx = shlex.split(os.environ["RHN_CXX"]); \
cc = shlex.split(os.environ["RHN_CC"]); \
base_cpp = shlex.split(os.environ["RHN_BASE_CPP"]); \
pk_cxx = shlex.split(os.environ["RHN_PK_CXX"]); \
base_cxx = shlex.split(os.environ["RHN_BASE_CXX"]); \
base_cflags = shlex.split(os.environ["RHN_BASE_CFLAGS"]); \
llvm_cpp = shlex.split(os.environ["RHN_LLVM_CPP"]); \
llvm_static_cpp = shlex.split(os.environ["RHN_LLVM_STATIC_CPP"]); \
clang_cpp = shlex.split(os.environ["RHN_CLANG_CPP"]); \
gtest_cpp = shlex.split(os.environ["RHN_GTEST_CPP"]); \
bench_cpp = shlex.split(os.environ["RHN_BENCH_CPP"]); \
bench_mode = os.environ["RHN_BENCH_MODE"]; \
build_dir = os.environ["RHN_BUILD_DIR"]; \
json_dir = os.environ["RHN_JSON_DIR"]; \
bridge_dir = os.environ["RHN_BRIDGE_DIR"]; \
enable_c_import = os.environ["RHN_ENABLE_C_IMPORT"] == "1"; \
entries = []; \
add = lambda src, args, out: entries.append({"directory": str(root), "arguments": args + ["-c", src, "-o", out], "file": src}); \
[add(s, cxx + ["-Isrc"] + pk_cxx, f"{build_dir}/obj/{s[:-4]}.o") for s in ["src/ProofKernel.cpp", "src/Source.cpp", "src/rhenium-verify-cert-main.cpp"]]; \
[add(s, cxx + base_cpp + base_cxx, f"{build_dir}/obj/{s[:-4]}.o") for s in os.environ["RHN_PLAIN_SRCS"].split()]; \
[add(s, cxx + base_cpp + llvm_cpp + llvm_static_cpp + base_cxx, f"{build_dir}/obj/{s[:-4]}.o") for s in ["src/LLVMCodeGenerator.cpp", "src/LLVMDynamic.cpp"]]; \
add("src/SmtBackendRhenium.cpp", cxx + base_cpp + [f"-I{build_dir}/smt_stage1"] + base_cxx, f"{build_dir}/obj/src/SmtBackendRhenium.o"); \
add("src/Json.cpp", cxx + base_cpp + [f"-I{json_dir}", "-Ilibs/json"] + base_cxx, f"{build_dir}/obj/src/Json.o"); \
add("src/LspSourceText.cpp", cxx + ["-Isrc"] + base_cxx, f"{build_dir}/obj/src/LspSourceText.o"); \
add("src/LSP.cpp", cxx + base_cpp + base_cxx, f"{build_dir}/obj/src/LSP.o"); \
(add("src/CImporter.cpp", cxx + base_cpp + clang_cpp + llvm_cpp + base_cxx, f"{build_dir}/obj/src/CImporter.o") if enable_c_import else None); \
add("tools/gen_builtins.cpp", cxx + ["-std=c++17", "-O2", "-Wall", "-Wextra", "-Wpedantic", "-fno-rtti"], f"{build_dir}/bin/gen_builtins"); \
add("tools/rhenium_doctest.cpp", cxx + base_cpp + base_cxx, f"{build_dir}/obj/tools/rhenium_doctest.o"); \
add("tools/rhenium_lsp_annotate.cpp", cxx + base_cpp + base_cxx, f"{build_dir}/obj/tools/rhenium_lsp_annotate.o"); \
add("runtime/rhenium_os.c", cc + ["-Iruntime"] + base_cflags, f"{build_dir}/obj/src/rhenium_os.o"); \
add("tests/rhenium_os_c11_api_test.c", cc + ["-Iruntime"] + base_cflags + (["-Werror"] if "-Werror" not in base_cflags else []), f"{build_dir}/obj/tests/rhenium_os_c11_api_test.o"); \
[add(src, cxx + base_cpp + ([f"-I{json_dir}", "-Ilibs/json"] if "JSONHDR" in tags else []) + ([f"-I{bridge_dir}"] if "BRIDGE" in tags else []) + (llvm_static_cpp if "STATIC" in tags else []) + gtest_cpp + base_cxx, f"{build_dir}/obj/tests/{name}.o") for name, src, tags in (item.split(":", 2) for item in os.environ["RHN_GTEST_MANIFEST"].split())]; \
add("benchmarks/smt/smt_parity_driver.cpp", cxx + base_cpp + base_cxx, f"{build_dir}/obj/benchmarks/smt_parity_driver.o"); \
(add("benchmarks/editor/editor_bench.cpp", cxx + base_cpp + bench_cpp + base_cxx, f"{build_dir}/obj/benchmarks/editor_bench.o") if bench_mode != "none" else None); \
(add("benchmarks/smt/smt_proof_checker_bench.cpp", cxx + base_cpp + bench_cpp + base_cxx, f"{build_dir}/obj/benchmarks/smt_proof_checker_bench.o") if bench_mode != "none" else None); \
tmp = root / ".compile_commands.json.tmp"; \
tmp.write_text(json.dumps(entries, indent=2) + "\n", encoding="utf-8"); \
os.replace(tmp, root / "compile_commands.json"); \
print(f"  GEN     compile_commands.json ({len(entries)} entries)")'

# -------------------------------------------------------------------------
# Top-Level Public Targets
# -------------------------------------------------------------------------
.PHONY: all stage0 std json check test check-gtest verify-install install uninstall clean distclean help

all: $(INSTALL_BINS) $(DOCTEST_BIN) $(LSP_ANNOTATE_BIN) $(STD_CORE_LIB) $(STD_HOSTED_LIB) $(OS_RUNTIME_LIB) $(JSON_ARCHIVE)

stage0: $(STAGE0_BIN)

std: $(STD_CORE_LIB) $(STD_HOSTED_LIB) $(OS_RUNTIME_LIB)

json: $(JSON_ARCHIVE) $(JSON_CPP_LIB) $(JSON_HEADER)

check-gtest: $(addprefix test-,$(TESTS))

check: check-gtest test-rhenium_os_c11_api_test verify-fixed-point verify-certs verify-install docs test-vscode
	@printf '==> All Rhenium checks completed.\n'

test: check

define DO_INSTALL_PREFIX_SH
	test -n "$$prefix" || { echo "ERROR: PREFIX must not be empty" >&2; exit 1; }; \
	if [ -n "$$destdir" ]; then \
		case "$$prefix" in /*) ;; *) echo "ERROR: PREFIX must be an absolute path when DESTDIR is set (got '$$prefix')" >&2; exit 1 ;; esac; \
	fi; \
	bindir="$${destdir}$${prefix}/bin"; \
	libdir="$${destdir}$${prefix}/lib/rhenium"; \
	stddir="$${destdir}$${prefix}/share/rhenium/std"; \
	stdifacedir="$${stddir}/ifaces"; \
	runtimedir="$${destdir}$${prefix}/share/rhenium/runtime"; \
	docdir="$${destdir}$${prefix}/share/doc/rhenium"; \
	examplesdir="$${docdir}/examples"; \
	mkdir -p "$$bindir" "$$libdir" "$$stddir" "$$stdifacedir" "$$runtimedir" "$$docdir" "$$examplesdir"; \
	for bin in $(INSTALL_BINS); do \
		"$(INSTALL)" $(INSTALLFLAGS) -m 0755 "$$bin" "$$bindir/$${bin##*/}"; \
	done; \
	for lib in $(STD_CORE_LIB) $(STD_HOSTED_LIB) $(OS_RUNTIME_LIB); do \
		"$(INSTALL)" $(INSTALLFLAGS) -m 0644 "$$lib" "$$libdir/$${lib##*/}"; \
	done; \
	for f in "$(STD_IFACE_DIR)"/*.rhi "$(STD_IFACE_DIR)"/*.rhidoc; do \
		[ -f "$$f" ] || continue; \
		"$(INSTALL)" $(INSTALLFLAGS) -m 0644 "$$f" "$$stdifacedir/$${f##*/}"; \
	done; \
	for f in std/*.rhn; do \
		[ -f "$$f" ] || continue; \
		"$(INSTALL)" $(INSTALLFLAGS) -m 0644 "$$f" "$$stddir/$${f##*/}"; \
	done; \
	for f in runtime/rhenium_os.c runtime/rhenium_os.h; do \
		[ -f "$$f" ] || continue; \
		"$(INSTALL)" $(INSTALLFLAGS) -m 0644 "$$f" "$$runtimedir/$${f##*/}"; \
	done; \
	for f in examples/*.rhn examples/README.md; do \
		[ -f "$$f" ] || continue; \
		"$(INSTALL)" $(INSTALLFLAGS) -m 0644 "$$f" "$$examplesdir/$${f##*/}"; \
	done; \
	for f in LICENSE-APACHE LICENSE-MIT THIRD_PARTY_NOTICES.md; do \
		[ -f "$$f" ] || continue; \
		"$(INSTALL)" $(INSTALLFLAGS) -m 0644 "$$f" "$$docdir/$$f"; \
	done
endef

install: all
	$(Q)set -eu; prefix="$(PREFIX)"; destdir="$(DESTDIR)"; \
	$(DO_INSTALL_PREFIX_SH)
	@printf 'Installed %s, std/ interfaces, runtime archives, and examples into %s\n' "$(notdir $(INSTALL_BINS))" "$(DESTDIR)$(PREFIX)"

verify-install: all
	$(Q)set -eu; \
	tmp_root="$$(mktemp -d "$${TMPDIR:-/tmp}/rhenium-install-smoke.XXXXXX")"; \
	trap 'rm -rf -- "$$tmp_root"' EXIT; \
	tmp_prefix="$$tmp_root/prefix"; \
	tmp_work="$$tmp_root/isolated"; \
	mkdir -p "$$tmp_work"; \
	prefix="$$tmp_prefix"; destdir=""; \
	$(DO_INSTALL_PREFIX_SH); \
	test -x "$$tmp_prefix/bin/rheniumc$(EXE)"; \
	test -f "$$tmp_prefix/share/rhenium/std/ifaces/std.fmt.rhi"; \
	test ! -e "$$tmp_prefix/share/rhenium/std/ifaces/std.core.fmt.rhi"; \
	test -f "$$tmp_prefix/lib/rhenium/librhenium_std_core.a"; \
	test -f "$$tmp_prefix/lib/rhenium/librhenium_std_hosted.a"; \
	test -f "$$tmp_prefix/lib/rhenium/librhenium_os_runtime.a"; \
	test -f "$$tmp_prefix/share/rhenium/std/fmt.rhn"; \
	test ! -d "$$tmp_prefix/share/rhenium/std/core"; \
	test -f "$$tmp_prefix/share/doc/rhenium/examples/binary_search.rhn"; \
	test -f "$$tmp_prefix/share/doc/rhenium/LICENSE-APACHE"; \
	test -f "$$tmp_prefix/share/doc/rhenium/LICENSE-MIT"; \
	test -f "$$tmp_prefix/share/doc/rhenium/THIRD_PARTY_NOTICES.md"; \
	printf '%s\n' \
		'module standalone_std_smoke;' \
		'import std.fmt;' \
		'pub u64 parse_or_zero(const u8[] s) {' \
		'    match fmt.parse_u64(s) {' \
		'        .ok(v) => {' \
		'            return v;' \
		'        }' \
		'        .err(_) => {' \
		'            return 0;' \
		'        }' \
		'    }' \
		'}' > "$$tmp_work/hello_fmt.rhn"; \
	( cd "$$tmp_work" && env -u RHENIUM_MODULE_PATH "$$tmp_prefix/bin/rheniumc$(EXE)" --check "$$tmp_work/hello_fmt.rhn" ); \
	( cd "$$tmp_work" && env -u RHENIUM_MODULE_PATH PATH="$$tmp_prefix/bin:$$PATH" rheniumc$(EXE) --check "$$tmp_work/hello_fmt.rhn" ); \
	printf '%s\n' \
		'module standalone_stale_std_core;' \
		'import std.core.fmt;' \
		'pub u64 f() { return 0; }' > "$$tmp_work/stale_std_core.rhn"; \
	if ( cd "$$tmp_work" && env -u RHENIUM_MODULE_PATH "$$tmp_prefix/bin/rheniumc$(EXE)" --check "$$tmp_work/stale_std_core.rhn" >/dev/null 2>&1 ); then \
		printf 'ERROR: stale import std.core.fmt unexpectedly succeeded\n' >&2; \
		exit 1; \
	fi; \
	printf '  PASS    Standalone prefix install & zero--I import std.fmt smoke test\n'

uninstall:
	$(Q)set -eu; \
	prefix="$(PREFIX)"; \
	destdir="$(DESTDIR)"; \
	test -n "$$prefix" || { echo "ERROR: PREFIX must not be empty" >&2; exit 1; }; \
	if [ -n "$$destdir" ]; then \
		case "$$prefix" in /*) ;; *) echo "ERROR: PREFIX must be an absolute path when DESTDIR is set (got '$$prefix')" >&2; exit 1 ;; esac; \
	fi; \
	bindir="$${destdir}$${prefix}/bin"; \
	libdir="$${destdir}$${prefix}/lib/rhenium"; \
	stddir="$${destdir}$${prefix}/share/rhenium/std"; \
	stdifacedir="$${stddir}/ifaces"; \
	runtimedir="$${destdir}$${prefix}/share/rhenium/runtime"; \
	examplesdir="$${destdir}$${prefix}/share/doc/rhenium/examples"; \
	for name in rheniumc$(EXE) rhenium-fmt$(EXE) rhenium-lsp$(EXE) rhenium-verify-cert$(EXE) rhenium-doc$(EXE) rhenium-c-import$(EXE); do \
		rm -f "$$bindir/$$name"; \
	done; \
	for lib in librhenium_std_core.a librhenium_std_hosted.a librhenium_os_runtime.a; do \
		rm -f "$$libdir/$$lib"; \
	done; \
	for m in $(foreach m,$(STD_ALL_MODULES),$(STD_MOD_$(m))); do \
		rm -f "$$stdifacedir/$$m.rhi" "$$stdifacedir/$$m.rhidoc"; \
	done; \
	for f in std/*.rhn; do [ -f "$$f" ] && rm -f "$$stddir/$${f##*/}"; done; \
	rm -f "$$runtimedir/rhenium_os.c" "$$runtimedir/rhenium_os.h"; \
	for f in examples/*.rhn examples/README.md; do [ -f "$$f" ] && rm -f "$$examplesdir/$${f##*/}"; done; \
	for f in LICENSE-APACHE LICENSE-MIT THIRD_PARTY_NOTICES.md; do rm -f "$${destdir}$${prefix}/share/doc/rhenium/$$f"; done; \
	rmdir "$$stdifacedir" "$$stddir" "$$runtimedir" "$${destdir}$${prefix}/share/rhenium" \
		"$$examplesdir" "$${destdir}$${prefix}/share/doc/rhenium" "$$libdir" 2>/dev/null || true

clean:
	$(Q)if [ -e "$(_BUILD_DIR)" ]; then \
		if [ -f "$(BUILD_MARKER)" ]; then \
			rm -rf -- "$(_BUILD_DIR)"; \
		else \
			printf "ERROR: refusing to remove '%s' (missing %s ownership marker)\n" "$(_BUILD_DIR)" "$(BUILD_MARKER)" >&2; \
			exit 1; \
		fi; \
	fi

distclean: clean
	$(Q)for d in build build-asan build-static; do \
		if [ -f "$$d/.rhenium-build-dir" ]; then rm -rf -- "$$d"; fi; \
	done
	$(Q)rm -f compile_commands.json
	$(Q)if [ -f .deps/googletest/.rhenium-gtest-version ]; then \
		rm -rf -- .deps/googletest; \
		rmdir .deps 2>/dev/null || true; \
	fi

help:
	@printf '%s\n' \
		'Rhenium Build Targets (GNU Make 3.81+):' \
		'  make [all]                 Build full toolchain (rheniumc, rhenium-fmt, rhenium-lsp,' \
		'                             rhenium-verify-cert, rhenium-doc, optional rhenium-c-import),' \
		'                             verified std/ archives, and verified libs/json/ archive' \
		'  make stage0                Build solver-free Stage-0 seed compiler only' \
		'  make std / make json       Build verified standard library or JSON archives' \
		'  make check / make test     Run configured GTest suites ($(words $(GTEST_SUITES))) + C11 OS API test,' \
		'                             Stage-2 fixed-point, $(ALL_CERT_COUNT) strict certs, docs + doctests, VS Code tests' \
		'  make check-gtest           Run GTest suites only (subset via TESTS="foo bar")' \
		'  make test-<suite>          Build and run one test suite (e.g. test-proof_kernel_test)' \
		'  make verify-fixed-point    Check Stage-1 == Stage-2 bit-exact solver parity' \
		'  make verify-certs          Run Stage-4 parity & $(ALL_CERT_COUNT) strict .rhcert checks (12 SMT + 8 std + 3 json)' \
		'  make docs                  Generate HTML/Agent-Markdown docs and verify 100% doctests' \
		'  make bench                 Build benchmarks (smt_parity_driver + Google Benchmark)' \
		'  make compile_commands.json Generate clangd compilation database' \
		'  make install               Install binaries, std/ interfaces, runtime libs, and examples into $$(DESTDIR)$$(PREFIX)' \
		'  make uninstall             Remove installed Rhenium files from $$(DESTDIR)$$(PREFIX)' \
		'  make clean / distclean     Remove owned $$(BUILD_DIR) (or owned build dirs & fetched gtest)' \
		'' \
		'Key Variables (override on CLI or in config.mk):' \
		'  BUILD_DIR=$(_BUILD_DIR)  CXX=$(CXX)  CC=$(CC)  AR=$(AR)  OPT=$(OPT)  STAGE0_OPT=$(STAGE0_OPT)' \
		'  SANITIZE=$(SANITIZE)  STATIC_LLVM=$(STATIC_LLVM)  DEBUG=$(DEBUG)  WERROR=$(WERROR)  V=$(V)' \
		'  PREFIX=$(PREFIX)  DESTDIR=$(DESTDIR)  ENABLE_C_IMPORT=$(ENABLE_C_IMPORT)' \
		'  LLVM_CONFIG=$(LLVM_CONFIG)  LLVM_INCDIR=$(LLVM_INCDIR)  LLVM_LIBDIR=$(LLVM_LIBDIR)' \
		'  LIBCLANG_INCDIR=$(LIBCLANG_INCDIR)  GTEST_DIR=$(GTEST_DIR)  BENCHMARK_DIR=$(BENCHMARK_DIR)'

# -------------------------------------------------------------------------
# Automatic C/C++ Header Dependencies (skipped on maintenance-only goals)
# -------------------------------------------------------------------------
ifeq ($(MAINT_ONLY),0)
  ALL_DEPS := \
    $(wildcard $(OBJ_SRC_DIR)/*.d) \
    $(wildcard $(OBJ_STAGE0_DIR)/*.d) \
    $(wildcard $(OBJ_TOOL_DIR)/*.d) \
    $(wildcard $(OBJ_TEST_DIR)/*.d) \
    $(wildcard $(OBJ_BENCH_DIR)/*.d) \
    $(wildcard $(GTEST_BUILD)/*.d)
  -include $(ALL_DEPS)
endif
