# SPDX-License-Identifier: Apache-2.0 OR MIT
# Clean-room paired C11 vs. Rhenium microkernel benchmark suite.
#
# Usage:
#   make check                          # correctness gate, certificates, and codegen audit
#   make check-san                      # ASan + UBSan check over C kernels and harness
#   make certificates                   # emit & independently verify all .rhcert proofs
#   make audit                          # verify LLVM backend identity, noalias parity, zero traps
#   make run                            # run benchmark suite (default CPU=x86-64)
#   make run CPU=skylake-avx512         # run tuned for Intel Skylake-SP
#   make run CPU=native                 # run tuned for host native CPU
# Note: run `make clean` when changing compilers, flags, or LLVM_LIB.

CLANG   ?= clang
GCC     ?= gcc
RHEN    ?= rheniumc
VERIFY  ?= rhenium-verify-cert
LLVM_LIB ?=

ifneq ($(strip $(LLVM_LIB)),)
    export RHENIUM_LLVM_LIBRARY := $(LLVM_LIB)
endif
export CLANG

TRIPLE := $(shell $(CLANG) -print-effective-triple)

CPU ?= x86-64

ifeq ($(CPU),x86-64)
    C_TARGET := -march=x86-64 -mtune=generic
    R_TARGET := --mcpu=x86-64
else ifeq ($(CPU),skylake-avx512)
    C_TARGET := -march=skylake-avx512 -mtune=skylake-avx512
    R_TARGET := --mcpu=skylake-avx512
else ifeq ($(CPU),native)
    C_TARGET := -march=native -mtune=native
    R_TARGET := --mcpu=native
else
    $(error Unsupported CPU=$(CPU); expected x86-64, skylake-avx512, or native)
endif

KERNELS := \
    crc32_scalar \
    adler32_scalar \
    png_paeth_unfilter \
    base64_decode \
    utf8_validate \
    binary_search

BDIR := build/$(CPU)

CFLAGS_COMMON := -std=c11 -O2 -fPIC -fno-lto -Wall -Wextra -Werror $(C_TARGET)
RFLAGS_COMMON := -O2 --no-abort-alloc --target $(TRIPLE) $(R_TARGET)
OBJCOPY       ?= objcopy

RHN_OBJS   := $(patsubst %,$(BDIR)/rhenium/%.o,$(KERNELS))
RHN_HDRS   := $(patsubst %,$(BDIR)/rhenium/%.h,$(KERNELS))
RHN_CERTS  := $(patsubst %,$(BDIR)/rhenium/%.rhcert,$(KERNELS))
RHN_IRS    := $(patsubst %,$(BDIR)/rhenium/%.ll,$(KERNELS))

CLANG_OBJS := $(patsubst %,$(BDIR)/clang/%.o,$(KERNELS))
CLANG_IRS  := $(patsubst %,$(BDIR)/clang/%.ll,$(KERNELS))
AA_OBJS    := $(patsubst %,$(BDIR)/aa/%.o,$(KERNELS))
GCC_OBJS   := $(patsubst %,$(BDIR)/gcc/%.o,$(KERNELS))

BENCH_BIN  := $(BDIR)/bench_kernels

.PHONY: all check check-san certificates audit run clean

all: $(BENCH_BIN)

$(BDIR)/rhenium $(BDIR)/clang $(BDIR)/aa $(BDIR)/gcc:
	@mkdir -p $@

# Compile each Rhenium kernel into its object, LLVM IR, C ABI header, and binary proof certificate.
# Align every kernel .text section to 64 bytes equally across all compilers to prevent x86 fetch-line/JCC alignment bias.
$(BDIR)/rhenium/%.o $(BDIR)/rhenium/%.ll $(BDIR)/rhenium/%.h $(BDIR)/rhenium/%.rhcert: rhenium/%.rhn | $(BDIR)/rhenium
	$(RHEN) $(RFLAGS_COMMON) \
		--emit-obj=$(BDIR)/rhenium/$*.o \
		--emit-ir=$(BDIR)/rhenium/$*.ll \
		--emit-header=$(BDIR)/rhenium/$*.h \
		--emit-certificate=$(BDIR)/rhenium/$*.rhcert \
		$<
	$(OBJCOPY) --set-section-alignment .text=64 $(BDIR)/rhenium/$*.o

# Compile each C11 kernel as a separate translation unit under Clang, Clang A/A control, and GCC.
$(BDIR)/clang/%.o: c/%.c | $(BDIR)/clang
	$(CLANG) $(CFLAGS_COMMON) -DKERNEL_SYM_PREFIX=c_clang_ -c $< -o $@
	$(OBJCOPY) --set-section-alignment .text=64 $@

$(BDIR)/clang/%.ll: c/%.c | $(BDIR)/clang
	$(CLANG) $(CFLAGS_COMMON) -DKERNEL_SYM_PREFIX=c_clang_ -S -emit-llvm $< -o $@

$(BDIR)/aa/%.o: c/%.c | $(BDIR)/aa
	$(CLANG) $(CFLAGS_COMMON) -DKERNEL_SYM_PREFIX=c_aa_ -c $< -o $@
	$(OBJCOPY) --set-section-alignment .text=64 $@

$(BDIR)/gcc/%.o: c/%.c | $(BDIR)/gcc
	$(GCC) $(CFLAGS_COMMON) -DKERNEL_SYM_PREFIX=c_gcc_ -c $< -o $@
	$(OBJCOPY) --set-section-alignment .text=64 $@

$(BDIR)/bench_kernels.o: bench_kernels.c $(RHN_HDRS) | $(BDIR)/clang
	$(CLANG) $(CFLAGS_COMMON) -I$(BDIR)/rhenium -c bench_kernels.c -o $@

$(BENCH_BIN): $(BDIR)/bench_kernels.o $(RHN_OBJS) $(CLANG_OBJS) $(AA_OBJS) $(GCC_OBJS)
	$(CLANG) -O2 -fno-lto $(C_TARGET) $^ -lm -o $@

# ASan + UBSan verification of the C kernels and benchmark harness (outside timed builds).
# Uses Clang's sanitizer runtime for all C symbols (c_clang_/c_aa_/c_gcc_) linked with Rhenium .o files.
check-san: $(RHN_OBJS) $(RHN_HDRS)
	@set -eu; \
	rm -rf $(BDIR)/san && mkdir -p $(BDIR)/san; \
	SAN_FLAGS="-std=c11 -O1 -g -fPIC -ffile-prefix-map=$(CURDIR)=. -fsanitize=address,undefined -fno-sanitize-recover=all -Wall -Wextra -Werror"; \
	for k in $(KERNELS); do \
		$(CLANG) $$SAN_FLAGS -DKERNEL_SYM_PREFIX=c_clang_ -c c/$$k.c -o $(BDIR)/san/clang_$$k.o; \
		$(CLANG) $$SAN_FLAGS -DKERNEL_SYM_PREFIX=c_aa_ -c c/$$k.c -o $(BDIR)/san/aa_$$k.o; \
		$(CLANG) $$SAN_FLAGS -DKERNEL_SYM_PREFIX=c_gcc_ -c c/$$k.c -o $(BDIR)/san/gcc_$$k.o; \
	done; \
	$(CLANG) $$SAN_FLAGS -I$(BDIR)/rhenium -c bench_kernels.c -o $(BDIR)/san/bench_kernels.o; \
	$(CLANG) -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all $(BDIR)/san/bench_kernels.o $(BDIR)/san/clang_*.o $(BDIR)/san/aa_*.o $(BDIR)/san/gcc_*.o $(RHN_OBJS) -lm -o $(BDIR)/san/bench_san; \
	$(BDIR)/san/bench_san --check-only

certificates: $(RHN_CERTS)
	@set -eu; \
	echo "=== Independently verifying all 6 proof certificates (CPU=$(CPU)) ==="; \
	for cert in $(RHN_CERTS); do \
		test -s "$$cert"; \
		$(VERIFY) "$$cert"; \
	done; \
	$(RHEN) --version >/dev/null; \
	echo "=== Checking --strict-kernel status per kernel ==="; \
	for k in $(KERNELS); do \
		$(RHEN) --check --no-abort-alloc "rhenium/$$k.rhn"; \
		if $(RHEN) --check --no-abort-alloc --strict-kernel "rhenium/$$k.rhn" >/dev/null 2>&1; then \
			printf "  %-22s strict-kernel: PASS\n" "$$k"; \
		else \
			printf "  %-22s strict-kernel: default-only\n" "$$k"; \
		fi; \
	done

audit: $(BENCH_BIN) $(RHN_IRS) $(CLANG_IRS)
	python3 audit_codegen.py $(BDIR)

check: $(BENCH_BIN) certificates audit
	$(BENCH_BIN) --check-only

run: $(BENCH_BIN) certificates audit
	@echo ""
	@echo "=== Running C11 vs. Rhenium microkernel benchmarks (CPU=$(CPU), triple=$(TRIPLE)) ==="
	$(BENCH_BIN) --csv=$(BDIR)/samples.csv

clean:
	rm -rf build
