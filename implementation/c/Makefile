# Fixed-point Falcon signer with 64 fractional bits: C library and self-test.
#
#   make                  portable build: -march=x86-64, no auto-vectorization or SIMD paths
#   make SIMD=auto        AVX2 build: -march=x86-64-v3 with auto-vectorization and SIMD paths
#   make test             build and compare with the recorded digests
#   make test SAMPLER=independent80
#                         use a separate 80-bit input for each draw
#   make test SIMD=auto SCALAR_DECODER=1
#                         AVX2 build with the scalar descriptor decoder
# Default output: build/simd$(SIMD), or build/independent80/simd$(SIMD).
# A CFLAGS given on the command line replaces all CFLAGS settings below,
# including -fPIC and the target flags. The build adds its include paths
# and profile definitions to any caller-provided CPPFLAGS.
CC ?= cc
AR ?= ar
SIMD ?= 0
SAMPLER ?= shared
KEYS ?= ../keys

override CPPFLAGS += -include src/platform.h -Isrc -Ivendor/c-fn-dsa
ifeq ($(SAMPLER),shared)
BUILD ?= build/simd$(SIMD)
EXPECTED := test/expected-direct.txt
else ifeq ($(SAMPLER),independent80)
BUILD ?= build/independent80/simd$(SIMD)
override CPPFLAGS += -DFALCON_INDEPENDENT80
EXPECTED := test/expected-independent80.txt
else
$(error SAMPLER must be shared or independent80)
endif

CFLAGS ?= -O3 -DNDEBUG -std=gnu11 -Wall -Wextra
# fndsa.h of c-fn-dsa defines a static function that most units do not use.
CFLAGS += -Wno-unused-function -fno-strict-aliasing -fPIC
ifeq ($(SIMD),0)
override CPPFLAGS += -DFNDSA_SSE2=0 -DFNDSA_AVX2=0 -DFNDSA_NEON=0 -DFNDSA_NEON_SHA3=0 -DFNDSA_UNALIGNED_16=0 -DFNDSA_UNALIGNED_64=0
# No loop or SLP vectorization, with the flags of the compiler in use.
ifneq ($(findstring clang,$(shell $(CC) --version 2>/dev/null)),)
CFLAGS += -fno-vectorize -fno-slp-vectorize
else
CFLAGS += -fno-tree-vectorize -fno-tree-slp-vectorize
endif
ARCH ?= -march=x86-64 -mtune=generic
else ifeq ($(SIMD),auto)
ARCH ?= -march=x86-64-v3 -mtune=generic
else
$(error SIMD must be 0 or auto)
endif
CFLAGS += $(ARCH)
ifeq ($(SCALAR_DECODER),1)
override CPPFLAGS += -DFALCON_SCALAR_DECODER
endif

# Key expansion. workspace.c includes candidate_hybrid.c, which includes gram_ntt.c.
EXPANSION := workspace spectrum selected-tree
SIGNING := sign_direct_group direct_leaf_group prepare
# Unmodified units of c-fn-dsa at revision 10e9c031: hashing, modular arithmetic, verification.
VENDOR := codec mq sha3 sign_mq2 sign_rx sign_xpoly util vrfy

OBJS := $(addprefix $(BUILD)/,$(addsuffix .o,$(EXPANSION) $(SIGNING))) \
        $(addprefix $(BUILD)/vendor_,$(addsuffix .o,$(VENDOR)))

all: $(BUILD)/libfalcon_q64.a $(BUILD)/libfalcon_q64.so
$(BUILD):
	mkdir -p $@
# Switching the sampler or decoder in a reused directory must rebuild the leaf.
LEAF_CONFIG := $(BUILD)/.sampler-$(SAMPLER)-$(if $(filter 1,$(SCALAR_DECODER)),scalar,default)
$(LEAF_CONFIG): | $(BUILD)
	$(RM) $(BUILD)/.sampler-shared-* $(BUILD)/.sampler-independent80-*
	touch $@
$(BUILD)/direct_leaf_group.o $(BUILD)/sign_direct_group.o: $(LEAF_CONFIG)
$(BUILD)/%.o: src/%.c Makefile | $(BUILD)
	$(CC) $(CPPFLAGS) $(CFLAGS) -MMD -MP -c $< -o $@
$(BUILD)/vendor_%.o: vendor/c-fn-dsa/%.c Makefile | $(BUILD)
	$(CC) $(CPPFLAGS) $(CFLAGS) -MMD -MP -c $< -o $@
$(BUILD)/libfalcon_q64.a: $(OBJS)
	$(RM) $@.tmp
	$(AR) rcs $@.tmp $(OBJS)
	mv $@.tmp $@
$(BUILD)/libfalcon_q64.so: $(OBJS)
	$(CC) $(LDFLAGS) -shared -Wl,-z,defs $(OBJS) -lm -o $@
$(BUILD)/selftest: test/selftest.c $(BUILD)/libfalcon_q64.a
	$(CC) $(CPPFLAGS) $(CFLAGS) -Iinclude $< $(BUILD)/libfalcon_q64.a -lm -o $@
# attempt.c includes the signer source; erase.c wraps malloc, free and the spectrum.
$(BUILD)/attempt: test/attempt.c src/sign_direct_group.c src/sign_direct.c $(BUILD)/libfalcon_q64.a
	$(CC) $(CPPFLAGS) $(CFLAGS) -Iinclude $< $(BUILD)/libfalcon_q64.a -lm -o $@
$(BUILD)/erase: test/erase.c $(BUILD)/libfalcon_q64.a
	$(CC) $(CPPFLAGS) $(CFLAGS) -Iinclude $< -Wl,--wrap=malloc -Wl,--wrap=free -Wl,--wrap=q64_hybrid_spectrum $(BUILD)/libfalcon_q64.a -lm -o $@
# Test the private leaf arithmetic without adding a library entry point.
$(BUILD)/tree: test/tree.c src/selected-tree.c Makefile | $(BUILD)
	$(CC) $(CPPFLAGS) $(CFLAGS) -MMD -MP $< -o $@
# table_dump.c includes gram_ntt.c; validation/compare_tables.py runs it.
$(BUILD)/table_dump: test/table_dump.c $(BUILD)/libfalcon_q64.a
	$(CC) $(CPPFLAGS) $(CFLAGS) $< $(BUILD)/libfalcon_q64.a -lm -o $@
# selfadj_dump.c includes spectrum.c; validation/selfadj_oracle.py runs it.
$(BUILD)/selfadj_dump: test/selfadj_dump.c $(BUILD)/libfalcon_q64.a
	$(CC) $(CPPFLAGS) $(CFLAGS) $< $(BUILD)/libfalcon_q64.a -lm -o $@
test: $(BUILD)/selftest $(BUILD)/attempt $(BUILD)/erase $(BUILD)/tree
	$(BUILD)/selftest $(KEYS) > $(BUILD)/digests.txt
	diff $(EXPECTED) $(BUILD)/digests.txt
	$(BUILD)/attempt $(KEYS)
	$(BUILD)/erase $(KEYS)
	$(BUILD)/tree
	@echo "self-test passed: SAMPLER=$(SAMPLER) SIMD=$(SIMD)"
clean:
	rm -rf build
-include $(OBJS:.o=.d) $(BUILD)/tree.d

.PHONY: all test clean
