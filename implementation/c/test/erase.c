/* Unit test of the expansion's heap clearing. Linked with --wrap=malloc,
 * --wrap=free and --wrap=q64_hybrid_spectrum: every block that
 * falcon_prepare_q64 allocates must be all zero when it is freed, and a
 * failed call must clear the first expanded-key-length bytes of the output
 * and leave the bytes after them unchanged. Cases, for both degrees: a
 * valid key; an altered F (failure after the first block); a failed first
 * allocation (after the header and the hashes are written); a failed
 * second allocation; a spectrum failure injected after both blocks are
 * allocated; and the caller-buffer entry point, which must not use the
 * heap. Usage: erase KEYS_DIRECTORY */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "falcon_q64.h"

size_t falcon_expanded_key_size(unsigned logn);
void *__real_malloc(size_t size);
void __real_free(void *block);
int __real_q64_hybrid_spectrum(unsigned n, const int32_t *gram, const int32_t *cross,
                               __int128 *diag, __int128 *root, __int128 *workspace);

enum { MAX_BLOCKS = 16 };
static struct { void *block; size_t size; } live[MAX_BLOCKS];
static int tracking, allocated, freed_clear, freed_dirty, fail_allocation, fail_spectrum;

void *__wrap_malloc(size_t size)
{
    if (tracking && fail_allocation && allocated + 1 == fail_allocation) {
        allocated++;
        return NULL;
    }
    void *block = __real_malloc(size);
    if (tracking && block) {
        for (int i = 0; i < MAX_BLOCKS; i++)
            if (!live[i].block) { live[i].block = block; live[i].size = size; break; }
        allocated++;
    }
    return block;
}

void __wrap_free(void *block)
{
    if (tracking && block) {
        for (int i = 0; i < MAX_BLOCKS; i++) {
            if (live[i].block != block) continue;
            const uint8_t *p = block;
            size_t nonzero = 0;
            for (size_t j = 0; j < live[i].size; j++) nonzero |= p[j];
            if (nonzero) freed_dirty++; else freed_clear++;
            live[i].block = NULL;
        }
    }
    __real_free(block);
}

int __wrap_q64_hybrid_spectrum(unsigned n, const int32_t *gram, const int32_t *cross,
                               __int128 *diag, __int128 *root, __int128 *workspace)
{
    int ok = __real_q64_hybrid_spectrum(n, gram, cross, diag, root, workspace);
    return fail_spectrum ? 0 : ok;
}

static size_t load(const char *dir, unsigned n, uint8_t *buf, size_t cap)
{
    char path[4096];
    snprintf(path, sizeof path, "%s/case_%u_00/key_%u.bin", dir, n, n);
    FILE *f = fopen(path, "rb");
    if (!f) { fprintf(stderr, "cannot open %s\n", path); exit(2); }
    size_t len = fread(buf, 1, cap, f);
    fclose(f);
    return len;
}

enum { SUFFIX = 16 };

/* One expansion with the heap tracked, into a buffer of out_len + SUFFIX
 * bytes. `blocks` is the expected number of allocation attempts, `freed`
 * the expected number of blocks freed. */
static int run(const char *what, const uint8_t *sk, size_t sk_len, uint8_t *out, size_t out_len,
               int expect, int blocks, int freed)
{
    allocated = freed_clear = freed_dirty = 0;
    memset(out, 0x5a, out_len + SUFFIX);
    tracking = 1;
    int got = falcon_prepare_q64(sk, sk_len, out, out_len + SUFFIX);
    tracking = 0;
    size_t zero = 0, kept = 0;
    for (size_t i = 0; i < out_len; i++) zero += out[i] == 0;
    for (size_t i = out_len; i < out_len + SUFFIX; i++) kept += out[i] == 0x5a;
    int cleared = got == 1 || zero == out_len;
    int suffix = kept == SUFFIX;
    printf("%s: result %d, %d allocations, %d freed clear, %d freed with data, output %s, suffix %s\n",
           what, got, allocated, freed_clear, freed_dirty, got == 1 ? "written" : cleared ? "cleared" : "NOT CLEARED",
           suffix ? "unchanged" : "CHANGED");
    return got == expect && allocated == blocks && freed_clear == freed && freed_dirty == 0 && cleared && suffix;
}

int main(int argc, char **argv)
{
    if (argc != 2) { fprintf(stderr, "usage: erase KEYS_DIRECTORY\n"); return 2; }
    int ok = 1;
    for (unsigned logn = 9; logn <= 10; logn++) {
        unsigned n = 1u << logn;
        static uint8_t sk[4096];
        size_t sk_len = load(argv[1], n, sk, sizeof sk);
        size_t out_len = falcon_expanded_key_size(logn);
        uint8_t *out = malloc(out_len + SUFFIX);
        char label[64];
        snprintf(label, sizeof label, "n=%u valid key", n);
        ok &= run(label, sk, sk_len, out, out_len, 1, 2, 2);
        /* A flipped bit of F: the key fails the G range or the determinant
         * check, after the first allocation. */
        size_t field = n * (logn == 9 ? 6 : 5) / 8;
        sk[1 + 2 * field + 1] ^= 1;
        snprintf(label, sizeof label, "n=%u altered F", n);
        ok &= run(label, sk, sk_len, out, out_len, 0, 1, 1);
        sk[1 + 2 * field + 1] ^= 1;
        fail_allocation = 1;
        snprintf(label, sizeof label, "n=%u first allocation fails", n);
        ok &= run(label, sk, sk_len, out, out_len, 0, 1, 0);
        fail_allocation = 2;
        snprintf(label, sizeof label, "n=%u second allocation fails", n);
        ok &= run(label, sk, sk_len, out, out_len, 0, 2, 1);
        fail_allocation = 0;
        fail_spectrum = 1;
        snprintf(label, sizeof label, "n=%u failure after both blocks", n);
        ok &= run(label, sk, sk_len, out, out_len, 0, 2, 2);
        fail_spectrum = 0;
        size_t tmp_len = falcon_prepare_q64_tmp_size(logn);
        void *tmp = malloc(tmp_len);
        allocated = 0;
        tracking = 1;
        int got = falcon_prepare_q64_tmp(sk, sk_len, out, out_len, tmp, tmp_len);
        tracking = 0;
        printf("n=%u caller buffer: result %d, %d heap blocks\n", n, got, allocated);
        ok &= got == 1 && allocated == 0;
        free(tmp);
        free(out);
    }
    puts(ok ? "heap-clearing test passed" : "heap-clearing test FAILED");
    return !ok;
}
