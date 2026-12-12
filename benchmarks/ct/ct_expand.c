/* Memcheck trace of key expansion and of opening an expanded key with the
 * main C library. For each of the 16 test keys:
 *   1. valid key: the encoded f, g and F of the secret key are marked
 *      undefined (the header byte and the stored public-key hash stay
 *      defined); the key is expanded (falcon_prepare_q64 for even key
 *      indices, falcon_prepare_q64_tmp with a caller buffer for odd ones), and
 *      the expanded key, still undefined after its header byte, is opened;
 *   2. rejected key: the same with one bit of F flipped, so the expansion
 *      fails its admission checks;
 *   3. rejected expanded key: a valid expanded key with one leaf inverse
 *      width set to zero, undefined after its header byte, is opened and
 *      must be refused.
 * The results (success or failure) are public and marked defined. The valid
 * expanded keys are marked defined after the trace and written to OUT.
 * Usage: ct_expand KEYS OUT */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <valgrind/memcheck.h>
#include "falcon_q64.h"

size_t falcon_expanded_key_size(unsigned logn);

static size_t load(const char *dir, unsigned n, unsigned index, uint8_t *buf, size_t cap)
{
    char path[4096];
    snprintf(path, sizeof path, "%s/case_%u_%02u/key_%u.bin", dir, n, index, n);
    FILE *f = fopen(path, "rb");
    if (!f) exit(3);
    size_t len = fread(buf, 1, cap, f);
    fclose(f);
    return len;
}

static int expand(const uint8_t *sk, size_t sl, uint8_t *key, size_t len, int caller_buffer)
{
    uint8_t *tmp_sk = malloc(sl);
    if (!tmp_sk) exit(5);
    memcpy(tmp_sk, sk, sl);
    VALGRIND_MAKE_MEM_UNDEFINED(tmp_sk + 1, sl - 1 - 64);
    int ok;
    if (caller_buffer) {
        size_t tl = falcon_prepare_q64_tmp_size(sk[0] - 80u);
        void *tmp = malloc(tl);
        if (!tmp) exit(5);
        ok = falcon_prepare_q64_tmp(tmp_sk, sl, key, len, tmp, tl);
        free(tmp);
    } else {
        ok = falcon_prepare_q64(tmp_sk, sl, key, len);
    }
    VALGRIND_MAKE_MEM_DEFINED(&ok, sizeof ok);
    free(tmp_sk);
    return ok;
}

static int opens(uint8_t *key, size_t len)
{
    VALGRIND_MAKE_MEM_UNDEFINED(key + 1, len - 1);
    falcon_signing_key *k = falcon_signing_key_new(key, len);
    VALGRIND_MAKE_MEM_DEFINED(&k, sizeof k);
    int ok = k != NULL;
    falcon_signing_key_free(k);
    return ok;
}

int main(int argc, char **argv)
{
    if (argc != 3) return 2;
    FILE *out = fopen(argv[2], "wb");
    if (!out) return 2;
    unsigned counts[3] = {0, 0, 0};
    for (unsigned logn = 9; logn <= 10; logn++) {
        unsigned n = 1u << logn;
        size_t len = falcon_expanded_key_size(logn), field = n * (logn == 9 ? 6 : 5) / 8;
        for (unsigned index = 0; index < 8; index++) {
            static uint8_t sk[4096];
            size_t sl = load(argv[1], n, index, sk, sizeof sk);
            uint8_t *key = malloc(len);
            if (!key) return 5;
            if (!expand(sk, sl, key, len, index & 1) || !opens(key, len)) return 6;
            counts[0]++;
            sk[1 + 2 * field + 1] ^= 1;
            if (expand(sk, sl, key, len, index & 1)) return 7;
            sk[1 + 2 * field + 1] ^= 1;
            counts[1]++;
            if (!expand(sk, sl, key, len, 0)) return 6;
            VALGRIND_MAKE_MEM_DEFINED(key, len);
            fwrite(key, 1, len, out);
            uint8_t *bad = malloc(len);
            if (!bad) return 5;
            memcpy(bad, key, len);
            /* Leaf words follow the header, h, f, F (4n bytes) and the root cells (10n bytes). */
            memset(bad + 1 + 14 * (size_t)n + index * 8, 0, 8);
            if (opens(bad, len)) return 8;
            counts[2]++;
            free(bad);
            free(key);
        }
    }
    fclose(out);
    printf("%u valid keys expanded and opened, %u altered keys rejected by the expansion, "
           "%u altered expanded keys refused\n", counts[0], counts[1], counts[2]);
    return 0;
}
