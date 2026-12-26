/* Check every prefix and exercise the sampler at its rounding boundary.
 * Expand all sixteen keys, sign and verify each signature with c-fn-dsa,
 * and print digests of the expanded keys and signatures.
 *
 * Usage: selftest KEYS_DIRECTORY */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "falcon_q64.h"
#include "fndsa.h"
#include "inner.h"
#include "direct_leaf.h"

/* The interval partitions of direct_leaf_group.c (checks/run.py compares the
 * copies). */
static const unsigned cell_starts_512[36] = {
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    24, 28, 39, 66, 129, 266, 540, 1045, 1904, 3250, 5194, 7837, 11603
};
static const unsigned cell_starts_1024[36] = {
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    24, 29, 42, 73, 144, 294, 587, 1116, 2001, 3369, 5322, 7965, 11708
};

/* Find the interval containing each prefix by searching from the end
 * of the table. Compare its relative position and signed offset. */
static int check_prefix_descriptors(void)
{
    static uint8_t block[FALCON_GROUP_SCRATCH_BYTES];
    const uint32_t limit = 1u << FALCON_PREFIX_BITS;
    const uint32_t rows = limit / 16384;
    const unsigned pair_bytes = 2 * FALCON_PREFIX_BITS / 8;
    for (unsigned logn = 9; logn <= 10; logn++) {
        const unsigned *starts = logn == 9 ? cell_starts_512 : cell_starts_1024;
        for (uint32_t base = 0; base < limit; base += FALCON_GROUP_DRAWS) {
            for (unsigned i = 0; i < FALCON_GROUP_PAIRS; i++) {
                uint64_t pair = (base + 2*i) | ((uint64_t)(base + 2*i + 1) << FALCON_PREFIX_BITS);
                for (unsigned b = 0; b < pair_bytes; b++) {
                    block[pair_bytes*i + b] = (uint8_t)(pair >> (8*b));
                }
            }
            q64_decode_block(block, logn);
            for (unsigned i = 0; i < FALCON_GROUP_DRAWS; i++) {
                uint32_t prefix = base + i, cell;
                unsigned j = 35;
                while (rows*starts[j] > prefix) j--;
                int offset = (j & 1 ? 1 : -1) * (18 - (int)(j/2));
                memcpy(&cell, block + FALCON_GROUP_CELL_OFFSET + 4*i, 4);
                if (cell != (((uint32_t)offset & 0xff) << 24 | (prefix - rows*starts[j]))) return 0;
            }
        }
    }
    return 1;
}

#ifdef FALCON_INDEPENDENT80
/* At center zero, the cutoff for -6 has prefix 0x0075 for Falcon-512
 * and 0x0079 for Falcon-1024. Move one input at a time one unit below
 * the cutoff. The other inputs equal the cutoff and must return zero. */
static int check_cutoff_boundary(unsigned logn)
{
    uint8_t block[FALCON_GROUP_SCRATCH_BYTES];
    const uint64_t centers[2] = {0, 0};
    const uint64_t cutoff = UINT64_C(0xd8dda0eae6ea3ec0);
    for (unsigned i = 0; i < 64; i++) {
        block[2*i] = logn == 9 ? 0x75 : 0x79;
        block[2*i+1] = 0;
        for (unsigned b = 0; b < 8; b++) {
            block[128 + 8*i + b] = (uint8_t)(cutoff >> (8*b));
        }
    }
    q64_decode_block(block, logn);
    for (unsigned i = 0; i < 64; i++) {
        block[128 + 8*i]--;
        for (unsigned slot = 0; slot < 32; slot++) {
            int32_t out[2];
            q64_draw_pair(UINT64_C(0xaaaaaaaaaaaaaaaa), centers, out, block, slot);
            if (out[0] != (2*slot == i ? -6 : 0) ||
                out[1] != (2*slot+1 == i ? -6 : 0)) return 0;
        }
        block[128 + 8*i]++;
    }
    return 1;
}
#else
/* At center zero, slot 63 has two copies of the cutoff prefix for -6
 * (0x0075d for Falcon-512 and 0x0079d for Falcon-1024). With six
 * reserve words used, the seventh decides the first draw and the second draw
 * finds the reserve exhausted; with seven used, both find it exhausted. */
static int check_cutoff_boundary(unsigned logn)
{
    static const struct { uint64_t word; unsigned used, after; int32_t first; } cases[3] = {
        {UINT64_C(0x8dda0eae6ea3ebff), 6, 8, -6},
        {UINT64_C(0x8dda0eae6ea3ec00), 6, 8, 0},
        {UINT64_C(0x8dda0eae6ea3ebff), 7, 9, 0},
    };
    static const uint8_t prefixes[2][5] = {
        {0x5d, 0x07, 0xd0, 0x75, 0x00},
        {0x9d, 0x07, 0xd0, 0x79, 0x00},
    };
    for (unsigned i = 0; i < 3; i++) {
        static uint8_t block[FALCON_GROUP_SCRATCH_BYTES];
        memset(block, 0, sizeof block);
        memcpy(block + 315, prefixes[logn - 9], sizeof prefixes[0]);
        for (unsigned b = 0; b < 8; b++) block[368 + b] = (uint8_t)(cases[i].word >> (8 * b));
        q64_decode_block(block, logn);
        unsigned used = cases[i].used;
        memcpy(block + FALCON_GROUP_RANDOM_BYTES, &used, sizeof used);
        const uint64_t centers[2] = {0, 0};
        int32_t out[2];
        q64_draw_pair(UINT64_C(0xaaaaaaaaaaaaaaaa), centers, out, block, 63);
        memcpy(&used, block + FALCON_GROUP_RANDOM_BYTES, sizeof used);
        if (out[0] != cases[i].first || out[1] != 0 || used != cases[i].after) return 0;
    }
    return 1;
}

#endif

static uint8_t *load(const char *dir, const char *kind, unsigned n, unsigned index, size_t *len)
{
    char path[512];
    snprintf(path, sizeof path, "%s/case_%u_%02u/%s_%u.bin", dir, n, index, kind, n);
    FILE *f = fopen(path, "rb");
    if (!f) { fprintf(stderr, "cannot open %s\n", path); exit(2); }
    uint8_t *data = malloc(1 << 16);
    *len = fread(data, 1, 1 << 16, f);
    fclose(f);
    return data;
}

static void print_digest(const char *label, shake_context *sc)
{
    uint8_t digest[32];
    shake_flip(sc);
    shake_extract(sc, digest, sizeof digest);
    printf("%s ", label);
    for (size_t i = 0; i < sizeof digest; i++) printf("%02x", digest[i]);
    printf("\n");
}

int main(int argc, char **argv)
{
    if (argc != 2) { fprintf(stderr, "usage: selftest KEYS_DIRECTORY\n"); return 2; }
    if (!check_prefix_descriptors()) { fprintf(stderr, "prefix decoder mismatch\n"); return 8; }
    for (unsigned logn = 9; logn <= 10; logn++) {
        const unsigned n = 1u << logn;
        if (!check_cutoff_boundary(logn)) {
            fprintf(stderr, "sampler boundary mismatch for degree %u\n", n);
            return 9;
        }
        const size_t out_len = falcon_expanded_key_size(logn);
        const size_t tmp_len = falcon_prepare_q64_tmp_size(logn);
        const size_t sig_len = FNDSA_SIGNATURE_SIZE(logn);
        uint8_t *out = malloc(out_len), *again = malloc(out_len), *sig = malloc(sig_len);
        void *tmp = malloc(tmp_len);
        shake_context keys, signatures;
        shake_init(&keys, 256);
        shake_init(&signatures, 256);
        for (unsigned index = 0; index < 8; index++) {
            size_t sk_len, pk_len;
            uint8_t *sk = load(argv[1], "key", n, index, &sk_len);
            uint8_t *pk = load(argv[1], "public", n, index, &pk_len);
            /* Heap entry and caller-buffer entry must agree. */
            if (falcon_prepare_q64(sk, sk_len, out, out_len) != 1) return 3;
            if (falcon_prepare_q64_tmp(sk, sk_len, again, out_len, tmp, tmp_len) != 1)
                return 3;
            if (memcmp(out, again, out_len)) return 4;
            shake_inject(&keys, out, out_len);
            falcon_signing_key *key = falcon_signing_key_new(out, out_len);
            if (!key) return 5;
            for (unsigned round = 0; round < 4; round++) {
                uint8_t message[8], entropy[40];
                for (unsigned j = 0; j < sizeof message; j++) message[j] = (uint8_t)(31 * round + 7 * index + j);
                for (unsigned j = 0; j < sizeof entropy; j++)
                    entropy[j] = (uint8_t)(67 * round + 17 * index + 103 * j + logn + 1);
                if (falcon_sign(key, NULL, 0, message, sizeof message, entropy, sig, sig_len) != sig_len)
                    return 6;
                if (!fndsa_verify(sig, sig_len, pk, pk_len, NULL, 0, FNDSA_HASH_ID_RAW, message,
                                  sizeof message))
                    return 7;
                shake_inject(&signatures, sig, sig_len);
            }
            falcon_signing_key_free(key);
            free(sk);
            free(pk);
        }
        char label[64];
        snprintf(label, sizeof label, "expanded-keys %u", n);
        print_digest(label, &keys);
        snprintf(label, sizeof label, "signatures    %u", n);
        print_digest(label, &signatures);
        free(out); free(again); free(sig); free(tmp);
    }
    return 0;
}
