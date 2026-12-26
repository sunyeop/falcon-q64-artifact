/* C half of compare_signatures.py: for each of the 16 test keys, write the
 * expanded key and ROUNDS signatures, and check each signature with the
 * c-fn-dsa verifier. The inputs are those of compare_signatures.py.
 * Usage: sigdump KEYS ROUNDS OUT [TIMES]
 * Timed passes replay the verified transcript without calling the verifier. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "falcon_q64.h"
#include "fndsa.h"

static size_t load(const char *dir, const char *kind, unsigned n, unsigned index, uint8_t *buf, size_t cap)
{
    char path[4096];
    snprintf(path, sizeof path, "%s/case_%u_%02u/%s_%u.bin", dir, n, index, kind, n);
    FILE *f = fopen(path, "rb");
    if (!f) exit(3);
    size_t len = fread(buf, 1, cap, f);
    fclose(f);
    return len;
}

static uint64_t now_ns(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t) != 0) exit(9);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(int argc, char **argv)
{
    if (argc != 4 && argc != 5) return 2;
    FILE *times = argc == 5 ? fopen(argv[4], "w") : NULL;
    if (argc == 5 && !times) return 2;
    unsigned rounds = (unsigned)strtoul(argv[2], NULL, 10);
    FILE *out = fopen(argv[3], "wb");
    if (!out) return 2;
    unsigned long verified = 0;
    for (unsigned logn = 9; logn <= 10; logn++) {
        unsigned n = 1u << logn;
        size_t key_len = 105 + 14 * (size_t)n + 8 * ((size_t)n + (logn - 1) * (size_t)n / 4);
        uint8_t *key = malloc(key_len);
        if (!key) return 4;
        for (unsigned index = 0; index < 8; index++) {
            static uint8_t sk[4096], pk[4096];
            size_t sl = load(argv[1], "key", n, index, sk, sizeof sk);
            size_t pl = load(argv[1], "public", n, index, pk, sizeof pk);
            if (falcon_prepare_q64(sk, sl, key, key_len) != 1) return 4;
            fwrite(key, 1, key_len, out);
            falcon_signing_key *k = falcon_signing_key_new(key, key_len);
            size_t tmp_len = falcon_sign_tmp_size(logn);
            void *tmp = malloc(tmp_len);
            if (!k || !tmp) return 5;
            for (unsigned r = 0; r < rounds; r++) {
                uint8_t ctx[4], msg[4 + 36], entropy[40], sig[1280];
                unsigned cl, ml;
                if (logn == 9 && index == 5 && r == 26) {
                    /* A fixed input with an eight-byte message and an empty context. */
                    cl = 0; ml = 8;
                    for (unsigned j = 0; j < 8; j++) msg[j] = (uint8_t)(31 * 26 + 7 * 5 + j);
                    for (unsigned j = 0; j < 40; j++) entropy[j] = (uint8_t)(67 * 26 + 17 * 5 + 103 * j + 10);
                } else {
                    cl = r % 5; ml = 4 + r % 37;
                    for (unsigned j = 0; j < cl; j++) ctx[j] = (uint8_t)(j + 7 * r);
                    for (unsigned j = 0; j < 4; j++) msg[j] = (uint8_t)(r >> (8 * j));
                    for (unsigned j = 0; j < ml - 4; j++) msg[4 + j] = (uint8_t)(13 * j + index);
                    for (unsigned j = 0; j < 4; j++) entropy[j] = (uint8_t)(r >> (8 * j));
                    entropy[4] = (uint8_t)index;
                    entropy[5] = (uint8_t)logn;
                    for (unsigned j = 0; j < 34; j++) entropy[6 + j] = (uint8_t)(103 * j + 67 * r + 17 * index);
                }
                uint64_t start = times ? now_ns() : 0;
                size_t got = falcon_sign_tmp(k, ctx, cl, msg, ml, entropy, sig, sizeof sig, tmp, tmp_len);
                if (times) {
                    uint64_t elapsed = now_ns() - start;
                    fprintf(times, "%u %llu\n", n, (unsigned long long)elapsed);
                }
                if (got != FNDSA_SIGNATURE_SIZE(logn)) return 6;
                if (!times) {
                    if (fndsa_verify(sig, got, pk, pl, ctx, cl, FNDSA_HASH_ID_RAW, msg, ml) != 1) return 7;
                    verified++;
                }
                fwrite(sig, 1, got, out);
            }
            free(tmp);
            falcon_signing_key_free(k);
        }
        free(key);
    }
    if (fclose(out)) return 8;
    if (times) return fclose(times) ? 8 : 0;
    printf("%lu signatures accepted by fndsa_verify\n", verified);
    return 0;
}
