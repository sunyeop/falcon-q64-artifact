/* Memcheck constant-time trace of complete signing with the main C signer.
 * For each of the 16 test keys, the expanded key (all bytes after the header byte) is marked undefined after key loading, and
 * the 40 entropy bytes are marked undefined before every signature. Memcheck
 * then reports every conditional jump and memory address that depends on them.
 * Each signature is public: it is marked defined, checked with the c-fn-dsa
 * verifier and written to OUT, so that runs with different builds can be
 * compared. Usage: ct_sign KEYS ROUNDS OUT */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <valgrind/memcheck.h>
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

int main(int argc, char **argv)
{
    if (argc != 4) return 2;
    unsigned rounds = (unsigned)atoi(argv[2]);
    FILE *out = fopen(argv[3], "wb");
    if (!out) return 2;
    for (unsigned logn = 9; logn <= 10; logn++) {
        unsigned n = 1u << logn;
        for (unsigned index = 0; index < 8; index++) {
            static uint8_t sk[4096], pk[4096];
            size_t sl = load(argv[1], "key", n, index, sk, sizeof sk);
            size_t pl = load(argv[1], "public", n, index, pk, sizeof pk);
            size_t len = 105 + 14 * (size_t)n + 8 * ((size_t)n + (logn - 1) * (size_t)n / 4);
            uint8_t *key = malloc(len), sig[1280], entropy[40], msg[16];
            if (!key || falcon_prepare_q64(sk, sl, key, len) != 1) return 4;
            falcon_signing_key *k = falcon_signing_key_new(key, len);
            size_t tmp_len = falcon_sign_tmp_size(logn);
            void *tmp = malloc(tmp_len);
            if (!k || !tmp) return 5;
            VALGRIND_MAKE_MEM_UNDEFINED(key + 1, len - 1);
            for (unsigned r = 0; r < rounds; r++) {
                for (unsigned j = 0; j < sizeof msg; j++) msg[j] = (uint8_t)(13 * r + 7 * index + j);
                for (unsigned j = 0; j < sizeof entropy; j++)
                    entropy[j] = (uint8_t)(91 * r + 17 * index + 103 * j + logn + 1);
                VALGRIND_MAKE_MEM_UNDEFINED(entropy, sizeof entropy);
                size_t got = falcon_sign_tmp(k, NULL, 0, msg, sizeof msg, entropy, sig, sizeof sig, tmp, tmp_len);
                VALGRIND_MAKE_MEM_DEFINED(&got, sizeof got);
                if (got == 0 || got > sizeof sig) return 6;
                VALGRIND_MAKE_MEM_DEFINED(sig, got);
                if (fndsa_verify(sig, got, pk, pl, NULL, 0, FNDSA_HASH_ID_RAW, msg, sizeof msg) != 1) return 7;
                fwrite(sig, 1, got, out);
            }
            falcon_signing_key_free(k);
            free(tmp);
            free(key);
        }
    }
    fclose(out);
    return 0;
}
