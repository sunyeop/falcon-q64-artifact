/* Time the public signing API with an already expanded key. Each implementation
 * verifies its encoded output outside the timed interval using its public API,
 * then appends the signature to TRANSCRIPT (warmup and timed calls), also
 * outside the timed interval.
 * Usage: sign_only LOGN KEY_ID START ROUNDS KEY PUBLIC TRANSCRIPT */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#if defined(BRAGA)
#include "falcon.h"
char do_debug;
#else
#include "fndsa.h"
#if !defined(PORNIN)
#include "sign.h"
#endif
#endif

static uint64_t thread_ns(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) exit(3);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static unsigned char *read_key(const char *path, size_t *size)
{
    FILE *file = fopen(path, "rb");
    if (!file || fseek(file, 0, SEEK_END)) exit(4);
    long length = ftell(file);
    if (length <= 0 || fseek(file, 0, SEEK_SET)) exit(4);
    *size = (size_t)length;
    unsigned char *bytes = malloc(*size);
    if (!bytes || fread(bytes, 1, *size, file) != *size || fclose(file)) exit(4);
    return bytes;
}

int main(int argc, char **argv)
{
    if (argc != 8) return 2;
    unsigned logn = atoi(argv[1]), id = atoi(argv[2]);
    unsigned start = atoi(argv[3]), rounds = atoi(argv[4]);
    size_t key_len, pk_len;
    void *input = read_key(argv[5], &key_len), *pk = read_key(argv[6], &pk_len);
#if defined(BRAGA)
    size_t sig_len = FALCON_SIG_PADDED_SIZE(logn), tmp_len = FALCON_TMPSIZE_SIGNTREE(logn);
    if (tmp_len < FALCON_TMPSIZE_EXPANDPRIV(logn)) tmp_len = FALCON_TMPSIZE_EXPANDPRIV(logn);
    if (tmp_len < FALCON_TMPSIZE_VERIFY(logn)) tmp_len = FALCON_TMPSIZE_VERIFY(logn);
    size_t expanded_len = FALCON_EXPANDEDKEY_SIZE(logn);
    void *key = malloc(expanded_len), *tmp = malloc(tmp_len);
    if (!key || !tmp || falcon_expand_privkey(key, expanded_len, input, key_len, tmp, tmp_len)) return 5;
#else
    size_t sig_len = FNDSA_SIGNATURE_SIZE(logn), tmp_len = (34u << logn) + 31;
    void *tmp = malloc(tmp_len);
    if (!tmp) return 5;
#if defined(PORNIN)
    size_t expanded_len = FNDSA_EXP_KEY_SIZE(logn);
    void *expanded = malloc(expanded_len);
    if (!expanded) return 5;
    void *key = fndsa_expand_signkey(input, key_len, expanded, expanded_len);
#else
    falcon_signing_key *key = falcon_signing_key_new(input, key_len);
#endif
    if (!key) return 5;
#endif
    uint8_t *sig = malloc(sig_len);
    FILE *transcript = fopen(argv[7], "wb");
    if (!sig || !transcript) return 5;
    for (unsigned i = 0; i < rounds + 4; ++i) {
        unsigned r = start + i;
        uint8_t msg[4], seed[40];
        for (unsigned j = 0; j < 4; ++j) msg[j] = (uint8_t)(r >> (8*j));
        for (unsigned j = 0; j < 40; ++j) seed[j] = (uint8_t)(67*r + 17*id + 103*j + (r >> 8));
        size_t got = sig_len;
        uint64_t t = thread_ns();
#if defined(BRAGA)
        shake256_context rng;
        shake256_init_prng_from_seed(&rng, seed, sizeof seed);
        int err = falcon_sign_tree(&rng, sig, &got, FALCON_SIG_PADDED, key, msg, sizeof msg, tmp, tmp_len);
#elif defined(PORNIN)
        got = fndsa_signexp_seeded_temp(key, NULL, 0, FNDSA_HASH_ID_RAW, msg, sizeof msg, seed,
                                       sizeof seed, sig, sig_len, tmp, tmp_len);
#else
        got = falcon_sign_tmp(key, NULL, 0, msg, sizeof msg, seed, sig, sig_len, tmp, tmp_len);
#endif
        uint64_t elapsed = thread_ns() - t;
        if (got != sig_len) return 6;
#if defined(BRAGA)
        if (err || falcon_verify(sig, got, FALCON_SIG_PADDED, pk, pk_len, msg, sizeof msg, tmp, tmp_len)) return 7;
#else
        if (!fndsa_verify_temp(sig, got, pk, pk_len, NULL, 0, FNDSA_HASH_ID_RAW, msg, sizeof msg, tmp, tmp_len)) return 7;
#endif
        if (fwrite(sig, 1, got, transcript) != got) return 8;
        if (i >= 4) printf("%u,%llu\n", r, (unsigned long long)elapsed);
    }
    if (fclose(transcript)) return 8;
#if defined(BRAGA)
    free(key);
#elif defined(PORNIN)
    free(expanded);
#else
    falcon_signing_key_free(key);
#endif
    free(sig); free(tmp); free(pk); free(input);
    return 0;
}
