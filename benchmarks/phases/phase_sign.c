/* Signing driver of the phase measurement, for H (-DPORNIN, Pornin's API)
 * and O (our API). The inputs, the timer and the verification are those of
 * benchmarks/sign_only.c. Before each call the phase accumulators are
 * cleared; right after the call the driver closes the open phase and reads
 * the outer thread CPU time, then verifies the signature and appends it to
 * TRANSCRIPT. One line per timed call:
 *   counter,outer_ns,attempts,p0,...,p7
 * where attempts counts the openings of phase 1 and p0..p7 are the phase
 * times in ns (zero in a build without FALCON_PHASES).
 * Both implementations expand the secret key KEY before the first call.
 * Usage: phase_sign LOGN KEY_ID START ROUNDS KEY PUBLIC TRANSCRIPT
 *        phase_sign calibrate   (ns per marker, from 10^6 markers) */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "fndsa.h"
#if !defined(PORNIN)
#include "falcon_q64.h"
size_t falcon_expanded_key_size(unsigned logn);
#endif
#include "phase.h"

uint64_t falcon_phase_ns[FALCON_PHASE_COUNT];
uint32_t falcon_phase_entries[FALCON_PHASE_COUNT];
unsigned falcon_phase_open;
uint64_t falcon_phase_since;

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
    if (argc == 2 && !strcmp(argv[1], "calibrate")) {
        enum { MARKERS = 1000000 };
        uint64_t t = thread_ns();
        PHASE_BEGIN(0);
        for (unsigned i = 0; i < MARKERS; i++) PHASE(i & 7);
        PHASE_END();
        printf("%.2f\n", (double)(thread_ns() - t) / MARKERS);
        return 0;
    }
    if (argc != 8) return 2;
    unsigned logn = atoi(argv[1]), id = atoi(argv[2]);
    unsigned start = atoi(argv[3]), rounds = atoi(argv[4]);
    size_t key_len, pk_len;
    void *input = read_key(argv[5], &key_len), *pk = read_key(argv[6], &pk_len);
    size_t sig_len = FNDSA_SIGNATURE_SIZE(logn), tmp_len = (34u << logn) + 31;
    void *tmp = malloc(tmp_len);
    if (!tmp) return 5;
#if defined(PORNIN)
    size_t expanded_len = FNDSA_EXP_KEY_SIZE(logn);
    void *expanded = malloc(expanded_len);
    if (!expanded) return 5;
    void *key = fndsa_expand_signkey(input, key_len, expanded, expanded_len);
#else
    size_t expanded_len = falcon_expanded_key_size(logn);
    uint8_t *expanded = malloc(expanded_len);
    if (!expanded || falcon_prepare_q64(input, key_len, expanded, expanded_len) != 1) return 5;
    falcon_signing_key *key = falcon_signing_key_new(expanded, expanded_len);
#endif
    if (!key) return 5;
    uint8_t *sig = malloc(sig_len);
    FILE *transcript = fopen(argv[7], "wb");
    if (!sig || !transcript) return 5;
    for (unsigned i = 0; i < rounds + 4; ++i) {
        unsigned r = start + i;
        uint8_t msg[4], seed[40];
        for (unsigned j = 0; j < 4; ++j) msg[j] = (uint8_t)(r >> (8*j));
        for (unsigned j = 0; j < 40; ++j) seed[j] = (uint8_t)(67*r + 17*id + 103*j + (r >> 8));
        memset(falcon_phase_ns, 0, sizeof falcon_phase_ns);
        memset(falcon_phase_entries, 0, sizeof falcon_phase_entries);
        uint64_t t = thread_ns();
#if defined(PORNIN)
        size_t got = fndsa_signexp_seeded_temp(key, NULL, 0, FNDSA_HASH_ID_RAW, msg, sizeof msg, seed,
                                               sizeof seed, sig, sig_len, tmp, tmp_len);
#else
        size_t got = falcon_sign_tmp(key, NULL, 0, msg, sizeof msg, seed, sig, sig_len, tmp, tmp_len);
#endif
        PHASE_END();
        uint64_t elapsed = thread_ns() - t;
        if (got != sig_len) return 6;
        if (!fndsa_verify_temp(sig, got, pk, pk_len, NULL, 0, FNDSA_HASH_ID_RAW, msg, sizeof msg, tmp, tmp_len)) return 7;
        if (fwrite(sig, 1, got, transcript) != got) return 8;
        if (i >= 4) {
            printf("%u,%llu,%u", r, (unsigned long long)elapsed, falcon_phase_entries[1]);
            for (unsigned p = 0; p < FALCON_PHASE_COUNT; p++) printf(",%llu", (unsigned long long)falcon_phase_ns[p]);
            printf("\n");
        }
    }
    if (fclose(transcript)) return 8;
#if defined(PORNIN)
    free(expanded);
#else
    falcon_signing_key_free(key);
    free(expanded);
#endif
    free(sig); free(tmp); free(pk); free(input);
    return 0;
}
