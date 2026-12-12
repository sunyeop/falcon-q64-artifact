/* Thread-CPU timers for a key expansion, called through ctypes.
 * measure_ours_sk times key expansion from the secret key plus opening
 * the signing context (the scope of Table 1); measure_rival times a
 * published expansion function. */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <time.h>
typedef int (*rival)(void*,size_t,const void*,size_t,void*,size_t);
typedef struct falcon_signing_key signing_key;
typedef signing_key *(*open_key)(const uint8_t *, size_t);
typedef void (*close_key)(signing_key *);
typedef int (*ours_tmp)(const uint8_t*,size_t,uint8_t*,size_t,void*,size_t);
static uint64_t stamp(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t)) abort();
    return (uint64_t)t.tv_sec*UINT64_C(1000000000)+(uint64_t)t.tv_nsec;
}
uint64_t measure_rival(rival fn,void *out,size_t ol,const void *sk,size_t sl,void *scratch,size_t tl) {
    uint64_t start=stamp();
    int err=fn(out,ol,sk,sl,scratch,tl);
    uint64_t end=stamp();
    if (err) abort();
    return end-start;
}
uint64_t measure_ours_sk(ours_tmp fn,const uint8_t *sk,size_t sl,uint8_t *out,size_t ol,
                         void *tmp,size_t tl,open_key open,close_key close) {
    uint64_t start=stamp();
    int ok=fn(sk,sl,out,ol,tmp,tl);
    signing_key *key=ok ? open(out,ol) : NULL;
    uint64_t end=stamp();
    if (!key) abort();
    close(key);
    return end-start;
}
