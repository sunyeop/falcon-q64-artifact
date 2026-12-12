/* Q64 key expansion with optional caller-provided working memory.
 *
 * This unit compiles candidate_hybrid.c and routes its two working-memory
 * requests through a small allocator. With a caller buffer the requests are
 * carved from that buffer and no heap call is made; without it they go to
 * malloc. The arithmetic, the checks and the serialized key do not depend on
 * where the memory comes from.
 */
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>
#endif

struct q64_arena { unsigned char *next; size_t left; };
static _Thread_local struct q64_arena *q64_arena;

static void *q64_take(size_t size)
{
    struct q64_arena *arena = q64_arena;
    if (!arena)
        return malloc(size);
    if (size > SIZE_MAX - 15)
        return NULL;
    size = (size + 15) & ~(size_t)15;
    if (size > arena->left)
        return NULL;
    void *block = arena->next;
    arena->next += size;
    arena->left -= size;
    return block;
}

/* Clear and release a heap block of secret data. Caller-provided memory is
 * not cleared here; the caller decides when to clear it. */
static void q64_release_secret(void *block, size_t size)
{
    if (q64_arena || !block)
        return;
#if defined(__GNUC__) || defined(__clang__)
    memset(block, 0, size);
    __asm__ __volatile__("" : : "r"(block) : "memory");
#else
    volatile uint8_t *p = block;
    while (size-- > 0) *p++ = 0;
#endif
    free(block);
}

#define malloc(size) q64_take(size)
#define free_secret(block, size) q64_release_secret(block, size)
#include "candidate_hybrid.c"
#undef malloc
#undef free_secret

enum { Q64_NTT_BUFFERS = 4 };

/* Bytes of working memory for an expansion, or 0 for an unsupported degree.
 * The value covers the transform block, the fixed-point words, and the
 * padding needed to align a buffer of any address. */
size_t falcon_prepare_q64_tmp_size(unsigned logn)
{
    if (falcon_expanded_key_size(logn) == 0)
        return 0;
    const size_t n = (size_t)1 << logn;
    const size_t transforms = (Q64_NTT_BUFFERS * sizeof(uint32_t) + 4) * n;
    const size_t words = (7 * n + n / 2) * sizeof(__int128);
    return 16 + ((transforms + 15) & ~(size_t)15) + words;
}

/* Same result as falcon_prepare_q64. The buffer tmp holds secret-dependent
 * values when the call returns; the caller decides when to clear it. */
int falcon_prepare_q64_tmp(const uint8_t *sk, size_t sk_len,
    uint8_t *out, size_t out_len, void *tmp, size_t tmp_len)
{
    if (!tmp || !sk || !sk_len || (sk[0] != 89 && sk[0] != 90))
        return 0;
    const size_t need = falcon_prepare_q64_tmp_size(sk[0] - 80u);
    if (need == 0 || tmp_len < need)
        return 0;
    const size_t skip = (size_t)(-(uintptr_t)tmp & 15);
    struct q64_arena arena = {(unsigned char *)tmp + skip, tmp_len - skip};
    struct q64_arena *outer = q64_arena;
    q64_arena = &arena;
    const int result = falcon_prepare_q64(sk, sk_len, out, out_len);
    q64_arena = outer;
    return result;
}
