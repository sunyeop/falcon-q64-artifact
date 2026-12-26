/* Q64 key expansion with optional caller-provided working memory.
 *
 * This unit compiles candidate_hybrid.c and routes its two working-memory
 * requests through a small allocator. With a caller buffer the requests are
 * carved from that buffer and no heap call is made; without it they go to
 * malloc. The arithmetic, the checks and the serialized key do not depend on
 * where the memory comes from.
 */
#include "erase.h"
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

enum { Q64_NTT_BUFFERS = 4, Q64_ALIGNMENT = 16 };

/* Both blocks are multiples of 16 bytes at either supported degree. */
static size_t ntt_block_bytes(size_t n)
{
    /* Four transforms followed by h, f and g. */
    return n * (Q64_NTT_BUFFERS * sizeof(uint32_t) + sizeof(uint16_t) + 2 * sizeof(int8_t));
}

static size_t word_block_bytes(size_t n)
{
    /* Diagonal, root, and the spectrum workspace reused by the tree. */
    return (n / 2 + n + 3 * n) * sizeof(__int128);
}

struct q64_arena { unsigned char *next; size_t left; };
static _Thread_local struct q64_arena *q64_arena;

static void *q64_take(size_t size)
{
    struct q64_arena *arena = q64_arena;
    if (!arena)
        return malloc(size);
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
    q64_erase(block, size);
    free(block);
}

#include "candidate_hybrid.c"

/* Bytes of working memory for an expansion, or 0 for an unsupported degree.
 * Reserve a full alignment unit so consecutive buffers have the same
 * alignment, even when the first buffer starts at an arbitrary address. */
size_t falcon_prepare_q64_tmp_size(unsigned logn)
{
    if (falcon_expanded_key_size(logn) == 0)
        return 0;
    const size_t n = (size_t)1 << logn;
    return ntt_block_bytes(n) + word_block_bytes(n) + Q64_ALIGNMENT;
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
    const size_t skip = (size_t)(-(uintptr_t)tmp & (Q64_ALIGNMENT - 1));
    struct q64_arena arena = {(unsigned char *)tmp + skip, tmp_len - skip};
    struct q64_arena *outer = q64_arena;
    q64_arena = &arena;
    const int result = falcon_prepare_q64(sk, sk_len, out, out_len);
    q64_arena = outer;
    return result;
}
