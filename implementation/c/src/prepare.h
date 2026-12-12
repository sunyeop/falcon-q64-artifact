#ifndef FALCON_PREPARE_H
#define FALCON_PREPARE_H
#include <stddef.h>
#include <stdint.h>

/* Serialized expanded key for degree n = 2^logn:
 *   1 byte                       FALCON_KEY_TAG plus logn
 *   2n bytes                     public key h in NTT form, entries 1..q
 *   n + n bytes                  f and F, a signed byte each
 *   FALCON_ROOT_CELL_BYTES * n   root components, real parts then imaginary
 *   FALCON_WORD_BYTES * n        leaf isigma words
 *   FALCON_WORD_BYTES * (logn-1) * n/4   internal node multipliers
 *   64 + 40 bytes                public-key hash and secret seed
 * A root component is a signed Q16.64 cell: the low 80 bits of its two's
 * complement Q64 word, little-endian. Expansion rejects |x| >= 2^79. */
#define FALCON_KEY_TAG 0x70
#define FALCON_WORD_BYTES 8
#define FALCON_ROOT_CELL_BYTES 10
#define FALCON_ROOT_LIMIT_LOG2 (8 * FALCON_ROOT_CELL_BYTES - 1)

static inline size_t root_offset(size_t n) { return 1 + 4 * n; }
static inline size_t leaf_offset(size_t n) { return root_offset(n) + FALCON_ROOT_CELL_BYTES * n; }
static inline size_t expanded_key_len(unsigned logn)
{
    const size_t n = (size_t)1 << logn;
    return leaf_offset(n) + FALCON_WORD_BYTES * (n + (logn - 1) * (n / 4)) + 104;
}

/* Store the low FALCON_ROOT_CELL_BYTES bytes of a root word, little-endian. */
static inline void write_root(uint8_t *cell, unsigned __int128 x)
{
    for (unsigned j = 0; j < FALCON_ROOT_CELL_BYTES; j++)
        cell[j] = (uint8_t)(x >> (8 * j));
}

/* Read a root cell into the three 32-bit limbs of a signed Q32.64 word. */
static inline void read_root(uint32_t out[3], const uint8_t *cell)
{
    uint32_t limb[3] = {0, 0, 0};
    for (unsigned j = 0; j < FALCON_ROOT_CELL_BYTES; j++)
        limb[j / 4] |= (uint32_t)cell[j] << (8 * (j % 4));
    /* Sign-extend the top limb from its bit 8*FALCON_ROOT_CELL_BYTES-65.
     * The subtraction wraps modulo 2^32 on purpose. */
    const uint32_t sign = UINT32_C(1) << (8 * FALCON_ROOT_CELL_BYTES - 65);
    out[0] = limb[0];
    out[1] = limb[1];
    out[2] = (limb[2] ^ sign) - sign;
}

/* Length in bytes of the serialized expanded key, or 0 unless logn is 9 or 10. */
size_t falcon_expanded_key_size(unsigned logn);
#endif
