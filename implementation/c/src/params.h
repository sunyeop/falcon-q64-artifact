#ifndef FALCON_PARAMS_H
#define FALCON_PARAMS_H
#include <stdint.h>
/* Degree-specific constants; the other C files take them from here.
 * Bounds V-, V+ on the reciprocal standard deviation words (isigma): with x_min = w_s*q/sqrt(M) and x_max = w_s*sqrt(M), M=16823,
 * V- = floor(x_min - 1/2) and V+ = ceil(x_max + 1/2), at least half a word
 * outside the ideal range.
 * Scale w_s = 2^64/sigma_sig of the isigma words, rounded to nearest. */
#define FALCON_ISIGMA_MIN_512 UINT64_C(10545473239735499730)
#define FALCON_ISIGMA_MIN_1024 UINT64_C(10379392415608314711)
#define FALCON_ISIGMA_MAX_512 UINT64_C(14436202808370926194)
#define FALCON_ISIGMA_MAX_1024 UINT64_C(14208846822994440428)
#define FALCON_ISIGMA_SCALE_512 UINT64_C(111301560193809557)
#define FALCON_ISIGMA_SCALE_1024 UINT64_C(109548670169493017)
/* The Falcon modulus, and the exclusive admission interval (16, 2^24) of a
 * Q64 Gram diagonal, in integer words of 2^64. */
#define FALCON_Q 12289
#define FALCON_DIAGONAL_MIN_WORD 16
#define FALCON_DIAGONAL_MAX_WORD (UINT64_C(1) << 24)
static inline int falcon_degree_valid(unsigned logn) { return logn==9||logn==10; }
static inline uint64_t falcon_isigma_min(unsigned logn) { return logn==9?FALCON_ISIGMA_MIN_512:FALCON_ISIGMA_MIN_1024; }
static inline uint64_t falcon_isigma_max(unsigned logn) { return logn==9?FALCON_ISIGMA_MAX_512:FALCON_ISIGMA_MAX_1024; }
static inline uint64_t falcon_isigma_scale(unsigned logn) { return logn==9?FALCON_ISIGMA_SCALE_512:FALCON_ISIGMA_SCALE_1024; }
#endif
