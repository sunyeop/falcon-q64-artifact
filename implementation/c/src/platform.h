/* The shared word-arithmetic headers use scalar carry intrinsics on x86
 * even when their optional SIMD backends are disabled. */
#if defined(__i386__) || defined(__x86_64__)
#include <immintrin.h>
#endif
