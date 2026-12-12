#ifndef FALCON_Q64_ERASE_H
#define FALCON_Q64_ERASE_H

#include <stdint.h>
#include <string.h>

/* Clear secret data. With GCC and Clang, memset followed by a barrier that
 * claims to read the buffer keeps the store from being removed. */
static inline void q64_erase(void *data, size_t len)
{
#if defined(__GNUC__) || defined(__clang__)
    memset(data, 0, len);
    __asm__ __volatile__("" : : "r"(data) : "memory");
#else
    volatile uint8_t *p = data;
    while (len-- > 0) *p++ = 0;
#endif
}

#endif
