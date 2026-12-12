/* Phase markers of benchmarks/phases. With FALCON_PHASES, PHASE_BEGIN(k)
 * opens phase k, PHASE(k) closes the open phase and opens phase k at the same
 * timestamp, and PHASE_END() closes the open phase. Each closed phase adds its
 * thread CPU time (CLOCK_THREAD_CPUTIME_ID) to falcon_phase_ns, and each
 * opening counts in falcon_phase_entries. Without FALCON_PHASES the markers
 * are empty, which gives the probe-off twin. The drivers define the
 * accumulators. */
#ifndef FALCON_PHASE_H
#define FALCON_PHASE_H
#include <stdint.h>
#include <time.h>

#define FALCON_PHASE_COUNT 8
extern uint64_t falcon_phase_ns[FALCON_PHASE_COUNT];
extern uint32_t falcon_phase_entries[FALCON_PHASE_COUNT];
extern unsigned falcon_phase_open;
extern uint64_t falcon_phase_since;

#if defined(FALCON_PHASES)
static inline uint64_t falcon_phase_clock(void)
{
    struct timespec t;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
#define PHASE_BEGIN(k) do { falcon_phase_open = (k); falcon_phase_entries[k]++; \
    falcon_phase_since = falcon_phase_clock(); } while (0)
#define PHASE(k) do { uint64_t now_ = falcon_phase_clock(); \
    falcon_phase_ns[falcon_phase_open] += now_ - falcon_phase_since; \
    falcon_phase_since = now_; falcon_phase_open = (k); falcon_phase_entries[k]++; } while (0)
#define PHASE_END() do { uint64_t now_ = falcon_phase_clock(); \
    falcon_phase_ns[falcon_phase_open] += now_ - falcon_phase_since; } while (0)
#else
#define PHASE_BEGIN(k) ((void)0)
#define PHASE(k) ((void)0)
#define PHASE_END() ((void)0)
#endif
#endif
