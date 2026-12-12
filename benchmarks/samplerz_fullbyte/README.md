# Cost of a full-width acceptance test in SamplerZ

The question: how much slower is signing in the two published fixed-point Falcon signers if the Bernoulli acceptance test of SamplerZ reads all eight random bytes and compares them without a branch, instead of stopping at the first byte that differs from the threshold (Falcon specification, Algorithm 14; Pornin `sign_sampler.c`, `rx_ber_exp`; CRYPTO `sign.c`, `BerExp`)?

## Variants

Both code bases use the lazy comparison: Pornin (`c-fn-dsa-fx32.64`, `10e9c031`) in `rx_ber_exp` of `sign_sampler.c`, and De Almeida Braga et al. (CRYPTO, `ad1e5bf7`, fixed-point mode 2) in `BerExp` of `sign.c` (the copy in `sign_ref.c`, which differs only in a debug string, is patched alike; signing calls the `sign.c` sampler).

| Variant | Acceptance test |
|---|---|
| `orig` | unmodified: reads one PRNG byte at a time, most significant first, and returns at the first byte that differs from the threshold (on average 1 + 1/255 bytes per test) |
| `full8` | reads the same eight bytes through the same byte-read function (`prng_next_u8` / `prng_get_u8`), assembles them most significant first, and returns the borrow of `w - z`, `((~w & z) \| (~(w ^ z) & (w - z))) >> 63`, without a branch |
| `full8_u64` | as `full8`, but one 64-bit PRNG read, byte-swapped |

Patches: `patches/` (each run also writes the diffs it applied). Nothing else changes: the proposal (BaseSampler, sign bit), the exponential, the rejection loop and the PRNGs are untouched. The full test returns the same bit as the lazy test for the same eight bytes, so the rejection probability is the same; `cmp_test.c` checks this on 2·10^8 pairs, of which about 2.2·10^7 equal pairs and the rest with shared prefixes of 0 to 7 bytes.

`full8` and `full8_u64` consume the same stream bytes, so their signatures are byte-identical in both code bases; the run records whether the counted signatures agree. For Pornin's SHAKE stream, `shake_next_u64` reads across block boundaries like eight byte reads. For CRYPTO's 512-byte ChaCha20 buffer, `prng_get_u64` refills early when fewer than 9 bytes remain; with the full test every sampler iteration takes 18 bytes (8 + 1 BaseSampler, 1 sign, 8 test), so the 64-bit reads always start at 18k and never meet that case.

## Protocol

The experiment uses the [main signing protocol](../table1/README.md) with logical CPU 3 (`sched_setaffinity`), Clang 18, `CLOCK_THREAD_CPUTIME_ID`, the driver `benchmarks/sign_only.c` of the pinned commit (it times each public signing call with the expanded key, verifies every signature with the implementation's verifier after the clock and writes it to a transcript), the same keys (CRYPTO encoding via `../table1/keys.py`; keys and pinned revisions from `../table1/inputs.json`), and the same build flags and units, imported from `../table1/measure.py`:

Each variant links directly into its driver with `-Wl,--gc-sections`.

* Portable (`--profile scalar`): `-O3 -DNDEBUG -std=gnu11 -fno-strict-aliasing -fPIC -mtune=generic -ffunction-sections -fdata-sections -march=x86-64 -fno-vectorize -fno-slp-vectorize`, without auto-vectorization or explicit SIMD paths: `FNDSA_{SSE2,AVX2,NEON,NEON_SHA3,UNALIGNED_16,UNALIGNED_64}=0` for Pornin, `FALCON_FPR_MODE=2 FALCON_AVX2=0 NTRUGEN_AVX2=0` for CRYPTO.
* AVX2 (`--profile avx2`): the same base flags with `-march=x86-64-v3` and auto-vectorization, Pornin's own SSE2/AVX2 routines, and CRYPTO with `FALCON_FPR_MODE=2 FALCON_AVX2=0 NTRUGEN_AVX2=0` (its fixed-point mode has no hand-written AVX2 path).

40 passes; in each pass the key order is shuffled and the order of the six builds rotates per key; per key, build and pass 4 warmups and 32 timed signatures. A separate counting build of each variant (counters added to the sampler's PRNG reads and loop, not timed) signs the timed messages with the same seeds and reports the PRNG bytes requested by SamplerZ and the number of loop iterations (proposals). As in the main comparison, the run refuses uncommitted code, builds from the pinned commit and records the build manifest. Run: `bash run.sh WORKDIR` with clones `WORKDIR/up-braga` and `WORKDIR/up-pornin`; the results go to `WORKDIR/fullbyte-{scalar,avx2}` and `WORKDIR/cmp_test.txt`.

## Reported quantities

Per code base, profile and degree: the median signing time of each variant, the slowdown of `full8` and `full8_u64` relative to `orig` of the same run (ratio of the medians minus one, and the median of the paired per-pass ratios with the number of slower passes), and from the counting build the mean PRNG bytes and sampler iterations per signature. Only ratios within one run are reported; the run is not compared with a separately measured signer.

## Files

* `run.py`, `run.sh`: build, patch, count, time (with the shared inputs, flags, unit lists, manifest and key converter of `../table1/`); `cmp_test.c`: equivalence of the two comparisons.
* `patches/`: the source changes (`pornin_full8.patch`, `pornin_full8_u64.patch`, `braga_full8.patch`, `braga_full8_u64.patch`).
* Output per profile: `summary.json` (flags, manifest, hashes, statistics), `signatures.csv.gz` (raw thread-CPU times), `counts.csv.gz` (bytes, iterations and a 64-bit FNV hash of each counted signature), and the applied diffs.
