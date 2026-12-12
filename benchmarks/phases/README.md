# Phase times: signing (H versus O) and key expansion (P versus O)

The signing comparison pairs Pornin+SamplerZAC (H) with our signer (O). The expansion comparison pairs Pornin (P) with our implementation. All three variants of each implementation link their objects directly into the phase driver with the [same profile flags](../table1/README.md) and `-Wl,--gc-sections`. The hybrid links the same leaf object as our signer.

## Reporting rule (fixed before the measurement)

* Clock: thread CPU time (`CLOCK_THREAD_CPUTIME_ID`) only. No TSC readings.
* Signing rows: S0, S1, S2, W = S3 + S4 + S5, S6, S7. S4 and S5 are **not reported separately**: our `leaf()` interleaves the center arithmetic, the sampler call, the stores and the residuals per coordinate, so the code has no contiguous S5 interval to bracket, and the thread CPU clock is too coarse for per-pair brackets.
* Expansion rows: E0, E1, E2, E3.
* Only instrumented builds give phase times. Each implementation also runs a probe-off twin (the same patched sources with empty markers) and the plain build.
* Aggregation: per-call arithmetic means over the instrumented calls, so that the rows add up. For every implementation and degree the summary reports the mean of each row, A = Σ row means (the mean of the per-call sums), the means I (instrumented), T (twin) and U (plain) of the outer time, I − A, I − U, 100 (I − U)/U, T − U, and the attempts per call. Between the implementations it reports the difference of each row mean (H − O, P − O) with a 95% interval from resampling whole passes. Medians of the same quantities are kept as auxiliary values. The marker cost is calibrated on the measurement CPU after pinning.
* The headline signing gains come from the main signing benchmark (`../table1/decompose.py`), not from this measurement. A phase difference is shown as measured and is not added to the headline.

## Phase boundaries

| Row | H: Pornin `sign_ext.c` + SamplerZAC | O: `sign_direct.c` |
|---|---|---|
| S0 | `fndsa_signexp_seeded_temp` entry to the attempt loop; after the loop | `sign_from` entry (arguments, mu, hedge seed, alignment of the caller's workspace); after the loop, clearing the output if no signature was written and erasing the used workspace, the SHAKE state and the seed. No allocation or release: the driver passes the workspace (`falcon_sign_tmp`), as in the main benchmark |
| S1 | loop start: counter, SHAKE, salt, `hash_to_point` | `sign_attempt` start, in Pornin's order: seed and counter byte (followed by the rest of LEB128(j) for j ≥ 128), SHAKE, salt written into the signature, `hash_to_point` |
| S2 | target and center preparation: the target's conversion and NTT modulo q, then c·F and c·f modulo q | the same |
| W | copies of the products, right walk, root multiplication, left walk | `memcpy` and `sample_pair` (both walks and the root multiplication) |
| S6 | signature polynomial modulo q′ and s0 modulo q | the same |
| S7 | norm test; `comp_encode` and the header for an accepted attempt | `candidate_ok`; for an accepted attempt `comp_encode` directly into the signature and the header in `sign_from` (no copy) |

| Row | P: Pornin `expand_skey` | O: `falcon_prepare_q64_tmp` (the driver's entry; it calls `falcon_prepare_q64` with the caller's workspace) and the context open |
|---|---|---|
| E0 | entry, header, alignment, stored public-key hash, hash of f and g; after the tree, the return | entry, argument checks, alignment of the caller's workspace, header, stored public-key hash and hash of f and g written directly into the output, the transform block taken from the workspace; after the tree, the return (no clearing or release of caller memory, no staging copy); opening the signing context |
| E1 | f, g, F decoded and transformed, norm test, h and G | f and g decoded (f written into the output), F copied into the output, norm, lifted transforms with h and G, h written |
| E2 | Gram data, CRT, FFT and the root division | the word block taken from the workspace, Gram and cross coefficients from the q² transforms, real self-adjoint FFT of the Gram polynomial with corrected constant products, complex Q64 FFT of the cross polynomial, root division, root cells |
| E3 | LDL levels and leaf normalization | `q64_tree` |

`phase_patch.py` inserts the markers of `phase.h` at these places by exact text replacement (each anchor must match once). Both expansions re-enter E0 at the end, so the two sides have the same number of marker transitions (each costs a clock read, `marker_ns`). The first marker is at the API entry; the drivers close the open phase right after the call returns (for O expansion, after opening the context), then read the outer time. Attempts that are rejected add their time to the same rows.

## Checks

* The instrumented and twin builds must give byte-identical signatures (signing) and expanded keys (expansion) to the plain build; our expanded keys must match `../table1/inputs.json`. The drivers verify every signature with the implementation's verifier.
* The run refuses uncommitted code (`--allow-dirty` for test runs), exports the pinned commit with `git archive`, writes results outside the repository and records the build manifest, the patched-file hashes, the leaf object hash, the executable hashes and the marker cost (`marker_ns`, from 10^6 markers).

## Run

```sh
python3 -B benchmarks/phases/phases.py --pornin WORKDIR/up-pornin --out WORKDIR/phases-scalar --profile scalar
python3 -B benchmarks/phases/phases.py --pornin WORKDIR/up-pornin --out WORKDIR/phases-avx2 --profile avx2
```

Signing: 20 passes × keys × (4 warmups + 32 calls) per process; expansion: 5 passes × keys × (6 warmups + 128 calls) per process; six builds per measurement, rotated by key position and pass. The keys are those of the main benchmark. Output: `summary.json`, `phases_sign.csv.gz` and `phases_expand.csv.gz` (per call: pass, degree, key, position, implementation, build, counter, outer time, attempts and the phase times).

## Files

* `phases.py`: builds, runs and summarizes.
* `phase_patch.py`: marker positions for Pornin's `sign_ext.c` and for our sources.
* `phase.h`: the markers.
* `phase_sign.c`, `phase_expand.c`: drivers.
