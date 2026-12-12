# Final measurement campaign, 2026-12-09 (fourth campaign: SamplerZAC, signing domain FNDSAZAC)

This campaign gives the measurements reported in the papers. It repeats every step of the earlier campaign at commit f242c63 with the same runner scripts, profiles, CPU affinity, sample counts and upstream pins on the commit below, which renames the sampler SamplerZAC and changes the 8-byte signing domain-separation string from FNDSA-ZF to FNDSAZAC (new signatures, same expanded keys). The old and new values of the quoted numbers are in `OLD_VS_NEW.md`. The C and Rust transcripts (`*.bin`, identical in all builds; SHA-256 in `c-vs-rust/main/main.json` and `c-vs-rust/forced/forced.json`) are not stored; `validation/compare_signatures.py --out DIR` regenerates them. The scripts in `runner/` contain the paths of the measurement machine.

Commit `8a187794b2ece344ea66fd5917bc7af5cf5ec9ff` (clean checkout, no `--allow-dirty`); tree IDs: `implementation/rust` cb515a741ee88731e8ad25c7717f159c31ff2445, `lean` e213cb9e2adc8bdc0ecc7c1c8c9ce953461aaef3, `implementation/c` 25ef2813db8224b3770e8be0cd0f5dd36d3fc701, `benchmarks` 06ebb5ebe603dc1e9141be0b2a167c60ee0ab938.
Host: Intel(R) Core(TM) i7-9700K CPU @ 3.60GHz, kernel 6.18.58.1-microsoft-standard-WSL2 (WSL2: True), microcode 0xffffffff, timing affinity CPU [3]. Compiler: Ubuntu clang version 18.1.3 (1ubuntu1) (sha256 8ef402d453d1ba49…); GNU ld (GNU Binutils for Ubuntu) 2.42; ldd (Ubuntu GLIBC 2.39-0ubuntu8.9) 2.39; Python 3.12.3; valgrind-3.22.0.
Clock: CLOCK_THREAD_CPUTIME_ID. Upstream pins: braga `ad1e5bf7714d53230ad457364db8a46a1b459c94`, pornin `10e9c031bce4705965305bb7e5923f8cd8e286e5`.
All runs share this commit, compiler, kernel, processor and affinity (checked by `verify.py` for Table 1; recorded in every `summary.json` manifest). Logs: `logs/step1.log` … `logs/step6.log`. The runner scripts are in `runner/`.

## 1. Table 1 (median µs)

Sources: `scalar-sign/`, `scalar-expand/`, `avx2-sign/`, `avx2-expand/` (`summary.json`, raw CSV); checked by `benchmarks/table1/verify.py` (`logs/step1.log`). Signing: 20 passes × (4 warm-up + 32 timed) per key and signer, keys 7 (n = 512) + 3 (n = 1024), 4,480 / 1,920 calls per signer; expansion: 5 series × (6 + 128), same call counts.

| Profile | Implementation | Expand 512 | Sign 512 | Expand 1024 | Sign 1024 |
|---|---|---:|---:|---:|---:|
| Portable | CRYPTO (De Almeida Braga et al.) | 208.70 | 305.20 | 454.20 | 639.50 |
| Portable | Pornin | 168.20 | 316.70 | 357.30 | 652.90 |
| Portable | Ours | 79.90 | 169.10 | 166.80 | 361.20 |
| AVX2 | CRYPTO (De Almeida Braga et al.) | 188.90 | 269.70 | 410.10 | 565.50 |
| AVX2 | Pornin | 104.50 | 251.30 | 220.90 | 514.40 |
| AVX2 | Ours | 57.10 | 105.10 | 119.00 | 222.10 |

Time reductions of ours, 1 − ours/other (n = 512 / 1024):

| Profile | Versus | Expansion | Signing |
|---|---|---|---|
| Portable | Pornin | 52.50% / 53.32% | 46.61% / 44.68% |
| Portable | CRYPTO | 61.72% / 63.28% | 44.59% / 43.52% |
| AVX2 | Pornin | 45.36% / 46.13% | 58.18% / 56.82% |
| AVX2 | CRYPTO | 69.77% / 70.98% | 61.03% / 60.73% |

Controls (signing, same passes; not Table 1 rows): 
- portable: Pornin+SamplerZAC 182.70 / 393.60 µs.
- AVX2: Pornin+SamplerZAC 116.10 / 247.70 µs; ours with the scalar decoder 113.10 / 238.00 µs (signatures identical to ours in 200 of 200 process runs).

Verification: every warm-up and timed signature verified by the implementation's verifier (portable 25600 timed + 3200 warm-up, AVX2 32000 + 4000); expanded keys and key inputs equal `benchmarks/table1/inputs.json`; self-tests: scalar: self-test passed: SIMD=0; avx2: self-test passed: SIMD=auto, self-test passed: SIMD=auto.

## 2. Split of the signing time at Pornin+SamplerZAC (P, H, O)

Source: `decompose.json` (`benchmarks/table1/decompose.py` on the Table 1 signing runs). Pooled medians; leaf = P − H, other = H − O, total = P − O; pp = percentage points of P; 95% intervals resample whole passes (2,000 resamples); signs of the 20 per-pass differences.

| Profile | n | P | H | O | P − H (pp) | H − O (pp) | P − O (pp) | P − H 95% | H − O 95% | signs P−H / H−O |
|---|---:|---:|---:|---:|---|---|---|---|---|---|
| Portable | 512 | 316.70 | 182.70 | 169.10 | 134.00 (42.31) | 13.60 (4.29) | 147.60 (46.61) | [133.70, 134.40] | [13.40, 13.80] | +20/−0 / +20/−0 |
| Portable | 1024 | 652.90 | 393.60 | 361.20 | 259.30 (39.72) | 32.40 (4.96) | 291.70 (44.68) | [258.35, 260.30] | [31.15, 33.80] | +20/−0 / +20/−0 |
| AVX2 | 512 | 251.30 | 116.10 | 105.10 | 135.20 (53.80) | 11.00 (4.38) | 146.20 (58.18) | [134.80, 135.60] | [10.90, 11.10] | +20/−0 / +20/−0 |
| AVX2 | 1024 | 514.40 | 247.70 | 222.10 | 266.70 (51.85) | 25.60 (4.98) | 292.30 (56.82) | [266.20, 267.30] | [25.20, 26.20] | +20/−0 / +20/−0 |

## 3. Pornin+SamplerZAC diagnostics (not timed)

Sources: `h-diagnostics/scalar.json`, `h-diagnostics/avx2.json` (all 16 fixture keys × 100 signatures; `logs/step2.log`), and the diagnostics inside `scalar-sign/summary.json`, `avx2-sign/summary.json` (10 Table 1 keys × 40 signatures). Checks by `benchmarks/table1/hybrid_check.py` from the keys and inputs alone.

| Profile | Signatures | Attempts | Blocks | Pairs replayed | isigma projections | max abs integer | Forced rejection | Synthetic calls | Expanded keys = Pornin | Pornin verified | Cond. jumps deepest (H / P) |
|---|---:|---:|---:|---:|---:|---:|---|---:|---|---:|---|
| Portable | 1600 | 1601 | 19216 | 1229824 | 0 | 81 | 32 signatures, 64 attempts | 1512 (reserve up to 12) | True | 1600 | 1 / 0 (`jne    149a <x_ffsamp_expkey_fft_deepest+0x11a>`: slot 0 refill) |
| AVX2 | 1600 | 1601 | 19216 | 1229824 | 0 | 81 | 32 signatures, 64 attempts | 1512 (reserve up to 12) | True | 1600 | 1 / 0 (`jne    1473 <x_ffsamp_expkey_fft_deepest+0x123>`: slot 0 refill) |

Clipping: the isigma projection of the Pornin+SamplerZAC adapter changed no stored leaf isigma word (0 projected isigma words in 1278976 / 1278976 replayed pairs, portable / AVX2): no measured key required clipping.

## 4. Phase table (per-call means, µs)

Sources: `phases-scalar/summary.json`, `phases-avx2/summary.json` (`benchmarks/phases/phases.py`; signing 20 passes × (4 + 32), expansion 5 passes × (6 + 128); instrumented, twin and plain builds in the same passes; twin and instrumented outputs byte-identical to plain). W = S3 + S4 + S5 (S4/S5 not reported separately). A = Σ row means; I, U = means of the instrumented and plain outer times. Symmetric E0 markers in both expansions, as in `campaign_20261207c`.

### Portable (marker cost 521.6 ns per marker)

| sign | n | S0 | S1 | S2 | W | S6 | S7 | A | I | U | I − A | I − U (%) | attempts/call |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| hybrid | 512 | 2.56 | 6.13 | 26.55 | 112.28 | 40.31 | 3.76 | 191.59 | 192.71 | 187.98 | 1.12 | 4.73 (2.5%) | 1.0002 |
| ours | 512 | 2.72 | 6.32 | 26.88 | 99.92 | 40.80 | 3.54 | 180.18 | 181.30 | 174.88 | 1.12 | 6.41 (3.7%) | 1.0004 |
| hybrid − ours | 512 | -0.16 [-0.22, -0.09] | -0.19 [-0.34, -0.08] | -0.33 [-0.89, 0.07] | 12.36 [9.83, 15.00] | -0.49 [-1.18, 0.08] | 0.22 [0.14, 0.29] | | | | | | |
| hybrid | 1024 | 2.61 | 10.68 | 55.85 | 235.71 | 84.36 | 6.85 | 396.07 | 397.22 | 400.25 | 1.14 | -3.03 (-0.8%) | 1.0031 |
| ours | 1024 | 3.01 | 11.07 | 56.08 | 211.84 | 85.25 | 10.46 | 377.71 | 378.90 | 368.62 | 1.19 | 10.28 (2.8%) | 1.0021 |
| hybrid − ours | 1024 | -0.40 [-0.51, -0.30] | -0.39 [-0.54, -0.26] | -0.22 [-1.06, 0.42] | 23.88 [21.07, 26.02] | -0.89 [-2.07, 0.07] | -3.61 [-11.89, 0.57] | | | | | | |

| expand | n | E0 | E1 | E2 | E3 | A | I | U | I − A | I − U (%) | attempts/call |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| pornin | 512 | 4.08 | 44.16 | 50.92 | 74.18 | 173.34 | 174.40 | 171.17 | 1.06 | 3.23 (1.9%) |  |
| ours | 512 | 4.59 | 23.96 | 32.06 | 24.80 | 85.42 | 86.49 | 82.26 | 1.08 | 4.23 (5.1%) |  |
| pornin − ours | 512 | -0.51 [-0.85, -0.29] | 20.20 [18.27, 21.41] | 18.86 [16.65, 20.11] | 49.38 [47.82, 50.48] | | | | | | |
| pornin | 1024 | 6.08 | 94.79 | 107.77 | 162.68 | 371.32 | 372.48 | 386.84 | 1.16 | -14.36 (-3.7%) |  |
| ours | 1024 | 6.87 | 47.68 | 68.19 | 52.24 | 174.99 | 176.14 | 171.88 | 1.15 | 4.26 (2.5%) |  |
| pornin − ours | 1024 | -0.80 [-1.05, -0.53] | 47.11 [45.63, 49.79] | 39.58 [38.41, 40.95] | 110.43 [107.92, 114.36] | | | | | | |

### AVX2 (marker cost 518.0 ns per marker)

| sign | n | S0 | S1 | S2 | W | S6 | S7 | A | I | U | I − A | I − U (%) | attempts/call |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| hybrid | 512 | 2.44 | 5.75 | 6.09 | 98.14 | 8.90 | 2.68 | 124.00 | 125.13 | 118.02 | 1.13 | 7.11 (6.0%) | 1.0002 |
| ours | 512 | 2.57 | 5.80 | 6.16 | 86.09 | 9.03 | 2.70 | 112.35 | 113.46 | 107.23 | 1.12 | 6.23 (5.8%) | 1.0004 |
| hybrid − ours | 512 | -0.13 [-0.18, -0.07] | -0.05 [-0.26, 0.13] | -0.07 [-0.24, 0.10] | 12.05 [10.04, 14.21] | -0.13 [-0.37, 0.11] | -0.02 [-0.08, 0.05] | | | | | | |
| hybrid | 1024 | 2.45 | 10.01 | 12.14 | 209.84 | 17.78 | 4.68 | 256.91 | 258.02 | 255.68 | 1.12 | 2.34 (0.9%) | 1.0031 |
| ours | 1024 | 2.94 | 10.36 | 12.34 | 187.13 | 18.47 | 4.77 | 236.00 | 237.20 | 230.17 | 1.19 | 7.02 (3.1%) | 1.0021 |
| hybrid − ours | 1024 | -0.48 [-0.64, -0.34] | -0.35 [-0.78, -0.03] | -0.20 [-0.73, 0.18] | 22.71 [15.32, 27.80] | -0.69 [-1.40, -0.16] | -0.09 [-0.26, 0.07] | | | | | | |

| expand | n | E0 | E1 | E2 | E3 | A | I | U | I − A | I − U (%) | attempts/call |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| pornin | 512 | 3.72 | 10.27 | 28.22 | 65.82 | 108.03 | 109.09 | 108.60 | 1.06 | 0.49 (0.5%) |  |
| ours | 512 | 3.92 | 9.65 | 22.79 | 22.68 | 59.04 | 60.09 | 57.39 | 1.06 | 2.71 (4.7%) |  |
| pornin − ours | 512 | -0.20 [-0.25, -0.15] | 0.62 [0.47, 0.80] | 5.43 [5.27, 5.60] | 43.14 [42.93, 43.35] | | | | | | |
| pornin | 1024 | 5.43 | 21.11 | 58.03 | 143.03 | 227.59 | 228.64 | 224.12 | 1.05 | 4.52 (2.0%) |  |
| ours | 1024 | 5.89 | 20.01 | 49.61 | 49.39 | 124.90 | 125.98 | 121.35 | 1.08 | 4.63 (3.8%) |  |
| pornin − ours | 1024 | -0.47 [-0.60, -0.32] | 1.10 [0.57, 1.60] | 8.42 [6.69, 9.75] | 93.64 [91.56, 94.91] | | | | | | |

## 5. Full-width SamplerZ acceptance test (baselines only)

Sources: `fullbyte-scalar/summary.json`, `fullbyte-avx2/summary.json`, `fullbyte-cmp_test.txt` (`benchmarks/samplerz_fullbyte`, 40 passes × (4 + 32), six builds per profile). Slowdowns are ratios within the same implementation, profile and run: medians, and the median of the paired per-pass ratios (passes slower of 40).

| Profile | Implementation | n | orig | full8 | slowdown | paired | slower passes | full8_u64 | slowdown | paired | PRNG bytes orig → full | iterations |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|
| Portable | Pornin | 512 | 314.70 | 353.70 | 12.39% | 12.22% | 40 | 352.40 | 11.98% | 11.85% | 19591 → 32067 | 1780 |
| Portable | Pornin | 1024 | 648.80 | 724.30 | 11.64% | 11.65% | 40 | 722.90 | 11.42% | 11.54% | 38612 → 63178 | 3509 |
| Portable | CRYPTO | 512 | 302.80 | 324.00 | 7.00% | 6.90% | 40 | 320.10 | 5.71% | 5.74% | 19578 → 32009 | 1779 |
| Portable | CRYPTO | 1024 | 634.50 | 676.80 | 6.67% | 6.59% | 40 | 669.00 | 5.44% | 5.47% | 38589 → 63072 | 3507 |
| AVX2 | Pornin | 512 | 250.00 | 284.80 | 13.92% | 14.09% | 40 | 283.60 | 13.44% | 13.51% | 19591 → 32067 | 1780 |
| AVX2 | Pornin | 1024 | 511.70 | 581.30 | 13.60% | 13.65% | 40 | 578.80 | 13.11% | 13.13% | 38612 → 63178 | 3509 |
| AVX2 | CRYPTO | 512 | 268.00 | 290.80 | 8.51% | 8.56% | 40 | 284.90 | 6.31% | 6.33% | 19578 → 32009 | 1779 |
| AVX2 | CRYPTO | 1024 | 564.60 | 606.70 | 7.46% | 7.33% | 40 | 597.00 | 5.74% | 5.74% | 38589 → 63072 | 3507 |

Portable: full8 and full8_u64 signatures identical: pornin True, braga True; 76800 timed signatures verified, 76800 counted.

AVX2: full8 and full8_u64 signatures identical: pornin True, braga True; 76800 timed signatures verified, 76800 counted.

`cmp_test`: tests=200000000 equal_pairs=22303523 mismatches=0

## 6. Constant-time traces (Memcheck)

Sources: `ct/summary.json`, `ct/report.txt`, raw XML per build (`benchmarks/ct/ct.py`, 16 keys × 8 signatures per build, `--leak-check=full`). Classification: **passed**.

| Build / trace | Report sites | Reports | Classes |
|---|---:|---:|---|
| gcc-0 sign | 8 | 577495 | accept_retry, center_range, encoding, hash_to_point |
| gcc-0 expand | 6 | 144 | expansion_admission, open_admission, tree_admission |
| gcc-auto sign | 8 | 577495 | accept_retry, center_range, encoding, hash_to_point |
| gcc-auto expand | 6 | 144 | expansion_admission, open_admission, tree_admission |
| clang-18-0 sign | 7 | 518141 | accept_retry, center_range, encoding, hash_to_point |
| clang-18-0 expand | 6 | 144 | expansion_admission, open_admission, tree_admission |
| clang-18-auto sign | 7 | 518141 | accept_retry, center_range, encoding, hash_to_point |
| clang-18-auto expand | 6 | 144 | expansion_admission, open_admission, tree_admission |
| gcc-0-retry sign | 8 | 834707 | accept_retry, center_range, encoding, hash_to_point |
| clang-18-auto-retry sign | 7 | 613866 | accept_retry, center_range, encoding, hash_to_point |

Retry builds (test-only norm bounds 28100000 / 58100000), signatures differing from the normal builds: gcc-0-retry 59 of 128, clang-18-auto-retry 59 of 128. No report in the leaf, the traversal or the reads of the expanded key; no memory-safety report and no leak.

## 7. C versus Rust

**main** (`c-vs-rust/main/main.json`, transcripts in the same directory): 12800 signatures (800 rounds × 16 keys) and 16 expanded keys; Rust transcript SHA-256 `0ec887f0a2b9d846989eacbd617659b78a5af92d4fb169ff003dcce352a562e0`; gcc portable: 12800 signatures accepted by fndsa_verify, identical True; gcc AVX2: 12800 signatures accepted by fndsa_verify, identical True; clang-18 portable: 12800 signatures accepted by fndsa_verify, identical True; clang-18 AVX2: 12800 signatures accepted by fndsa_verify, identical True.
- Falcon-512: 6400 calls, 2 accepted after a retry, 2 rejected attempts in all, largest attempt index 1, 0 with a two-byte label.
- Falcon-1024: 6400 calls, 10 accepted after a retry, 10 rejected attempts in all, largest attempt index 1, 0 with a two-byte label.

**forced** (`c-vs-rust/forced/forced.json`, transcripts in the same directory): 128 signatures (8 rounds × 16 keys) and 16 expanded keys; Rust transcript SHA-256 `5faaf38292014f7f41555166ae617681a386d1f037f262b17187c30ff026eac5`; gcc portable: 128 signatures accepted by fndsa_verify, identical True; gcc AVX2: 128 signatures accepted by fndsa_verify, identical True; clang-18 portable: 128 signatures accepted by fndsa_verify, identical True; clang-18 AVX2: 128 signatures accepted by fndsa_verify, identical True.
- Falcon-512: 64 calls, 64 accepted after a retry, 12598 rejected attempts in all, largest attempt index 951, 33 with a two-byte label.
- Falcon-1024: 64 calls, 64 accepted after a retry, 10417 rejected attempts in all, largest attempt index 1053, 30 with a two-byte label.

- `compare_tables.py` (gcc, `c-vs-rust/tables-gcc/tables.json`): 18 tables identical in C portable, C AVX2 and Rust: True; conversions differing from f_p (count of 65,536): {'conversion.mq2_signed_to_int': {'C portable': 0, 'C AVX2': 1, 'Rust': 0}, 'conversion.mq_signed_to_int': {'C portable': 0, 'C AVX2': 1, 'Rust': 0}}.
- `compare_tables.py` (clang-18, `c-vs-rust/tables-clang-18/tables.json`): 18 tables identical in C portable, C AVX2 and Rust: True; conversions differing from f_p (count of 65,536): {'conversion.mq2_signed_to_int': {'C portable': 0, 'C AVX2': 1, 'Rust': 0}, 'conversion.mq_signed_to_int': {'C portable': 0, 'C AVX2': 1, 'Rust': 0}}.
- `pornin_hash.py` (`c-vs-rust/pornin_hash.txt`): 16 of 16 keys: our stored hash of f and g equals Pornin's hashed_fg and SHAKE256(f || g)[0:40]
- `check_implementations.py` (gcc with sanitizers; clang-18; `c-vs-rust/check_*.json`, `logs/step6.log`): passed.
