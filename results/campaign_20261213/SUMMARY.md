# Signing and key expansion on December 13, 2026

The times in Tables 2 and 4 of the [preliminary paper](../../paper/falcon_preliminary.pdf) come from [commit 816297c](https://github.com/sunyeop/falcon-q64-artifact/tree/816297c7b6bc6677767cd2f1458f6860214cfd1c). We used Clang 18.1.3 on an Intel Core i7-9700K under WSL2, pinned to logical CPU 3. The [protocol](../../benchmarks/table1/README.md) specifies the compiler flags, input keys and two upstream revisions.

Each signing driver links its signer directly. Each expansion timer calls a shared library with only its adapter functions exported. Both use separate function and data sections and linker garbage collection. The phase and full-width tests link their implementations directly into the drivers. The storage comparison in Table 3 covers expanded keys and signing contexts in bytes.

## Median thread CPU time per call in microseconds

| Profile | Implementation | Expand 512 | Sign 512 | Expand 1024 | Sign 1024 |
|---|---|---:|---:|---:|---:|
| Portable | De Almeida Braga et al. | 212.00 | 305.20 | 460.10 | 642.70 |
| Portable | Pornin | 169.40 | 317.20 | 363.70 | 654.10 |
| Portable | This work | 82.70 | 169.50 | 172.90 | 362.90 |
| Portable | Speedup over faster baseline | 2.05× | 1.80× | 2.10× | 1.77× |
| AVX2 | De Almeida Braga et al. | 189.20 | 272.30 | 411.30 | 573.75 |
| AVX2 | Pornin | 104.40 | 252.90 | 220.90 | 519.70 |
| AVX2 | This work | 57.20 | 104.90 | 118.80 | 222.80 |
| AVX2 | Speedup over faster baseline | 1.83× | 2.41× | 1.86× | 2.33× |

Each estimate pools 4,480 calls for Falcon-512 or 1,920 calls for Falcon-1024. We used seven keys for Falcon-512 and three for Falcon-1024. All 57,600 timed signatures and 7,200 warm-up signatures passed verification. The signing input and transcript hashes match the [December 9 run](../campaign_20261209/SUMMARY.md), which used a different linking procedure.

## Replacing the leaf sampler

The hybrid signer uses SamplerZAC in Pornin’s code. The last column gives the fraction of the total time saved by this change, calculated as (Pornin − hybrid) / (Pornin − ours).

| Profile | Degree | Pornin (µs) | Hybrid (µs) | Ours (µs) | Share |
|---|---:|---:|---:|---:|---:|
| Portable | 512 | 317.20 | 181.50 | 169.50 | 91.9% |
| Portable | 1024 | 654.10 | 390.20 | 362.90 | 90.6% |
| AVX2 | 512 | 252.90 | 116.70 | 104.90 | 92.0% |
| AVX2 | 1024 | 519.70 | 251.80 | 222.80 | 90.2% |

[The per-pass results](decompose.json) include the 95% bootstrap intervals. Separate phase measurements place the largest mean signing difference between the hybrid and our signer in traversal and leaf processing. For AVX2 the intervals for this phase include zero at both degrees.

On 16 keys per profile, an independent replay checked 1,229,824 pairs from 1,600 signatures and another 49,152 pairs from 32 tests with a forced rejection. No reciprocal standard deviation required clipping. The [portable](h-diagnostics/scalar.json) and [AVX2](h-diagnostics/avx2.json) reports record the two counts separately.

## Full-width SamplerZ comparison

Reading all eight bytes per proposal increased median signing time by 11.4–14.4% in Pornin’s code and 5.5–8.4% in the code of De Almeida Braga et al. Each range covers both degrees, both profiles and both full-width variants. These medians come from the separate 40-pass runs in [portable C](fullbyte-scalar/summary.json) and [AVX2](fullbyte-avx2/summary.json). All 76,800 timed signatures per profile passed verification.

## Verification and reproduction

From the repository root, check the archived link commands and ELF records, recompute the medians and reproduce the time differences and confidence intervals.

```sh
DATA=results/campaign_20261213
python3 -B benchmarks/table1/verify.py "$DATA" --require-uniform-linking
python3 -B benchmarks/table1/decompose.py "$DATA"
```

To repeat the timings on x86-64 Linux, use an empty directory outside the checkout. For the exact source snapshot use commit `816297c7b6bc6677767cd2f1458f6860214cfd1c`.

```sh
WORKDIR=$(mktemp -d)
bash benchmarks/table1/run.sh "$WORKDIR"
for profile in scalar avx2; do
    python3 -B benchmarks/phases/phases.py --pornin "$WORKDIR/up-pornin" \
        --out "$WORKDIR/phases-$profile" --cc clang-18 --cpu 3 --profile "$profile"
done
bash benchmarks/samplerz_fullbyte/run.sh "$WORKDIR"
```

The [16-key replay script](../campaign_20261209/runner/campaign_hdiag.py) also works at this commit. Set `S` to the checkout, `UP` to the work directory and `OUT` to a new directory outside the checkout, then run it with 100 rounds. The four full-width patches in each profile are identical to those in the December 9 archive. In the JSON manifests, `<checkout>`, `<work>` and `<tmp>` replace the absolute directory prefixes. The compressed per-call files are unchanged.
