# Signing and key expansion on December 13, 2026

The times in Tables 2 and 4 of the [preliminary paper](../../paper/falcon_preliminary.pdf) come from [commit d507414](https://github.com/sunyeop/falcon-q64-artifact/tree/d50741462759e14c2146ca01d707f68d6a1746ed). We used Clang 18.1.3 on an Intel Core i7-9700K under WSL2, pinned to logical CPU 3. The [protocol](../../benchmarks/table1/README.md) specifies the compiler flags, input keys and two upstream revisions.

Each signing driver links its signer directly. Each expansion timer calls a shared library with only its adapter functions exported. Both use separate function and data sections and linker garbage collection. The phase drivers link their implementations directly. Our signer takes 40 bytes of entropy from the caller, so its binaries omit `fndsa_sysrng`. The baselines retain their original interfaces. The storage comparison in Table 3 covers expanded keys and signing contexts in bytes.

## Median thread CPU time per call in microseconds

| Profile | Implementation | Expand 512 | Sign 512 | Expand 1024 | Sign 1024 |
|---|---|---:|---:|---:|---:|
| Portable | De Almeida Braga et al. | 216.60 | 313.30 | 472.15 | 660.60 |
| Portable | Pornin | 172.30 | 324.70 | 369.50 | 671.50 |
| Portable | This work | 87.30 | 171.90 | 182.60 | 373.45 |
| Portable | Speedup over faster baseline | 1.97× | 1.82× | 2.02× | 1.77× |
| AVX2 | De Almeida Braga et al. | 194.90 | 273.90 | 424.35 | 575.00 |
| AVX2 | Pornin | 106.90 | 253.90 | 229.70 | 519.65 |
| AVX2 | This work | 59.90 | 105.00 | 124.70 | 223.50 |
| AVX2 | Speedup over faster baseline | 1.78× | 2.42× | 1.84× | 2.33× |

Each estimate pools 4,480 calls for Falcon-512 or 1,920 calls for Falcon-1024. We used seven keys for Falcon-512 and three for Falcon-1024. All 57,600 timed signatures and 7,200 warm-up signatures passed verification. The two baseline binaries and the hybrid binary have the same SHA-256 digests as in the previous run. The signing input and transcript hashes match the [earlier run](../campaign_20261213/SUMMARY.md) with the same inputs and linker settings.

## Replacing the leaf sampler

The hybrid signer uses SamplerZAC in Pornin’s code. The difference includes the time saved by requesting fewer bytes from SHAKE256. The last column gives the fraction of the total time saved by this change, calculated as (Pornin − hybrid) / (Pornin − ours).

| Profile | Degree | Pornin (µs) | Hybrid (µs) | Ours (µs) | Share |
|---|---:|---:|---:|---:|---:|
| Portable | 512 | 324.70 | 185.00 | 171.90 | 91.4% |
| Portable | 1024 | 671.50 | 399.00 | 373.45 | 91.4% |
| AVX2 | 512 | 253.90 | 117.00 | 105.00 | 91.9% |
| AVX2 | 1024 | 519.65 | 250.60 | 223.50 | 90.8% |

[The per-pass results](decompose.json) include the 95% bootstrap intervals. The separate [portable](phases-scalar/summary.json) and [AVX2](phases-avx2/summary.json) phase runs use arithmetic means.

## Reproduction

Run the following commands from the repository root to verify the archived link commands, counts and timings and to recompute the confidence intervals.

```sh
DATA=results/campaign_20261213_d507414
python3 -B benchmarks/table1/verify.py "$DATA" --require-uniform-linking
python3 -B benchmarks/table1/decompose.py "$DATA"
```

To repeat the measurements on x86-64 Linux, start with a clean checkout of `d50741462759e14c2146ca01d707f68d6a1746ed`.

```sh
WORKDIR=$(mktemp -d)
bash benchmarks/table1/run.sh "$WORKDIR"
for profile in scalar avx2; do
    python3 -B benchmarks/phases/phases.py --pornin "$WORKDIR/up-pornin" \
        --out "$WORKDIR/phases-$profile" --cc clang-18 --cpu 3 --profile "$profile"
done
```

In the JSON manifests, `<checkout>`, `<work>` and `<tmp>` stand for the checkout, output and temporary directories. The compressed per-call files retain their original hashes.

The [full-width SamplerZ comparison](../campaign_20261213/SUMMARY.md#full-width-samplerz-comparison) and [independent hybrid replay](../campaign_20261213/SUMMARY.md#replacing-the-leaf-sampler) use the earlier data at revision `816297c`. The full-width comparison concerns the two published signers. The hybrid uses the same leaf object in both revisions.
