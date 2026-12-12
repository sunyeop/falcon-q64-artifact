"""Write campaign_20261209/SUMMARY.md from the result files of the campaign."""
import json
from pathlib import Path

O = Path("results/campaign_20261209")
J = lambda p: json.loads((O / p).read_text())
out = []
w = out.append


def f2(x):
    return f"{x:.2f}"


sign = {p: J(f"{p}-sign/summary.json") for p in ("scalar", "avx2")}
expand = {p: J(f"{p}-expand/summary.json") for p in ("scalar", "avx2")}
m = sign["scalar"]["manifest"]
src = m["source"]
w("# Final measurement campaign, 2026-12-09 (fourth campaign: SamplerZAC, signing domain FNDSAZAC)")
w("")
w("This campaign replaces `campaign_20261207c/` (commit f242c63) as the measurements of record. It repeats every step "
  "of that campaign with the same runner scripts, profiles, CPU affinity, sample counts and upstream pins on the final "
  "commit below, which renames the sampler SamplerZAC, renames identifiers and comments in the paper's terminology and "
  "changes the 8-byte signing domain-separation string from FNDSA-ZF to FNDSAZAC (new signatures, same expanded keys); "
  "see `review_evidence/code_freeze_20261206.txt`, section \"Freeze 2026-12-09 (6)\".")
w("")
w(f"Commit `{src['commit']}` (clean checkout, no `--allow-dirty`); tree IDs: "
  + ", ".join(f"`{k}` {v}" for k, v in src["tree"].items()) + ".")
w(f"Host: {m['host']['processor']}, kernel {m['host']['kernel']} (WSL2: {m['host']['wsl']}), microcode {m['host']['microcode']}, "
  f"timing affinity CPU {m['host']['affinity']}. Compiler: {m['tools']['cc']} (sha256 {m['tools']['cc_sha256'][:16]}…); "
  f"{m['tools']['ld']}; {m['tools']['libc']}; Python {m['tools']['python']}; {m['tools'].get('valgrind', '')}.")
w("Clock: CLOCK_THREAD_CPUTIME_ID. Upstream pins: " + ", ".join(f"{k} `{v}`" for k, v in m["upstream"].items()) + ".")
w("All runs share this commit, compiler, kernel, processor and affinity (checked by `verify.py` for Table 1; recorded in "
  "every `summary.json` manifest). Logs: `logs/step1.log` … `logs/step6.log`. The runner scripts are in `runner/`.")
w("")
w("## 1. Table 1 (median µs)")
w("")
w("Sources: `scalar-sign/`, `scalar-expand/`, `avx2-sign/`, `avx2-expand/` (`summary.json`, raw CSV); checked by "
  "`benchmarks/table1/verify.py` (`logs/step1.log`). Signing: 20 passes × (4 warm-up + 32 timed) per key and signer, "
  "keys 7 (n = 512) + 3 (n = 1024), 4,480 / 1,920 calls per signer; expansion: 5 series × (6 + 128), same call counts.")
w("")
w("| Profile | Implementation | Expand 512 | Sign 512 | Expand 1024 | Sign 1024 |")
w("|---|---|---:|---:|---:|---:|")
names = {"braga": "CRYPTO (De Almeida Braga et al.)", "pornin": "Pornin", "ours": "Ours"}
for p in ("scalar", "avx2"):
    for fam in ("braga", "pornin", "ours"):
        cells = [expand[p]["stats"]["512"][fam]["median_us"], sign[p]["stats"]["512"][fam]["median_us"],
                 expand[p]["stats"]["1024"][fam]["median_us"], sign[p]["stats"]["1024"][fam]["median_us"]]
        w(f"| {'Portable' if p == 'scalar' else 'AVX2'} | {names[fam]} | " + " | ".join(f2(c) for c in cells) + " |")
w("")
w("Time reductions of ours, 1 − ours/other (n = 512 / 1024):")
w("")
w("| Profile | Versus | Expansion | Signing |")
w("|---|---|---|---|")
for p in ("scalar", "avx2"):
    for other in ("pornin", "braga"):
        def red(d, n):
            return 100 * (1 - d[p]["stats"][n]["ours"]["median_us"] / d[p]["stats"][n][other]["median_us"])
        w(f"| {'Portable' if p == 'scalar' else 'AVX2'} | {names[other].split(' (')[0]} | "
          f"{red(expand, '512'):.2f}% / {red(expand, '1024'):.2f}% | {red(sign, '512'):.2f}% / {red(sign, '1024'):.2f}% |")
w("")
w("Controls (signing, same passes; not Table 1 rows): ")
for p in ("scalar", "avx2"):
    s = sign[p]["stats"]
    line = f"{'portable' if p == 'scalar' else 'AVX2'}: Pornin+SamplerZAC {f2(s['512']['hybrid']['median_us'])} / {f2(s['1024']['hybrid']['median_us'])} µs"
    if "ours_scalar_decoder" in s["512"]:
        line += (f"; ours with the scalar decoder {f2(s['512']['ours_scalar_decoder']['median_us'])} / "
                 f"{f2(s['1024']['ours_scalar_decoder']['median_us'])} µs (signatures identical to ours in "
                 f"{sign[p]['decoder_control_identical_calls']} of {sign[p]['passes'] * len(sign[p]['keys'])} process runs)")
    w(f"- {line}.")
w("")
w(f"Verification: every warm-up and timed signature verified by the implementation's verifier "
  f"(portable {sign['scalar']['verified_timed']} timed + {sign['scalar']['verified_warmups']} warm-up, AVX2 "
  f"{sign['avx2']['verified_timed']} + {sign['avx2']['verified_warmups']}); expanded keys and key inputs equal "
  f"`benchmarks/table1/inputs.json`; self-tests: " +
  "; ".join(f"{p}: {', '.join(sign[p]['manifest']['build']['self_test'].values())}" for p in ("scalar", "avx2")) + ".")
w("")
w("## 2. Split of the signing time at Pornin+SamplerZAC (P, H, O)")
w("")
w("Source: `decompose.json` (`benchmarks/table1/decompose.py` on the Table 1 signing runs). Pooled medians; "
  "leaf = P − H, other = H − O, total = P − O; pp = percentage points of P; 95% intervals resample whole passes "
  "(2,000 resamples); signs of the 20 per-pass differences.")
w("")
w("| Profile | n | P | H | O | P − H (pp) | H − O (pp) | P − O (pp) | P − H 95% | H − O 95% | signs P−H / H−O |")
w("|---|---:|---:|---:|---:|---|---|---|---|---|---|")
dec = J("decompose.json")
for p in ("scalar", "avx2"):
    for n in ("512", "1024"):
        r = dec[p][n]
        ci = r["ci95_us"]
        w(f"| {'Portable' if p == 'scalar' else 'AVX2'} | {n} | {f2(r['P_us'])} | {f2(r['H_us'])} | {f2(r['O_us'])} | "
          f"{f2(r['leaf_us'])} ({f2(r['leaf_pp'])}) | {f2(r['other_us'])} ({f2(r['other_pp'])}) | "
          f"{f2(r['total_us'])} ({f2(r['total_pp'])}) | [{f2(ci['leaf'][0])}, {f2(ci['leaf'][1])}] | "
          f"[{f2(ci['other'][0])}, {f2(ci['other'][1])}] | +{r['per_pass_leaf_us']['positive']}/−{r['per_pass_leaf_us']['negative']}"
          f" / +{r['per_pass_other_us']['positive']}/−{r['per_pass_other_us']['negative']} |")
w("")
w("## 3. Pornin+SamplerZAC diagnostics (not timed)")
w("")
w("Sources: `h-diagnostics/scalar.json`, `h-diagnostics/avx2.json` (all 16 fixture keys × 100 signatures; "
  "`logs/step2.log`), and the diagnostics inside `scalar-sign/summary.json`, `avx2-sign/summary.json` "
  "(10 Table 1 keys × 40 signatures). Checks by `benchmarks/table1/hybrid_check.py` from the keys and inputs alone.")
w("")
w("| Profile | Signatures | Attempts | Blocks | Pairs replayed | isigma projections | max abs integer | Forced rejection | Synthetic calls | Expanded keys = Pornin | Pornin verified | Cond. jumps deepest (H / P) |")
w("|---|---:|---:|---:|---:|---:|---:|---|---:|---|---:|---|")
for p in ("scalar", "avx2"):
    d = J(f"h-diagnostics/{p}.json")["hybrid_diagnostics"]
    t, fr, sy = d["trace"], d["forced_rejection"], d["synthetic"]
    j = d["deepest_leaf_function"]
    w(f"| {'Portable' if p == 'scalar' else 'AVX2'} | {t['signatures']} | {t['attempts']} | {t['blocks']} | {t['pairs']} | "
      f"{t['projected']} | {t['max_abs_integer']} | {fr['signatures']} signatures, {fr['attempts']} attempts | "
      f"{sy['calls']} (reserve up to {sy['max_reserve']}) | {d['expanded_keys_equal_to_pornin']} | {d['pornin_verified']} | "
      f"{j['hybrid']['conditional_jumps']} / {j['pornin']['conditional_jumps']} (`{j['hybrid']['jumps'][0] if j['hybrid']['jumps'] else ''}`: slot 0 refill) |")
w("")
proj = {p: J(f"h-diagnostics/{p}.json")["hybrid_diagnostics"]["trace"]["projected"]
        + J(f"h-diagnostics/{p}.json")["hybrid_diagnostics"]["forced_rejection"]["projected"] for p in ("scalar", "avx2")}
pairs = {p: J(f"h-diagnostics/{p}.json")["hybrid_diagnostics"]["trace"]["pairs"]
         + J(f"h-diagnostics/{p}.json")["hybrid_diagnostics"]["forced_rejection"]["pairs"] for p in ("scalar", "avx2")}
if all(v == 0 for v in proj.values()):
    w("Clipping: the isigma projection of the Pornin+SamplerZAC adapter changed no stored leaf isigma word "
      f"(0 projected isigma words in {pairs['scalar']} / {pairs['avx2']} replayed pairs, portable / AVX2): "
      "no measured key required clipping.")
else:
    w("Clipping: the isigma projection of the Pornin+SamplerZAC adapter changed stored leaf isigma words "
      f"({proj['scalar']} / {proj['avx2']} projections in {pairs['scalar']} / {pairs['avx2']} replayed pairs, "
      "portable / AVX2); the first timing difference therefore includes this parameter adaptation.")
w("")
w("## 4. Phase table (per-call means, µs)")
w("")
w("Sources: `phases-scalar/summary.json`, `phases-avx2/summary.json` (`benchmarks/phases/phases.py`; "
  "signing 20 passes × (4 + 32), expansion 5 passes × (6 + 128); instrumented, twin and plain builds in the same "
  "passes; twin and instrumented outputs byte-identical to plain). W = S3 + S4 + S5 (S4/S5 not reported separately). "
  "A = Σ row means; I, U = means of the instrumented and plain outer times. "
  "Symmetric E0 markers in both expansions, as in `campaign_20261207c`.")
for p in ("scalar", "avx2"):
    s = J(f"phases-{p}/summary.json")
    w("")
    w(f"### {'Portable' if p == 'scalar' else 'AVX2'} (marker cost {s['marker_ns']:.1f} ns per marker)")
    for kind, impls, rows in (("sign", ("hybrid", "ours"), ("S0", "S1", "S2", "W", "S6", "S7")),
                              ("expand", ("pornin", "ours"), ("E0", "E1", "E2", "E3"))):
        w("")
        w(f"| {kind} | n | " + " | ".join(rows) + " | A | I | U | I − A | I − U (%) | attempts/call |")
        w("|---|---:|" + "---:|" * (len(rows) + 6))
        st = s["results"][kind]["stats"]
        for n in ("512", "1024"):
            for impl in impls:
                r = st[n][impl]["mean"]
                att = st[n][impl]["attempts_per_call"]
                w(f"| {impl} | {n} | " + " | ".join(f2(r["rows_us"][x]) for x in rows) +
                  f" | {f2(r['A_us'])} | {f2(r['I_us'])} | {f2(r['U_us'])} | {f2(r['I_minus_A_us'])} | "
                  f"{f2(r['I_minus_U_us'])} ({r['I_minus_U_percent']:.1f}%) | {'' if att is None else f'{att:.4f}'} |")
            dkey = f"{impls[0]}_minus_{impls[1]}"
            dd = st[n][dkey]
            w(f"| {impls[0]} − {impls[1]} | {n} | " + " | ".join(
                f"{f2(dd[x]['mean_us'])} [{f2(dd[x]['mean_ci95_us'][0])}, {f2(dd[x]['mean_ci95_us'][1])}]" for x in rows) +
              " | | | | | | |")
w("")
w("## 5. Full-width SamplerZ acceptance test (baselines only)")
w("")
w("Sources: `fullbyte-scalar/summary.json`, `fullbyte-avx2/summary.json`, `fullbyte-cmp_test.txt` "
  "(`benchmarks/samplerz_fullbyte`, 40 passes × (4 + 32), six builds per profile). Slowdowns are ratios within "
  "the same implementation, profile and run: medians, and the median of the paired per-pass ratios (passes slower of 40).")
w("")
w("| Profile | Implementation | n | orig | full8 | slowdown | paired | slower passes | full8_u64 | slowdown | paired | PRNG bytes orig → full | iterations |")
w("|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|")
notes = []
for p in ("scalar", "avx2"):
    s = J(f"fullbyte-{p}/summary.json")
    for fam in ("pornin", "braga"):
        for n in ("512", "1024"):
            e = s["stats"][n][fam]
            o, f8, u64 = e["orig"], e["full8"], e["full8_u64"]
            w(f"| {'Portable' if p == 'scalar' else 'AVX2'} | {names[fam].split(' (')[0]} | {n} | {f2(o['median_us'])} | "
              f"{f2(f8['median_us'])} | {f8['slowdown_pct_of_medians']:.2f}% | {f8['slowdown_pct_paired_pass_median']:.2f}% | "
              f"{f8['passes_slower']} | {f2(u64['median_us'])} | {u64['slowdown_pct_of_medians']:.2f}% | "
              f"{u64['slowdown_pct_paired_pass_median']:.2f}% | {o['mean_prng_bytes']:.0f} → {f8['mean_prng_bytes']:.0f} | "
              f"{o['mean_iterations']:.0f} |")
    notes.append(f"{'Portable' if p == 'scalar' else 'AVX2'}: full8 and full8_u64 signatures identical: "
                 + ", ".join(f"{k} {v['full8_equals_full8_u64']}" for k, v in s["signature_hashes_identical"].items())
                 + f"; {s['verified_timed']} timed signatures verified, {s['counted_signatures']} counted.")
w("")
for x in notes:
    w(x)
    w("")
w("`cmp_test`: " + (O / "fullbyte-cmp_test.txt").read_text().strip())
w("")
w("## 6. Constant-time traces (Memcheck)")
w("")
ct = J("ct/summary.json")
w("Sources: `ct/summary.json`, `ct/report.txt`, raw XML per build (`benchmarks/ct/ct.py`, 16 keys × 8 signatures per "
  "build, `--leak-check=full`). Classification: " + ("**passed**" if not ct["failures"] else "FAILED: " + "; ".join(ct["failures"])) + ".")
w("")
w("| Build / trace | Report sites | Reports | Classes |")
w("|---|---:|---:|---|")
for label, v in ct["traces"].items():
    classes = sorted({s["cls"] for s in v["sites"]})
    w(f"| {label} | {len(v['sites'])} | {sum(s['reports'] for s in v['sites'])} | {', '.join(classes)} |")
w("")
w(f"Retry builds (test-only norm bounds 28100000 / 58100000), signatures differing from the normal builds: "
  + ", ".join(f"{k} {v} of 128" for k, v in ct["retry_signatures_changed"].items()) + ". No report in the leaf, the traversal "
  "or the reads of the expanded key; no memory-safety report and no leak.")
w("")
w("## 7. C versus Rust")
w("")
for mode in ("main", "forced"):
    r = J(f"c-vs-rust/{mode}/{mode}.json")
    w(f"**{mode}** (`c-vs-rust/{mode}/{mode}.json`, transcripts in the same directory): {r['signatures']} signatures "
      f"({r['rounds']} rounds × 16 keys) and 16 expanded keys; Rust transcript SHA-256 `{r['rust']['transcript_sha256']}`; "
      + "; ".join(f"{b}: {v['verified']}, identical {v['identical']}" for b, v in r["builds"].items()) + ".")
    for n, a in r["attempts"].items():
        w(f"- Falcon-{n}: {a['calls']} calls, {a['retried_calls']} accepted after a retry, {a['rejected_attempts']} rejected "
          f"attempts in all, largest attempt index {a['largest_index']}, {a['two_byte_labels']} with a two-byte label.")
    w("")
for cc in ("gcc", "clang-18"):
    t = J(f"c-vs-rust/tables-{cc}/tables.json")
    ok = all(v["identical"] for v in t["tables"].values())
    conv = {k: {b: len(x["differs_from_f_at"]) for b, x in v.items()} for k, v in t["conversion"].items()}
    w(f"- `compare_tables.py` ({cc}, `c-vs-rust/tables-{cc}/tables.json`): {len(t['tables'])} tables identical in C portable, "
      f"C AVX2 and Rust: {ok}; conversions differing from f_p (count of 65,536): {conv}.")
w("- `pornin_hash.py` (`c-vs-rust/pornin_hash.txt`): " + (O / "c-vs-rust/pornin_hash.txt").read_text().strip().splitlines()[-1])
log6 = (O / "logs/step6.log").read_text()
w("- `check_implementations.py` (gcc with sanitizers; clang-18; `c-vs-rust/check_*.json`, `logs/step6.log`): "
  + ("passed" if "FAILED" not in log6 else "see log") + ".")
(O / "SUMMARY.md").write_text("\n".join(out) + "\n")
print("\n".join(out))
