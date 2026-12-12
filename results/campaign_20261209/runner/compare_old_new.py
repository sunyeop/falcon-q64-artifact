"""Old (campaign_20261207c) -> new (campaign_20261209) values of the numbers the papers quote."""
import json
from pathlib import Path

R = Path("<review_evidence>")
OLD, NEW = R / "campaign_20261207c", R / "campaign_20261209"
J = lambda base, p: json.loads((base / p).read_text())
rows = []


def add(name, f):
    try:
        o = f(OLD)
    except Exception as e:  # noqa: BLE001
        o = f"? ({type(e).__name__})"
    try:
        n = f(NEW)
    except Exception as e:  # noqa: BLE001
        n = f"? ({type(e).__name__})"
    rows.append((name, o, n))


P = {"scalar": "Portable", "avx2": "AVX2"}
for p in P:
    for kind in ("expand", "sign"):
        for n in ("512", "1024"):
            for fam in ("braga", "pornin", "ours"):
                add(f"T1 {P[p]} {kind} {n} {fam} (µs)",
                    lambda b, p=p, kind=kind, n=n, fam=fam: f"{J(b, f'{p}-{kind}/summary.json')['stats'][n][fam]['median_us']:.2f}")
            def faster(b, p=p, kind=kind, n=n):
                s = J(b, f"{p}-{kind}/summary.json")["stats"][n]
                other = min(("braga", "pornin"), key=lambda f: s[f]["median_us"])
                o, x = s[other]["median_us"], s["ours"]["median_us"]
                return f"{o / x:.2f}x / {100 * (1 - x / o):.2f}% (vs {other})"
            add(f"T1 {P[p]} {kind} {n} speedup vs faster baseline", faster)
            add(f"T1 {P[p]} {kind} {n} reduction vs Pornin",
                lambda b, p=p, kind=kind, n=n: f"{100 * (1 - J(b, f'{p}-{kind}/summary.json')['stats'][n]['ours']['median_us'] / J(b, f'{p}-{kind}/summary.json')['stats'][n]['pornin']['median_us']):.2f}%")
        if kind == "sign":
            for n in ("512", "1024"):
                add(f"H control {P[p]} sign {n} (µs)", lambda b, p=p, n=n: f"{J(b, f'{p}-sign/summary.json')['stats'][n]['hybrid']['median_us']:.2f}")
                if p == "avx2":
                    add(f"decoder control AVX2 sign {n} (µs)",
                        lambda b, n=n: f"{J(b, 'avx2-sign/summary.json')['stats'][n]['ours_scalar_decoder']['median_us']:.2f}")
for p in P:
    for n in ("512", "1024"):
        add(f"split {P[p]} {n}: P/H/O µs; leaf, other, total pp",
            lambda b, p=p, n=n: (lambda r: f"{r['P_us']:.2f}/{r['H_us']:.2f}/{r['O_us']:.2f}; {r['leaf_pp']:.2f}, {r['other_pp']:.2f}, {r['total_pp']:.2f}")(J(b, "decompose.json")[p][n]))
for p in P:
    for kind, impls, prow in (("sign", ("hybrid", "ours"), ("S0", "S1", "S2", "W", "S6", "S7")), ("expand", ("pornin", "ours"), ("E0", "E1", "E2", "E3"))):
        for n in ("512", "1024"):
            for impl in impls:
                add(f"phase {P[p]} {kind} {n} {impl}: rows ({'/'.join(prow)}) | A | U µs",
                    lambda b, p=p, kind=kind, n=n, impl=impl, prow=prow: (lambda r: "/".join(f"{r['rows_us'][x]:.2f}" for x in prow) + f" | {r['A_us']:.2f} | {r['U_us']:.2f}")(J(b, f"phases-{p}/summary.json")["results"][kind]["stats"][n][impl]["mean"]))
                if kind == "sign":
                    add(f"attempts/call {P[p]} {n} {impl}",
                        lambda b, p=p, n=n, impl=impl: f"{J(b, f'phases-{p}/summary.json')['results']['sign']['stats'][n][impl]['attempts_per_call']:.4f}")
for p in P:
    add(f"H replay {P[p]}: pairs replayed (trace + forced)",
        lambda b, p=p: (lambda d: f"{d['trace']['pairs']} + {d['forced_rejection']['pairs']} = {d['trace']['pairs'] + d['forced_rejection']['pairs']:,}")(J(b, f"h-diagnostics/{p}.json")["hybrid_diagnostics"]))
    add(f"H replay {P[p]}: signatures/attempts/blocks, isigma projections",
        lambda b, p=p: (lambda t: f"{t['signatures']}/{t['attempts']}/{t['blocks']}, {t['projected']}")(J(b, f"h-diagnostics/{p}.json")["hybrid_diagnostics"]["trace"]))
for p in P:
    for fam in ("pornin", "braga"):
        for n in ("512", "1024"):
            add(f"full-width {P[p]} {fam} {n}: full8 slowdown",
                lambda b, p=p, fam=fam, n=n: f"{J(b, f'fullbyte-{p}/summary.json')['stats'][n][fam]['full8']['slowdown_pct_of_medians']:.2f}%")
add("Memcheck: retry-build signatures differing from the normal build",
    lambda b: ", ".join(f"{k} {v} of 128" for k, v in J(b, "ct/summary.json")["retry_signatures_changed"].items()))
add("Memcheck: classification", lambda b: "passed" if not J(b, "ct/summary.json")["failures"] else "FAILED")
for mode in ("main", "forced"):
    add(f"C=Rust {mode}: Rust transcript", lambda b, mode=mode: J(b, f"c-vs-rust/{mode}/{mode}.json")["rust"]["transcript_sha256"][:16] + "…")
    add(f"C=Rust {mode}: retried inputs 512/1024",
        lambda b, mode=mode: "/".join(str(J(b, f"c-vs-rust/{mode}/{mode}.json")["attempts"][n]["retried_calls"]) for n in ("512", "1024")))
    add(f"C=Rust {mode}: rejected attempts 512+1024",
        lambda b, mode=mode: (lambda a: f"{a['512']['rejected_attempts']}+{a['1024']['rejected_attempts']} = {a['512']['rejected_attempts'] + a['1024']['rejected_attempts']:,}")(J(b, f"c-vs-rust/{mode}/{mode}.json")["attempts"]))
    add(f"C=Rust {mode}: largest attempt index",
        lambda b, mode=mode: str(max(J(b, f"c-vs-rust/{mode}/{mode}.json")["attempts"][n]["largest_index"] for n in ("512", "1024"))))
    add(f"C=Rust {mode}: two-byte labels 512+1024",
        lambda b, mode=mode: (lambda a: f"{a['512']['two_byte_labels']}+{a['1024']['two_byte_labels']} = {a['512']['two_byte_labels'] + a['1024']['two_byte_labels']}")(J(b, f"c-vs-rust/{mode}/{mode}.json")["attempts"]))
out = ["| Quantity | campaign_20261207c (f242c63) | campaign_20261209 (8a18779) |", "|---|---|---|"]
out += [f"| {a} | {b} | {c} |" for a, b, c in rows]
(NEW / "OLD_VS_NEW.md").write_text("# Old and new values of the quoted numbers\n\n" + "\n".join(out) + "\n")
print("\n".join(out))
