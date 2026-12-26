"""Memcheck traces of the main C library: signing, key expansion and opening
an expanded key, with every report classified by call site.

Builds: GCC and Clang 18, each in the portable (SIMD=0) and AVX2 (SIMD=auto)
profile, with the signing benchmark flags plus -g; and test-only copies with
lowered squared-norm bounds (GCC portable, Clang AVX2), in which about half of
the candidates are rejected. A missing compiler or Valgrind is an error.

Traces per build:
  sign    ct_sign.c: the expanded key (after its header byte) and the entropy
          are secret; 16 keys x ROUNDS signatures, each verified.
  expand  ct_expand.c (normal builds): the encoded f, g, F are secret; valid
          keys, keys rejected by the expansion and expanded keys refused when
          opened.
Each report (kind, innermost source location, function, caller) must fall
in an allowed class below with a kind allowed for that class: only
uninitialised-condition reports, and for the encoder also uninitialised
values (the encoding of the published s1). Any other Memcheck kind (invalid
read or write, invalid free, overlap, invalid jump, system-call parameter,
leaks, ...) is a memory-safety failure wherever it occurs. A report outside
the classes, or a required class that a trace never reaches, also fails the
run. The raw XML, the flags, the object and
driver hashes, the outputs and the manifest of benchmarks/table1 are kept in
the output directory, which must lie outside the repository.

Memcheck follows data dependencies in the executed binary: it reports
conditional jumps and memory addresses that depend on the secret inputs. It
does not model timing from instruction latencies, caches or speculation.
Usage: python3 -B benchmarks/ct/ct.py --out DIR [--rounds 8] [--allow-dirty]
"""
import argparse
import hashlib
import json
import shutil
import subprocess
import sys
import xml.etree.ElementTree as ET
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "table1"))
from comparators import check_outside, check_unchanged, export_ours, manifest, pin_source, run_logged, sha  # noqa: E402

COMPILERS = ("gcc", "clang-18")
BASE = "-O3 -DNDEBUG -std=gnu11 -fno-strict-aliasing -fPIC -mtune=generic -g"
NORMS = (("34034726u", "70265242u"), ("28100000u", "58100000u"))
RETRY_BUILDS = (("gcc", "0"), ("clang-18", "auto"))

# Allowed classes. Our sources: the source lines of the anchors (and the line
# after each, where a compiler may place the branch of a one-line condition).
# c-fn-dsa: whole functions.
OURS = {
    "sign": [
        ("accept_retry", "sign_direct.c",
         ["if (accepted < 0 || attempt == UINT64_MAX) break;", "if (!accepted) continue;"],
         "acceptance of an attempt: a rejected attempt is discarded and the next one uses a fresh salt and "
         "pseudorandom stream; the accepted attempt is public through its salt"),
        ("center_range", "sign_direct.c",
         ["if (!sample_pair(k, z0, z1, c0, w->tree, stream)) return -1;", "return !st.bad_center;"],
         "center range exception: signing fails, which is public"),
        ("encoder_result", "sign_direct.c",
         ["if (comp_encode(l, (int16_t *)w.z1, sig + 41, outlen - 41)) {",
          "if (!written) memset(sig, 0, outlen);"],
         "result of encoding the accepted candidate and of the call, which the signature and the return value publish"),
    ],
    "expand": [
        ("expansion_admission", "candidate_hybrid.c",
         ["if (bad)\n", "if (!q64_hybrid_spectrum((unsigned)n, gram, cross, diag, root, work))",
          "if (!q64_tree((unsigned)n, diag, leaf, leaf + FALCON_WORD_BYTES * n, work))",
          "    if (!result)\n        memset(out, 0, size);"],
         "admission of the secret key: the expansion of an invalid key fails, which is public"),
        ("tree_admission", "selected-tree.c", ["    if (bad) {\n"],
         "range check of the Gram diagonal in q64_tree: a failure rejects the key"),
        ("open_admission", "sign_direct.c", ["if (bad) return NULL;"],
         "opening an expanded key: an invalid key is refused, which is public"),
    ],
}
VENDOR = {
    "sign": [
        ("encoding", "codec.c", "fndsa_comp_encode", "compressed encoding of s1, which the signature publishes"),
        ("hash_to_point", "util.c", "fndsa_hash_to_point", "hashing the salt, which the signature publishes"),
    ],
    "expand": [],
}
# Memcheck kinds allowed per class; every other kind fails.
KINDS = {"encoding": {"UninitCondition", "UninitValue"}}
DATA_KINDS = {"UninitCondition", "UninitValue"}
REQUIRED = {"sign": ("accept_retry", "center_range", "encoding", "hash_to_point"),
            "expand": ("expansion_admission", "open_admission")}


def anchor_lines(src, kind):
    """Allowed (file, line) pairs per class, from the anchors in the sources."""
    lines = {}
    for name, filename, anchors, _ in OURS[kind]:
        text = (src / "src" / filename).read_text()
        for anchor in anchors:
            if text.count(anchor) != 1:
                raise SystemExit(f"{filename}: anchor {anchor!r} found {text.count(anchor)} times")
            line = text[:text.index(anchor)].count("\n") + 1
            for l in (line, line + 1):
                lines[filename, l] = name
    return lines


def classify(xml, kind, lines):
    root = ET.parse(xml).getroot()
    counts = {e.findtext("unique"): int(e.findtext("count")) for e in root.findall("errorcounts/pair")}
    sites = {}
    for e in root.findall("error"):
        frames = e.findall("stack/frame")
        top = next((f for f in frames if f.findtext("line")), frames[0])
        fn, line = top.findtext("fn") or "?", int(top.findtext("line") or 0)
        file = Path(top.findtext("file") or "?").name
        caller = next((f.findtext("fn") for f in frames[frames.index(top) + 1:] if f.findtext("fn")), "-")
        cls = lines.get((file, line))
        if cls is None:
            cls = next((name for name, f, function, _ in VENDOR[kind] if f == file and fn == function), "NEW")
        report_kind = e.findtext("kind")
        if report_kind not in DATA_KINDS:
            cls = "MEMORY_ERROR"
        elif cls != "NEW" and report_kind not in KINDS.get(cls, {"UninitCondition"}):
            cls = "NEW"
        key = (report_kind, file, line, fn, caller, cls)
        sites[key] = sites.get(key, 0) + counts.get(e.findtext("unique"), 1)
    return [dict(kind=k[0], file=k[1], line=k[2], function=k[3], caller=k[4], cls=k[5], reports=c)
            for k, c in sorted(sites.items())]


def build(cc, simd, src, out):
    if simd == "auto":
        arch, flags = "-march=x86-64-v3", "-march=x86-64-v3"
    elif "clang" in subprocess.check_output([cc, "--version"], text=True):
        arch, flags = "-march=x86-64", "-march=x86-64 -fno-vectorize -fno-slp-vectorize"
    else:
        arch, flags = "-march=x86-64", "-march=x86-64 -fno-tree-vectorize -fno-tree-slp-vectorize"
    cflags = f"{BASE} {flags}"
    run_logged(["make", "-j4", "-C", src, f"CC={cc}", f"SIMD={simd}", f"BUILD={out}", f"CFLAGS={cflags}",
                "SAMPLER=shared", "SCALAR_DECODER=0",
                str(out / "libfalcon_q64.a")])
    for driver in ("ct_sign", "ct_expand"):
        run_logged([cc, "-O2", "-g", arch, f"-I{src}/include", f"-I{src}/vendor/c-fn-dsa", HERE / f"{driver}.c",
                    out / "libfalcon_q64.a", "-lm", "-o", out / driver])
    hashes = {p.name: sha(p) for p in sorted(out.iterdir()) if p.suffix in (".o", ".a") or p.name.startswith("ct_")}
    return dict(cc=cc, simd=simd, cflags=cflags, driver_flags=f"-O2 -g {arch}", sha256=hashes)


def trace(exe_args, xml):
    subprocess.run(["valgrind", "--tool=memcheck", "--error-limit=no", "--num-callers=8", "--leak-check=full", "--xml=yes",
                    f"--xml-file={xml}", *map(str, exe_args)], check=True, stdout=subprocess.PIPE,
                   stderr=subprocess.DEVNULL, text=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--rounds", type=int, default=8)
    parser.add_argument("--allow-dirty", action="store_true",
                        help="Allow uncommitted code (test runs only; results are not recorded)")
    args = parser.parse_args()
    for tool in (*COMPILERS, "valgrind"):
        if not shutil.which(tool):
            raise SystemExit(f"{tool} is required")
    state = pin_source(args.allow_dirty)
    out = check_outside(args.out)
    out.mkdir(parents=True, exist_ok=True)
    if (out / "summary.json").exists():
        raise SystemExit("Choose a fresh output directory")
    with TemporaryDirectory(prefix="falcon-ct-") as temp:
        work = Path(temp)
        ours = export_ours(work / "ours", state)
        src = ours / "implementation/c"
        keys = ours / "implementation/keys"
        retry_src = work / "retry/c"
        shutil.copytree(src, retry_src)
        text = (retry_src / "src/sign_direct.c").read_text()
        for old, new in zip(*NORMS):
            if text.count(old) != 1:
                raise SystemExit("unexpected norm bounds")
            text = text.replace(old, new)
        (retry_src / "src/sign_direct.c").write_text(text)
        runs, builds, failures = {}, {}, []
        plan = [(cc, simd, False) for cc in COMPILERS for simd in ("0", "auto")]
        plan += [(cc, simd, True) for cc, simd in RETRY_BUILDS]
        for cc, simd, retry in plan:
            label = f"{cc}-{simd}" + ("-retry" if retry else "")
            b = out / label
            b.mkdir()
            source = retry_src if retry else src
            builds[label] = build(shutil.which(cc), simd, source, b)
            kinds = ("sign",) if retry else ("sign", "expand")
            for kind in kinds:
                xml = b / f"{kind}.xml"
                if kind == "sign":
                    trace([b / "ct_sign", keys, args.rounds, b / "signatures.bin"], xml)
                else:
                    trace([b / "ct_expand", keys, b / "expanded.bin"], xml)
                sites = classify(xml, kind, anchor_lines(source, kind))
                seen = {s["cls"] for s in sites}
                missing = [c for c in REQUIRED[kind] if c not in seen]
                new = [s for s in sites if s["cls"] == "NEW"]
                memory = [s for s in sites if s["cls"] == "MEMORY_ERROR"]
                if missing:
                    failures.append(f"{label} {kind}: required classes not reached: {missing}")
                if new:
                    failures.append(f"{label} {kind}: {len(new)} unclassified report sites")
                if memory:
                    failures.append(f"{label} {kind}: {len(memory)} memory-safety report sites")
                runs[label, kind] = dict(sites=sites, missing=missing, xml_sha256=sha(xml))
        # Outputs: identical across the normal builds; the retry builds differ
        # from them in some signatures (attempts were rejected).
        normal = [l for l in builds if not l.endswith("-retry")]
        sigs = {l: (out / l / "signatures.bin").read_bytes() for l in builds}
        expanded = {l: (out / l / "expanded.bin").read_bytes() for l in normal}
        if len({sigs[l] for l in normal}) != 1 or len(set(expanded.values())) != 1:
            failures.append("the normal builds produced different outputs")
        sizes = [666] * (8 * args.rounds) + [1280] * (8 * args.rounds)
        def split(data):
            at, parts = 0, []
            for s in sizes:
                parts.append(data[at:at + s])
                at += s
            return parts
        changed = {}
        for l in builds:
            if l.endswith("-retry"):
                changed[l] = sum(a != b for a, b in zip(split(sigs[normal[0]]), split(sigs[l])))
                if changed[l] == 0:
                    failures.append(f"{l}: no attempt was rejected")
        check_unchanged(state)
        classes = {kind: {name: reason for name, _, _, reason in OURS[kind]} | {name: reason for name, _, _, reason in VENDOR[kind]}
                   for kind in OURS}
        report = dict(rounds=args.rounds, secret_inputs=dict(
                          sign="expanded key after its header byte; the 40 entropy bytes of each signature",
                          expand="encoded f, g and F of the secret key; the expanded key after its header byte when opened"),
                      allowed_classes=classes, allowed_kinds={c: sorted(KINDS.get(c, {"UninitCondition"})) for k in classes for c in classes[k]},
                      required=REQUIRED, builds=builds,
                      traces={f"{l} {k}": v for (l, k), v in runs.items()},
                      signatures_sha256={l: hashlib.sha256(v).hexdigest() for l, v in sigs.items()},
                      expanded_sha256={l: hashlib.sha256(v).hexdigest() for l, v in expanded.items()},
                      retry_signatures_changed=changed, failures=failures,
                      manifest=manifest(ours, shutil.which("gcc"), state))
        (out / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
        lines = []
        for (l, k), v in runs.items():
            lines.append(f"== {l} {k}: {len(v['sites'])} report sites, {sum(s['reports'] for s in v['sites'])} reports")
            for s in v["sites"]:
                lines.append(f"   {s['cls']:20s} {s['kind']:16s} {s['function']} ({s['file']}:{s['line']}) "
                             f"called from {s['caller']}: {s['reports']}")
        lines.append(f"retry builds, signatures that differ from the normal builds: {changed}")
        lines.append("FAILED: " + "; ".join(failures) if failures else "all report sites classified; required classes reached")
        (out / "report.txt").write_text("\n".join(lines) + "\n")
        print("\n".join(lines))
        if failures:
            raise SystemExit(1)


if __name__ == "__main__":
    main()
