"""Compare C and Rust expanded keys and signatures byte for byte.

For each of the 16 test keys, the Rust crate and each C build (portable, and
AVX2 where the CPU supports x86-64-v3) expand the key and sign ROUNDS
distinct inputs (sigdump.rs, sigdump.c): the message starts with the round
number as LE32, the context length is round mod 5, and the entropy starts
with LE32(round), the key index and logn; slot (Falcon-512, key 5, round 26)
holds a fixed input with an eight-byte message and an empty context. The
slots in RETRY_SLOTS have inputs whose first attempt is rejected; the script
asserts this. The C
driver checks every signature with the c-fn-dsa verifier. Every C transcript
(16 expanded keys and all signatures) must equal the Rust transcript.

The attempt that produced each signature is recovered independently: the
script derives hedged = SHAKE256("FNDSAZAC" || S_k || mu || entropy)[0:40]
with S_k = SHAKE256(f || g)[0:40] from the secret key and finds j with salt = SHAKE256(hedged || LEB128(j))[0:40].
The default of 800 rounds gives 12,800 signatures.

--forced-retry N512 N1024 runs the same comparison on test-only copies of the
C and Rust sources in which the squared-norm bounds 34034726 and 70265242 are
replaced by N512 and N1024, so that attempts j >= 1 (and with low enough
bounds j >= 128, two-byte LEB128 labels) are compared as well.
"""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
NORM = {9: 34034726, 10: 70265242}
# (logn, key index, round) of inputs whose first attempt is rejected.
RETRY_SLOTS = [(9, 0, 253), (9, 2, 73), (10, 0, 508), (10, 1, 471)]


def run(argv, cwd=None):
    proc = subprocess.run(list(map(str, argv)), cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        print(proc.stdout, flush=True)
        proc.check_returncode()
    return proc.stdout


def supports_v3(cc, work):
    probe = work / "cpu"
    source = 'int main(void) { __builtin_cpu_init(); return !__builtin_cpu_supports("x86-64-v3"); }'
    subprocess.run([cc, "-x", "c", "-", "-o", str(probe)], input=source, text=True, check=True)
    return subprocess.run([probe]).returncode == 0


def inputs(logn, index, r):
    """(ctx, msg, entropy) of one slot, as in sigdump.c and sigdump.rs."""
    if logn == 9 and index == 5 and r == 26:
        return (b"", bytes((31 * 26 + 7 * 5 + j) % 256 for j in range(8)),
                bytes((67 * 26 + 17 * 5 + 103 * j + 10) % 256 for j in range(40)))
    ctx = bytes((j + 7 * r) % 256 for j in range(r % 5))
    msg = r.to_bytes(4, "little") + bytes((13 * j + index) % 256 for j in range(r % 37))
    entropy = r.to_bytes(4, "little") + bytes([index, logn]) + bytes((103 * j + 67 * r + 17 * index) % 256 for j in range(34))
    return ctx, msg, entropy


def leb128(j):
    out = bytearray()
    while j >= 0x80:
        out.append((j & 0x7f) | 0x80)
        j >>= 7
    out.append(j)
    return bytes(out)


def shake(data, n):
    return hashlib.shake_256(data).digest(n)


def attempts(keys, rounds, transcript, limit):
    """The attempt index of every signature, from the secret keys alone."""
    found, pos = {9: [], 10: []}, 0
    for logn in (9, 10):
        n = 1 << logn
        key_len = 105 + 14 * n + 8 * (n + (logn - 1) * n // 4)
        sig_len = {9: 666, 10: 1280}[logn]
        field = n * {9: 6, 10: 5}[logn] // 8
        for index in range(8):
            sk = (keys / f"case_{n}_{index:02}" / f"key_{n}.bin").read_bytes()
            s_k = shake(sk[1:1 + 2 * field], 40)
            hashed_public = sk[-64:]
            pos += key_len
            for r in range(rounds):
                ctx, msg, entropy = inputs(logn, index, r)
                salt = transcript[pos + 1:pos + 41]
                pos += sig_len
                mu = shake(hashed_public + bytes([0, len(ctx)]) + ctx + msg, 64)
                hedged = shake(b"FNDSAZAC" + s_k + mu + entropy, 40)
                j = next((j for j in range(limit) if shake(hedged + leb128(j), 40) == salt), None)
                if j is None:
                    raise SystemExit(f"no attempt below {limit} gives the salt of n={n} key {index} round {r}")
                found[logn].append(j)
    assert pos == len(transcript)
    return found


def compare(code, args, label):
    keys = code / "keys"
    crate = code / "rust"
    (crate / "examples").mkdir(exist_ok=True)
    shutil.copyfile(HERE / "sigdump.rs", crate / "examples/sigdump.rs")
    run(["cargo", "build", "--release", "--locked", "--offline", "--example", "sigdump"], crate)
    rust = code.parent / f"rust-{label}.bin"
    run([crate / "target/release/examples/sigdump", keys, args.rounds, rust])
    reference = rust.read_bytes()
    count = 16 * args.rounds
    record = dict(mode=label, rounds=args.rounds, signatures=count,
                  rust=dict(transcript_sha256=hashlib.sha256(reference).hexdigest(),
                            rustc=run(["rustc", "--version"]).strip()), builds={})
    print(f"[{label}] Rust: 16 expanded keys and {count} signatures, transcript SHA-256 "
          f"{record['rust']['transcript_sha256']}")
    for cc in args.cc:
        profiles = ["0"]
        if not args.portable_only:
            if not supports_v3(cc, code.parent):
                raise SystemExit("the CPU lacks x86-64-v3; pass --portable-only to compare the portable build alone")
            profiles.append("auto")
        for simd in profiles:
            name = f"{Path(cc).name} {'portable' if simd == '0' else 'AVX2'}"
            build = code.parent / f"{label}-{Path(cc).name}-{simd}"
            c = code / "c"
            run(["make", "-s", "-j4", "-C", c, "CC=" + cc, "SIMD=" + simd, "BUILD=" + str(build), "all"])
            arch = "-march=x86-64" if simd == "0" else "-march=x86-64-v3"
            run([cc, "-O2", arch, "-I", c / "include", "-I", c / "vendor/c-fn-dsa", HERE / "sigdump.c",
                 build / "libfalcon_q64.a", "-lm", "-o", build / "sigdump"])
            out = build / "transcript.bin"
            verified = run([build / "sigdump", keys, args.rounds, out]).strip()
            same = out.read_bytes() == reference
            record["builds"][name] = dict(cc=run([cc, "--version"]).splitlines()[0], verified=verified,
                                          transcript_sha256=hashlib.sha256(out.read_bytes()).hexdigest(), identical=same)
            print(f"[{label}] {name}: {verified}; transcript {'identical to' if same else 'DIFFERENT FROM'} Rust")
            if not same:
                raise SystemExit(1)
            if args.out:
                shutil.copyfile(out, args.out / f"{label}-{Path(cc).name}-{simd}.bin")
    if args.out:
        shutil.copyfile(rust, args.out / f"{label}-rust.bin")
    found = attempts(keys, args.rounds, reference, args.attempt_limit)
    record["attempts"] = {}
    for logn in (9, 10):
        js = found[logn]
        retried, rejections = sum(j > 0 for j in js), sum(js)
        two_byte = sum(j >= 128 for j in js)
        record["attempts"][1 << logn] = dict(calls=len(js), retried_calls=retried, rejected_attempts=rejections,
                                             largest_index=max(js), two_byte_labels=two_byte, indices=js)
        print(f"[{label}] Falcon-{1 << logn}: {len(js)} signatures; {retried} accepted after a retry, "
              f"{rejections} rejected attempts in all (largest attempt index {max(js)}, "
              f"{two_byte} signatures with a two-byte label)")
    return found, record


def main(args):
    distinct = {(logn, index) + inputs(logn, index, r) for logn in (9, 10) for index in range(8) for r in range(args.rounds)}
    assert len(distinct) == 16 * args.rounds, "inputs repeat"
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="falcon-signature-comparison-") as td:
        work = Path(td)
        code = work / "implementation"
        shutil.copytree(HERE.parent / "implementation", code, ignore=shutil.ignore_patterns("build", "target", "__pycache__"))
        if args.forced_retry:
            n512, n1024 = args.forced_retry
            for path, old, new in [
                (code / "c/src/sign_direct.c", ("34034726u", "70265242u"), (f"{n512}u", f"{n1024}u")),
                (code / "rust/src/gates.rs", ("34_034_726u32", "70_265_242u32"), (f"{n512}u32", f"{n1024}u32")),
            ]:
                text = path.read_text()
                for o, n in zip(old, new):
                    assert text.count(o) == 1, (path, o)
                    text = text.replace(o, n)
                path.write_text(text)
            print(f"test-only norm bounds {n512} (Falcon-512) and {n1024} (Falcon-1024)")
        label = "forced" if args.forced_retry else "main"
        found, record = compare(code, args, label)
    if args.forced_retry:
        # Most attempts are rejected: retries and two-byte labels must occur.
        for logn in (9, 10):
            assert sum(j > 0 for j in found[logn]) > 0, f"no retry at n={1 << logn}"
            assert max(found[logn]) >= 128, f"no two-byte attempt label at n={1 << logn}"
    else:
        for logn, index, r in RETRY_SLOTS:
            if r < args.rounds:
                j = found[logn][index * args.rounds + r]
                assert j >= 1, f"slot n={1 << logn} key {index} round {r} was accepted at attempt 0"
                print(f"[{label}] known retry: n={1 << logn} key {index} round {r} accepted at attempt {j}")
    if args.out:
        (args.out / f"{label}.json").write_text(json.dumps(record, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--rounds", type=int, default=800, help="Signatures per key (default 800)")
    parser.add_argument("--cc", nargs="+", default=[os.environ.get("CC", "cc")], help="C compilers to test")
    parser.add_argument("--forced-retry", type=int, nargs=2, metavar=("N512", "N1024"),
                        help="Test-only squared-norm bounds that force retries")
    parser.add_argument("--attempt-limit", type=int, default=4096, help="Largest attempt index searched")
    parser.add_argument("--portable-only", action="store_true", help="Compare only the portable C build")
    parser.add_argument("--out", type=Path, help="Directory for the transcripts and the JSON record")
    main(parser.parse_args())
