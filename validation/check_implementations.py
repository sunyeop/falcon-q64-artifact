"""Validate C key expansion and signing against the known answers and the Rust transcript."""
import argparse
import ctypes as ct
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
import platform
from public_signature import run as check_public


HERE = Path(__file__).resolve().parent
RUST_DUMPS = {"table_dump::dump_tables_and_conversion",
              "preparation::strict_spectrum::oracle::selfadj_word_oracle"}


def bind(lib, name, result, *args):
    fn = getattr(lib, name)
    fn.restype, fn.argtypes = result, args
    return fn


def c_comparisons(code, library, rust_bytes, sampler):
    lib = ct.CDLL(str(library))
    ptr, size, flag = ct.c_void_p, ct.c_size_t, ct.c_int
    prepare = bind(lib, "falcon_prepare_q64", flag, ptr, size, ptr, size)
    temp_size = bind(lib, "falcon_prepare_q64_tmp_size", size, ct.c_uint)
    prepare_tmp = bind(lib, "falcon_prepare_q64_tmp", flag, ptr, size, ptr, size, ptr, size)
    load_key = bind(lib, "falcon_signing_key_new", ptr, ptr, size)
    free_key = bind(lib, "falcon_signing_key_free", None, ptr)
    sign = bind(lib, "falcon_sign", size, ptr, ptr, size, ptr, size, ptr, ptr, size)
    sign_once = bind(lib, "falcon_sign_prepared", size, ptr, size, ptr, size, ptr, size, ptr, ptr, size)
    verify = bind(lib, "fndsa_verify", flag, ptr, size, ptr, size, ptr, size, ptr, ptr, size)
    fixture = "expected-direct.txt" if sampler == "shared" else "expected-independent80.txt"
    expected = {(kind, int(n)): digest for kind, n, digest in
                (line.split() for line in (code/"c/test"/fixture).read_text().splitlines())}
    records = {}
    offsets = (0, 1, 7, 15, 31)
    with rust_bytes.open("rb") as rust:
        for logn in (9, 10):
            n = 1 << logn
            sig_len = {512:666, 1024:1280}[n]
            key_len = 105 + 14*n + 8*(n+n*(logn-1)//4)
            scratch_len = temp_size(logn)
            key_hash, sig_hash = hashlib.shake_256(), hashlib.shake_256()
            for index in range(8):
                case = code/"keys"/f"case_{n}_{index:02}"
                sk, pk = [(case/f"{kind}_{n}.bin").read_bytes() for kind in ("key","public")]
                out = ct.create_string_buffer(key_len)
                if prepare(sk, len(sk), out, key_len) != 1:
                    raise RuntimeError(f"{library}: expansion failed for {case.name}")
                rust_key = rust.read(key_len)
                assert rust_key == out.raw, (library, n, index, "rust-key")
                key_hash.update(out.raw)
                for off in offsets:
                    scratch = ct.create_string_buffer(scratch_len + off)
                    other = ct.create_string_buffer(key_len)
                    if prepare_tmp(sk, len(sk), other, key_len, ct.byref(scratch, off), scratch_len) != 1:
                        raise RuntimeError(f"{library}: expansion failed for {case.name} at offset {off}")
                    assert other.raw == out.raw, (library,n,index,"caller-workspace",off)
                key = load_key(out, key_len)
                assert key
                for rd in range(4):
                    msg = bytes((31*rd+7*index+j) % 256 for j in range(8))
                    entropy = bytes((67*rd+17*index+103*j+logn+1) % 256 for j in range(40))
                    sig, one = ct.create_string_buffer(sig_len), ct.create_string_buffer(sig_len)
                    if sign(key, None, 0, msg, len(msg), entropy, sig, sig_len) != sig_len:
                        raise RuntimeError(f"{library}: signing failed for {case.name} round {rd}")
                    if sign_once(out, key_len, None, 0, msg, len(msg), entropy, one, sig_len) != sig_len:
                        raise RuntimeError(f"{library}: one-shot signing failed for {case.name} round {rd}")
                    assert sig.raw == one.raw, (library,n,index,rd,"one-shot")
                    rust_signature = rust.read(sig_len)
                    assert sig.raw == rust_signature, (library,n,index,rd,"rust-signature")
                    if verify(sig, sig_len, pk, len(pk), None, 0, b"\0", msg, len(msg)) != 1:
                        raise RuntimeError(f"{library}: verification failed for {case.name} round {rd}")
                    sig_hash.update(sig.raw)
                free_key(key)
            kd, sd = key_hash.hexdigest(32), sig_hash.hexdigest(32)
            assert kd == expected["expanded-keys",n]
            assert sd == expected["signatures",n]
            records[str(n)] = {"expanded":8, "signatures":32, "expanded_keys_shake256":kd,
                               "signatures_shake256":sd, "tmp_size":scratch_len}
        if rust.read(1):
            raise RuntimeError("Unexpected trailing Rust output")
    return {"workspace_offsets":list(offsets), "comparisons":records}


def command(argv, cwd):
    proc = subprocess.run(argv, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        print(proc.stdout, flush=True)
        proc.check_returncode()
    return proc.stdout


def supports_v3(cc, work):
    probe = work / "cpu"
    source = 'int main(void) { __builtin_cpu_init(); return !__builtin_cpu_supports("x86-64-v3"); }'
    subprocess.run([cc, "-x", "c", "-", "-o", str(probe)], input=source, text=True, check=True)
    return subprocess.run([probe]).returncode == 0


def main(args):
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError("The packaged C build supports x86-64 Linux")
    cc = shutil.which(args.cc)
    if not cc:
        raise RuntimeError(f"Compiler not found: {args.cc}")
    features = [] if args.sampler == "shared" else ["--features", args.sampler]
    with TemporaryDirectory(prefix=f"falcon-implementation-{args.sampler}-") as td:
        work = Path(td)
        code = work / "implementation"
        shutil.copytree(HERE.parent / "implementation", code, ignore=shutil.ignore_patterns("build", "target", "__pycache__"))
        crate = code / "rust"
        profiles = ["0"]
        if not args.scalar_only and supports_v3(cc, work):
            profiles.append("auto")
        def cbuild(profile):
            out = work / ("scalar" if profile == "0" else "avx2")
            make = ["make", "-j2", "CC="+cc, "SIMD="+profile, "SCALAR_DECODER=0", "SAMPLER="+args.sampler,
                    "KEYS="+str(code/"keys")]
            command([*make, "BUILD="+str(out), "test", str(out/"libfalcon_q64.so")], code/"c")
            if args.sanitizers:
                flags = "-O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-strict-aliasing -fPIC"
                if profile != "0":
                    flags += " -march=x86-64-v3"
                elif "clang" in subprocess.run([cc, "--version"], capture_output=True, text=True).stdout:
                    flags += " -march=x86-64 -fno-vectorize -fno-slp-vectorize"
                else:
                    flags += " -march=x86-64 -fno-tree-vectorize -fno-tree-slp-vectorize"
                sanitized = work / (out.name + "-sanitized")
                dump = sanitized / "table_dump"
                command([*make, "BUILD="+str(sanitized), "CFLAGS="+flags, "test", str(dump)], code/"c")
                command([dump, sanitized / "tables.txt"], code/"c")
            return out
        with ThreadPoolExecutor(max_workers=len(profiles)+1) as pool:
            builds = {mode:pool.submit(cbuild, mode) for mode in profiles}
            tests = pool.submit(command, ["cargo","test","--locked","--offline","--release",*features], crate)
            dirs = {mode:f.result() for mode, f in builds.items()}
            test_log = tests.result()
        pattern = r"test result: ok\. (\d+) passed; (\d+) failed; (\d+) ignored"
        counts = re.findall(pattern, test_log)
        ignored = set(re.findall(r"^test (\S+) \.\.\. ignored\b", test_log, re.MULTILINE))
        passed = sum(int(n) for n, _, _ in counts)
        if (not passed or any(int(failures) for _, failures, _ in counts)
                or ignored != RUST_DUMPS or sum(int(n) for _, _, n in counts) != len(RUST_DUMPS)):
            raise RuntimeError(f"Missing Rust tests, failures, or unexpected ignored tests:\n{test_log}")
        transcript = work / "rust.raw"
        (crate / "examples").mkdir(exist_ok=True)
        shutil.copyfile(HERE / "kat_dump.rs", crate / "examples/kat_dump.rs")
        command(["cargo","run","--release","--locked","--offline",*features,
                 "--example","kat_dump","--",code/"keys",transcript], crate)
        results = {}
        for mode, directory in dirs.items():
            name = "C portable" if mode == "0" else "C AVX2"
            lib = directory / "libfalcon_q64.so"
            results[name] = c_comparisons(code, lib, transcript, args.sampler)
            print(f"{name}: 16 expanded keys and 64 signatures matched Rust and the C fixtures")
            if mode == "0":
                check_public(ct.CDLL(str(lib)), code/"keys")
        if "auto" not in profiles:
            print("AVX2 comparison omitted (scalar-only selection or host lacks x86-64-v3)")
        report = {"sampler":args.sampler, "profiles":list(results),
                  "native_rust_tests":passed, "rust_dumps_skipped":sorted(ignored),
                  "sanitized_c_known_answers":args.sanitizers,
                  "sanitized_c_table_dump":args.sanitizers,
                  "transcript_sha256":hashlib.sha256(transcript.read_bytes()).hexdigest(),
                  "comparisons":results}
        if args.json:
            args.json.write_text(json.dumps(report, indent=2)+"\n")
        print(f"Rust release tests passed: {passed} ({len(ignored)} dump tests skipped here)")
        print("Rust transcript SHA-256:", report["transcript_sha256"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sampler", choices=["shared", "independent80"], default="shared",
                        help="Select the same sampler in C and Rust (default shared)")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("--scalar-only", action="store_true", help="Omit the x86-64-v3 path")
    parser.add_argument("--sanitizers", action="store_true", help="Run C tests and the table dump with ASan and UBSan")
    parser.add_argument("--json", type=Path, help="Save the full comparison record")
    main(parser.parse_args())


