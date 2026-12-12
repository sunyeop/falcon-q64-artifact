"""Pinned inputs, source pinning and the run manifest shared by the main comparison, the
phase measurements and the full-byte SamplerZ measurement.

inputs.json fixes the fixture keys, the two published fixed-point
implementations at their pinned revisions and the signing driver. The
implementations are exported from local clones with `git archive`, so the
measurements never depend on the clones' working trees.

Our sources are pinned before anything is built: pin_source() records the
commit of this repository and refuses uncommitted changes, export_ours()
extracts that commit with `git archive`, and check_unchanged() aborts if the
commit or the cleanliness changed during the run. Every compiler, linker and
make invocation goes through run_logged(), which records its argv and working
directory; for make, the commands that make executed are recorded
from its output.
"""
import hashlib
import json
import os
import platform
import shutil
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ARTIFACT = HERE.parents[1]
BENCH = ARTIFACT / "benchmarks"
INPUTS = json.loads((HERE / "inputs.json").read_bytes())
KEYS = [tuple(k) for k in INPUTS["keys"]]
PINS = {name: INPUTS["upstream"][name]["revision"] for name in ("braga", "pornin")}

# Translation units linked into the signing drivers.
BRAGA_UNITS = "codec common falcon fft fpr rng shake sign sign_ref vrfy".split()
BRAGA_NTRU = "ng_bat ng_falcon ng_fxp ng_gauss ng_hawk ng_mp31 ng_ntru ng_poly ng_prng ng_zint31 sha3".split()
BRAGA_KEYGEN = "fft fpr keygen rng shake vrfy".split()
PORNIN_UNITS = ("codec codec_mrm mq sha3 sysrng util util_mrm sign sign_core sign_ext "
                "sign_mq2 sign_mrm sign_rx sign_sampler sign_xpoly vrfy vrfy_mrm").split()
# Sources of the expansion libraries (with braga_api.c and pornin_api.c).
BRAGA_FILES = "falcon codec common fft fpr sign vrfy shake rng".split()
# Parts of this repository exported for a run.
EXPORTED = ("implementation/c", "implementation/keys", "benchmarks")

# Every command a harness runs, in order: argv, working directory and, for
# make, the commands make executed.
COMMANDS = []


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def git(*args):
    return subprocess.check_output(["git", "-C", str(ARTIFACT), *args], text=True).strip()


def pin_source(allow_dirty):
    """The commit of this repository, whether the code (implementation/,
    benchmarks/, validation/) is committed, and the tree hashes of the Rust
    crate and the Lean development at that commit. Refuses uncommitted code
    changes unless allow_dirty is set."""
    head = git("rev-parse", "HEAD")
    clean = not git("status", "--porcelain", "--", "implementation", "benchmarks", "validation")
    if not clean and not allow_dirty:
        raise SystemExit("the repository has uncommitted changes; commit first or pass --allow-dirty")
    pins = {}
    for part in ("implementation/rust", "lean", "implementation/c", "benchmarks"):
        try:
            pins[part] = git("rev-parse", f"{head}:{part}")
        except subprocess.CalledProcessError:
            pins[part] = None
    return dict(commit=head, clean=clean, tree=pins)


def check_unchanged(state):
    """Abort if HEAD or the cleanliness of the repository changed during the run."""
    now = pin_source(True)
    if now["commit"] != state["commit"] or now["clean"] != state["clean"]:
        raise SystemExit(f"the repository changed during the run: {state['commit']} -> {now['commit']}, "
                         f"clean {state['clean']} -> {now['clean']}")


def check_outside(out):
    """Results go outside the repository, so a run never dirties its own tree."""
    out = Path(out).resolve()
    if out == ARTIFACT or ARTIFACT in out.parents:
        raise SystemExit(f"write results outside the repository, not to {out}")
    return out


def export_ours(destination, state):
    """Our sources for a run: `git archive` of the pinned commit, or for a
    test run with uncommitted changes, a copy of the working tree."""
    destination = Path(destination)
    destination.mkdir(parents=True)
    if state["clean"]:
        archive = subprocess.check_output(["git", "-C", str(ARTIFACT), "archive", state["commit"], *EXPORTED])
        subprocess.run(["tar", "-x", "-C", str(destination)], input=archive, check=True)
    else:
        ignore = shutil.ignore_patterns("build", "*.o", "*.d", "*.so", "*.a", "__pycache__")
        for part in EXPORTED:
            shutil.copytree(ARTIFACT / part, destination / part, ignore=ignore)
    return destination


def export(repo, revision, destination):
    """Extract `revision` of the git clone `repo` into the new directory `destination`."""
    destination = Path(destination)
    destination.mkdir(parents=True)
    archive = subprocess.check_output(["git", "-C", str(repo), "archive", revision])
    subprocess.run(["tar", "-x", "-C", str(destination)], input=archive, check=True)
    return destination


def run_logged(argv, cwd=None, **kwargs):
    """Run a command and record it. make runs without -s, so its output lists
    the commands it executes; they are recorded under the make entry."""
    argv = [str(a) for a in argv]
    entry = dict(argv=argv, cwd=str(Path(cwd or os.getcwd()).resolve()))
    COMMANDS.append(entry)
    if argv[0] == "make":
        out = subprocess.run(argv, cwd=cwd, check=True, capture_output=True, text=True, **kwargs)
        entry["executed"] = [line for line in out.stdout.splitlines()
                             if line.strip() and not line.startswith(("make[", "make:"))]
        return out.stdout
    return subprocess.run(argv, cwd=cwd, check=True, **kwargs)


def first_line(argv):
    out = subprocess.run(argv, capture_output=True, text=True)
    text = (out.stdout or out.stderr).strip()
    return text.splitlines()[0] if text else ""


def tools(cc):
    ld = subprocess.check_output([cc, "-print-prog-name=ld"], text=True).strip()
    ld = shutil.which(ld) or ld
    found = dict(cc=first_line([cc, "--version"]), cc_path=cc, cc_sha256=sha(cc),
                 ld=first_line([ld, "--version"]), ld_path=ld, ld_sha256=sha(ld) if Path(ld).is_file() else None,
                 libc=first_line(["ldd", "--version"]), make=first_line(["make", "--version"]),
                 ar=first_line(["ar", "--version"]), tar=first_line(["tar", "--version"]),
                 git=first_line(["git", "--version"]), python=platform.python_version())
    if shutil.which("valgrind"):
        found["valgrind"] = first_line(["valgrind", "--version"])
    return found


def host():
    info = Path("/proc/cpuinfo").read_text().splitlines()
    def field(name):
        return next((l.split(":", 1)[1].strip() for l in info if l.startswith(name)), None)
    governors = sorted({p.read_text().strip() for p in Path("/sys/devices/system/cpu").glob("cpu*/cpufreq/scaling_governor")})
    no_turbo = Path("/sys/devices/system/cpu/intel_pstate/no_turbo")
    return dict(kernel=os.uname().release, machine=platform.machine(), processor=field("model name"),
                microcode=field("microcode"), hypervisor="hypervisor" in (field("flags") or "").split(),
                wsl="microsoft" in os.uname().release.lower(), governors=governors,
                no_turbo=no_turbo.read_text().strip() if no_turbo.exists() else None,
                affinity=sorted(os.sched_getaffinity(0)))


def manifest(ours, cc, state, extra=None):
    """Per-file SHA-256 of every exported input (our C sources, keys, harness
    and drivers), the pinned commit and tree hashes, the upstream pins, the
    tools, the host and every command run."""
    files = {}
    for part in EXPORTED:
        root = Path(ours) / part
        for p in sorted(root.rglob("*")):
            if p.is_file() and "build" not in p.relative_to(root).parts and "__pycache__" not in p.parts:
                files[str(p.relative_to(ours))] = sha(p)
    record = dict(source=state, input_sha256=files, upstream=PINS, tools=tools(cc), host=host(), commands=COMMANDS)
    record.update(extra or {})
    return record


def archive_member(archive, member, destination):
    """Extract one object of a static library, to compare it with a linked object."""
    data = subprocess.check_output(["ar", "p", str(archive), member])
    Path(destination).write_bytes(data)
    return destination
