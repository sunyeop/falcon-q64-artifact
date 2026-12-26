#!/usr/bin/env bash
# Extract one current sampler without modifying the archived Lean project.
# Use the toolchain in lean/README.md. Pass --compile inside its Lake environment.
set -euo pipefail

usage() {
    echo "Usage: bash validation/extract_current.sh {shared|independent80} NEW_DIR [--compile]" >&2
    exit 2
}

[[ $# == 2 || ( $# == 3 && $3 == --compile ) ]] || usage
case "$1" in
    shared) args=() ;;
    independent80) args=(-- --features independent80) ;;
    *) usage ;;
esac
if [[ $# == 3 ]]; then
    : "${LEAN_PATH:?Run inside the Aeneas Lean backend with lake env}"
fi

root=$(cd "$(dirname "$0")/.." && pwd)
mkdir -- "$2"
out=$(cd -- "$2" && pwd)
export CARGO_TARGET_DIR="$out/target"
export RUSTUP_TOOLCHAIN=nightly-2026-09-17
export LD_LIBRARY_PATH="$(rustc --print sysroot)/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
cd "$root/implementation/rust"
charon cargo --preset aeneas --sysroot default \
    --opaque crate::shake --opaque crate::signing::xof \
    --opaque crate::preparation::strict_spectrum::TWIDDLE126 \
    --dest-file "$out/falcon.llbc" "${args[@]}"
aeneas -backend lean -namespace falcon_scalar -max-recdepth 30000 -split-files \
    -subdir FalconQ64/Generated -dest "$out/raw" "$out/falcon.llbc" \
    > "$out/aeneas.log" 2>&1 || { tail -c 2000 "$out/aeneas.log" >&2; exit 1; }
if grep -aq 'Error\]' "$out/aeneas.log"; then
    echo "Aeneas reported errors in $out/aeneas.log" >&2
    exit 1
fi

cd "$out"
gen=FalconQ64/Generated
mkdir -p "$gen" scripts
cp "$root"/lean/scripts/{split_funs,build}.py scripts/
cp "$root/lean/$gen"/{TypesExternal,FunsExternal}.lean "$gen/"
cp "raw/$gen/Types.lean" "$gen/"
cp "raw/$gen/Funs.lean" "$gen/Funs.aeneas"
python3 -E scripts/split_funs.py
python3 -E scripts/split_funs.py --check
if [[ $# == 3 ]]; then
    export FALCON_LEAN_BUILD="$out/build"
    export FALCON_LEAN_MEM_GB="${FALCON_LEAN_MEM_GB:-80}"
    python3 -Eu scripts/build.py FalconQ64.Generated.Funs
    test -s "build/$gen/Funs.olean"
    cat > Recursion.lean <<'LEAN'
import FalconQ64.Generated.Funs
open falcon_scalar
#print axioms preparation.strict_tree.descend
#print axioms preparation.strict_spectrum.fft_to
#print axioms signing.SigningKey.walk
LEAN
    LEAN_PATH="$FALCON_LEAN_BUILD:$LEAN_PATH" lean Recursion.lean | tee recursion.log
    if grep -q 'sorryAx' recursion.log; then
        echo "A recursive definition depends on sorryAx" >&2
        exit 1
    fi
fi
