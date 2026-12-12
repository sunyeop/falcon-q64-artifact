#!/usr/bin/env bash
# Check the Rust translation without changing the tracked Lean source.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export CARGO_TARGET_DIR="$work/target"
export RUSTUP_TOOLCHAIN=nightly-2026-09-17
cd "$root/../implementation/rust"
charon cargo --preset aeneas --sysroot default \
    --opaque crate::shake --opaque crate::signing::xof \
    --opaque crate::preparation::strict_spectrum::TWIDDLE126 \
    --dest-file "$work/falcon.llbc"
aeneas -backend lean -namespace falcon_scalar -max-recdepth 30000 -split-files \
    -subdir FalconQ64/Generated -dest "$work/out" "$work/falcon.llbc" 2>&1 | tee "$work/aeneas.log"
if tr '\r' '\n' < "$work/aeneas.log" | grep -a 'Error\]' > /dev/null; then
    echo 'Aeneas reported an error' >&2
    exit 1
fi
new="$work/out/FalconQ64/Generated"
old="$root/FalconQ64/Generated"
for file in Types.lean TypesExternal_Template.lean FunsExternal_Template.lean; do
    cmp "$old/$file" "$new/$file"
done
cmp "$old/Funs.aeneas" "$new/Funs.lean"
python3 "$root/scripts/split_funs.py" --check
python3 "$root/scripts/twiddle126.py" --check
echo 'Rust extraction and rotation table match the Lean artifact.'
