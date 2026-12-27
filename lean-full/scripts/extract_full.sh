#!/usr/bin/env bash
# Use the artifact's extraction pipeline on a clean, pinned archive. All writes
# (including cargo's target, lockfile and Aeneas outputs) stay under this repo.
set -euo pipefail
cd "$(dirname "$0")/.."
artifact=${ARTIFACT:-../falcon-q64-artifact}
rev=359357a69fad44a0a7e29051f36094d3050b4636
case "${1:---check}" in --check|--install) ;; *) echo "expected --check or --install" >&2; exit 2;; esac
mkdir -p .build
run=$(mktemp -d "$PWD/.build/extract.XXXXXXXX")
echo "Extraction directory $run"
mkdir "$run/source"
git --no-replace-objects -C "$artifact" archive "$rev" implementation/rust validation/extract_current.sh \
    lean/scripts/{build,split_funs}.py lean/FalconQ64/Generated/{Types,Funs}External.lean |
    tar xf - -C "$run/source"
cmp scripts/split_funs.py "$run/source/lean/scripts/split_funs.py"
for mode in shared independent80; do
    bash "$run/source/validation/extract_current.sh" "$mode" "$run/$mode"
    gen=FalconQ64/Generated
    src="$run/$mode/$gen"
    cp "$run/$mode/raw/$gen/"*_Template.lean "$src/"
    dst=$gen
    if [[ $mode == independent80 ]]; then dst=profiles/independent80/$gen; fi
    for kind in Types Funs; do
        cmp "$src/${kind}External.lean" "$gen/${kind}External.lean"
    done
    python3 -E scripts/twiddle126.py --check \
        --rust-file "$run/source/implementation/rust/src/preparation/twiddle126.rs" \
        --target "$src/FunsExternal.lean"
    if [[ ${1:---check} == --install ]]; then
        mkdir -p "$dst/Funs"
        for f in "$dst"/Funs/P[0-9][0-9][0-9].lean; do
            if [[ -f $f && ! -e "$src/Funs/${f##*/}" ]]; then rm -- "$f"; fi
        done
        cp -R "$src/." "$dst/"
    fi
    diff -rq "$src" "$dst"
    echo "$mode verified against $rev"
done
