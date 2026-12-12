#!/bin/bash
# Run the main comparison (key expansion and signing, portable and AVX2 profiles; the scripts
# call them scalar and avx2) and the P/H/O decomposition of the signing time.
#
#   bash benchmarks/table1/run.sh [WORKDIR]
#
# WORKDIR (default: a new temporary directory; it must lie outside this repository)
# receives clones of the two published fixed-point implementations as up-braga and
# up-pornin (cloned on first use; the pinned revisions of inputs.json must be present)
# and one result directory per profile and measurement: scalar-sign, scalar-expand,
# avx2-sign, avx2-expand, plus decompose.json. The scripts refuse uncommitted code.
# Environment: CC (default clang-18), CPU (default 3), SIGN_ARGS and EXPAND_ARGS
# (extra arguments for measure.py and expand.py, e.g. SIGN_ARGS="--passes 2" for a
# quick test; the defaults are those of the recorded protocol).
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
W=${1:-$(mktemp -d)}
CC=${CC:-clang-18}
CPU=${CPU:-3}
mkdir -p "$W"

fetch() {  # fetch NAME: clone if needed and check that the pinned revision is present
    local name=$1 url rev
    url=$(python3 -c "import json,sys; print(json.load(open(sys.argv[1]))['upstream'][sys.argv[2]]['repository'])" "$HERE/inputs.json" "$name")
    rev=$(python3 -c "import json,sys; print(json.load(open(sys.argv[1]))['upstream'][sys.argv[2]]['revision'])" "$HERE/inputs.json" "$name")
    [ -d "$W/up-$name" ] || git clone --quiet "$url" "$W/up-$name"
    git -C "$W/up-$name" cat-file -e "$rev^{commit}" 2>/dev/null || git -C "$W/up-$name" fetch --quiet origin "$rev"
    git -C "$W/up-$name" cat-file -e "$rev^{commit}"
    echo "$name: $url at $rev"
}
fetch braga
fetch pornin

# Signing: P, H, O and CRYPTO in both profiles, plus the decoder control in AVX2
# (the defaults of measure.py). Expansion: P, O and CRYPTO in both profiles.
for profile in scalar avx2; do
    for kind in sign expand; do
        out="$W/$profile-$kind"
        if [ "$kind" = sign ]; then script=measure.py; extra=${SIGN_ARGS:-}; else script=expand.py; extra=${EXPAND_ARGS:-}; fi
        echo "== $profile $kind -> $out"
        python3 -B "$HERE/$script" --braga "$W/up-braga" --pornin "$W/up-pornin" --out "$out" \
            --cc "$CC" --cpu "$CPU" --profile "$profile" $extra | tail -1
    done
done
python3 -B "$HERE/verify.py" "$W" --require-uniform-linking
python3 -B "$HERE/decompose.py" "$W" --json "$W/decompose.json"
