#!/bin/bash
# Usage: run.sh WORKDIR   (WORKDIR lies outside this repository and contains the clones
# up-braga and up-pornin, as for the main benchmark). Writes WORKDIR/cmp_test.txt and
# WORKDIR/fullbyte-{scalar,avx2}.
set -euo pipefail
W=$(cd "$1" && pwd)
A=$(cd "$(dirname "$0")" && pwd)
CC=${CC:-clang-18}
"$CC" -O2 -o "$W/cmp_test" "$A/cmp_test.c"
"$W/cmp_test" | tee "$W/cmp_test.txt"
for profile in scalar avx2; do
    python3 -B "$A/run.py" --braga "$W/up-braga" --pornin "$W/up-pornin" --out "$W/fullbyte-$profile" \
        --cc "$CC" --profile "$profile" --passes 40 --families pornin braga ${FULLBYTE_ARGS:-}
done
