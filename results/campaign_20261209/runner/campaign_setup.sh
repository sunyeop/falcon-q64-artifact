#!/bin/bash
# Campaign setup: a clean clone of the measurement commit, outside any other working tree.
set -euo pipefail
C=8a187794b2ece344ea66fd5917bc7af5cf5ec9ff
A=<repository>
S=<checkout>
OUT=results/campaign_20261209
rm -rf <work>; mkdir -p <work>
git clone -q --no-local --no-checkout $A $S
git -C $S -c advice.detachedHead=false checkout -q $C
git -C $S rev-parse HEAD
git -C $S status --porcelain | wc -l
git -C $S rev-parse HEAD:implementation HEAD:implementation/rust
test ! -e $OUT && mkdir -p $OUT && echo "created $OUT"
for r in braga pornin; do
  echo "$r: $(git -C <upstream>/up-$r rev-parse HEAD) has pin: $(git -C <upstream>/up-$r cat-file -t $(python3 -c "import json;print(json.load(open('$S/benchmarks/table1/inputs.json'))['upstream']['$r']['revision'])"))"
done
uptime; nproc
ps -eo pcpu,comm --sort=-pcpu | head -5
