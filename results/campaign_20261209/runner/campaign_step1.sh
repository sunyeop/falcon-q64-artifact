#!/bin/bash
# Campaign step 1: Table 1 (signing and expansion, both profiles), verify.py, decompose.py.
set -uo pipefail
S=<checkout>
OUT=results/campaign_20261209
UP=<upstream>
L=$OUT/logs; mkdir -p $L
cd $S
{
echo "step 1 start $(date -Is) commit $(git rev-parse HEAD)"
for profile in scalar avx2; do
  echo "== $profile sign $(date -Is)"
  python3 -B benchmarks/table1/measure.py --braga $UP/up-braga --pornin $UP/up-pornin --out $OUT/$profile-sign \
      --cc clang-18 --cpu 3 --profile $profile || { echo "FAILED $profile sign"; exit 1; }
  echo "== $profile expand $(date -Is)"
  python3 -B benchmarks/table1/expand.py --braga $UP/up-braga --pornin $UP/up-pornin --out $OUT/$profile-expand \
      --cc clang-18 --cpu 3 --profile $profile || { echo "FAILED $profile expand"; exit 1; }
done
echo "== verify.py $(date -Is)"
python3 -B benchmarks/table1/verify.py $OUT || { echo "FAILED verify"; exit 1; }
echo "== decompose.py $(date -Is)"
python3 -B benchmarks/table1/decompose.py $OUT --json $OUT/decompose.json || { echo "FAILED decompose"; exit 1; }
echo "step 1 done $(date -Is)"
} > $L/step1.log 2>&1
tail -60 $L/step1.log
