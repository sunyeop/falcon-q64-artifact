#!/bin/bash
# Campaign steps 2-6 (run one at a time): campaign_steps.sh STEP
set -uo pipefail
S=<checkout>
OUT=results/campaign_20261209
UP=<upstream>
L=$OUT/logs; mkdir -p $L
export PATH=/tmp/falcon-rust-formal/cargo/bin:$PATH CARGO_HOME=/tmp/falcon-rust-formal/cargo RUSTUP_HOME=/tmp/falcon-rust-formal/rustup
cd $S
step=$1
{
echo "step $step start $(date -Is) commit $(git rev-parse HEAD) clean=$(test -z "$(git status --porcelain)" && echo yes || echo no)"
case $step in
2) python3 -B <runner>/campaign_hdiag.py 100 || echo "FAILED step 2" ;;
3) for p in scalar avx2; do
     echo "== phases $p $(date -Is)"
     python3 -B benchmarks/phases/phases.py --pornin $UP/up-pornin --out $OUT/phases-$p --cc clang-18 --cpu 3 --profile $p \
       || { echo "FAILED phases $p"; break; }
   done ;;
4) clang-18 -O2 -o <work>/cmp_test benchmarks/samplerz_fullbyte/cmp_test.c
   <work>/cmp_test | tee $OUT/fullbyte-cmp_test.txt
   for p in scalar avx2; do
     echo "== fullbyte $p $(date -Is)"
     python3 -B benchmarks/samplerz_fullbyte/run.py --braga $UP/up-braga --pornin $UP/up-pornin --out $OUT/fullbyte-$p \
       --cc clang-18 --cpu 3 --profile $p --passes 40 --families pornin braga || { echo "FAILED fullbyte $p"; break; }
   done ;;
5) python3 -B benchmarks/ct/ct.py --out $OUT/ct --rounds 8 || echo "FAILED ct" ;;
6) echo "== compare_signatures main $(date -Is)"
   (cd validation && python3 -B compare_signatures.py --cc gcc clang-18 --out $OUT/c-vs-rust/main) || echo "FAILED compare main"
   echo "== compare_signatures forced $(date -Is)"
   (cd validation && python3 -B compare_signatures.py --cc gcc clang-18 --rounds 8 --forced-retry 25000000 53500000 --out $OUT/c-vs-rust/forced) || echo "FAILED compare forced"
   for cc in gcc clang-18; do
     echo "== compare_tables $cc $(date -Is)"
     python3 -B validation/compare_tables.py --cc $cc --out $OUT/c-vs-rust/tables-$cc || echo "FAILED tables $cc"
   done
   echo "== pornin_hash $(date -Is)"
   python3 -B validation/pornin_hash.py --pornin $UP/up-pornin --cc gcc | tee $OUT/c-vs-rust/pornin_hash.txt || echo "FAILED pornin_hash"
   echo "== check_implementations $(date -Is)"
   python3 -B validation/check_implementations.py --cc gcc --sanitizers --json $OUT/c-vs-rust/check_gcc.json || echo "FAILED check gcc"
   python3 -B validation/check_implementations.py --cc clang-18 --json $OUT/c-vs-rust/check_clang.json || echo "FAILED check clang" ;;
esac
echo "step $step done $(date -Is) clean=$(test -z "$(git status --porcelain)" && echo yes || echo no)"
} > $L/step$step.log 2>&1
grep -v '^ *|' $L/step$step.log | tail -60
