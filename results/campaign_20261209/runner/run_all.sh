#!/bin/bash
# campaign_20261209: setup, step 1 (Table 1, verify, decompose), steps 2-6, SUMMARY.md; one step at a time.
D=<runner>
OUT=results/campaign_20261209
echo "run_all start $(date -Is)"
bash $D/campaign_setup.sh || { echo "SETUP FAILED"; exit 1; }
bash $D/campaign_step1.sh > /dev/null; grep -q 'step 1 done' $OUT/logs/step1.log || { echo "STEP 1 FAILED"; exit 1; }
for s in 2 3 4 5 6; do bash $D/campaign_steps.sh $s > /dev/null; echo "step $s: $(grep -c FAILED $OUT/logs/step$s.log) FAILED lines"; done
python3 -B $D/campaign_summary.py > /dev/null && echo "SUMMARY written" || echo "SUMMARY FAILED"
mkdir -p $OUT/runner; cp $D/*.sh $D/*.py $OUT/runner/
echo "run_all done $(date -Is)"
