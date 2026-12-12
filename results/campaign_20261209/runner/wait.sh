#!/bin/bash
for i in $(seq 1 160); do
  grep -q 'run_all done\|SETUP FAILED\|STEP 1 FAILED' <runner>/run_all.log && break
  sleep 20
done
cat <runner>/run_all.log
