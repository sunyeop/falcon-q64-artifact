#!/bin/bash
rm -rf <work>
setsid nohup bash <runner>/run_all.sh > <runner>/run_all.log 2>&1 < /dev/null &
sleep 30
cat <runner>/run_all.log
ls results/campaign_20261209 2>/dev/null
