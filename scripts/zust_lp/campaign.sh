#!/bin/bash
# Every mesh used in visualizations/zust_lp.  Two threads per call, under the memory watchdog.
# Finished cases are skipped (delete results/zust_lp/nNN_mMM.* or use --force to recompute).
# usage: campaign.sh small|fine|large      small takes a minute, fine and large about 15 each
cd "$(dirname "$0")/../.." || exit 1
run() { python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/zust_lp/program.py "$@"; }
case "$1" in
small) run 4 1 2 3 4 5 6 7 8 9 10 12 15 16 20
       run 6 1 2 3 4 5 6 7 8; run 8 1 2 3 4 5; run 10 1 2 3; run 12 1 2
       for n in 3 5 7 9; do run $n 1 2 3; done;;
fine)  run 6 9 10 12; run 8 6 7 8 --budget 1500; run 10 4 --budget 1500; run 12 3 --budget 1500;;
large) for n in 14 16 18 20 22 24; do run $n 1 --budget 1500; done
       run 14 2 --budget 1500; run 16 2 --budget 1500;;
*)     echo "usage: $0 small|fine|large"; exit 2;;
esac
