#!/bin/bash
# Sequential Züst l_inf^n LP mesh sweep under memguard (one job at a time).
cd "$(dirname "$0")/.."
for spec in "6 0.5" "6 0.25" "8 0.5" "6 0.125" "8 0.25" "10 0.5" "8 0.125"; do
  set -- $spec
  echo "=== n=$1 mesh=$2 $(date)"
  python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 \
    scripts/zust_linf_lp.py $1 --mesh $2 --max-rows 400000 2>&1 | tail -4
done
echo "=== done $(date)"
