#!/bin/bash
# Cutting-plane Zust LP queue; waits for the enumerating sweep to finish (one numerics job at a time).
cd "$(dirname "$0")/.."
while pgrep -f run_zust_sweep.sh >/dev/null; do sleep 20; done
for spec in "6 0.125" "8 0.25" "10 0.25" "8 0.125" "6 0.0625" "12 0.25"; do
  set -- $spec
  echo "=== n=$1 mesh=$2 $(date)"
  python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 \
    scripts/zust_linf_cutting.py $1 --mesh $2 --batch 60 2>&1 | tail -3
done
echo "=== done $(date)"
