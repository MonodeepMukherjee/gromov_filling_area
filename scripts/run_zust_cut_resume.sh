#!/bin/bash
# Resume the cutting-plane Zust LP queue after the discrete FAC campaign (one numerics job at a time).
cd "$(dirname "$0")/.."
while pgrep -f run_discrete_fac_campaign.sh >/dev/null; do sleep 30; done
for spec in "8 0.25" "10 0.25" "8 0.125" "6 0.0625" "12 0.25"; do
  set -- $spec
  echo "=== n=$1 mesh=$2 $(date)"
  python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 \
    scripts/zust_linf_cutting.py $1 --mesh $2 --batch 60 2>&1 | tail -3
done
echo "=== done $(date)"
