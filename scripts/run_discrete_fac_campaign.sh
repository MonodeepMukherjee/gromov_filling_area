#!/bin/bash
# Discrete FAC campaign: exact enumeration (n=4 C=8, n=5 C=7..9), then annealing n=4..12.
cd "$(dirname "$0")/.."
PY=.venv/bin/python3
{
  $PY scripts/discrete_fac_exact.py --n 4 --min-c 8 --max-c 8 --loops 8 \
      --out benchmarks/discrete_fac_exact_n4_c8.json
  for c in 7 8 9; do
    $PY scripts/discrete_fac_exact.py --n 5 --min-c $c --max-c $c --loops $((2*c-10)) \
        --out benchmarks/discrete_fac_exact_n5_c$c.json
  done
} >> benchmarks/discrete_fac_exact.log 2>&1
$PY scripts/discrete_fac_search.py --n 4 5 6 7 8 9 10 11 12 --minutes 15 --chains 8 \
    --out benchmarks/discrete_fac_search.json >> benchmarks/discrete_fac_search.log 2>&1
echo "campaign done $(date)" >> benchmarks/discrete_fac_exact.log
