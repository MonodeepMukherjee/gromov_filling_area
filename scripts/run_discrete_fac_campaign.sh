#!/bin/bash
# Discrete FAC campaign: exact enumeration (n=4 C=8, n=5 C=7..9), then annealing n=4..12.
# Resumable: finished stages (output JSON present) are skipped, and the exact driver
# checkpoints every finished job to <out>.partial.jsonl.  WORKERS (default 2) bounds load.
cd "$(dirname "$0")/.."
PY=.venv/bin/python3
# Every stage runs under scripts/memguard.py (kills it above 3 GB or at low system RAM).
G="python3 scripts/memguard.py --max-gb 3 --"
W=${WORKERS:-2}
exact() { # n c loops
  local out=benchmarks/discrete_fac_exact_n$1_c$2.json
  [ "$1" = 4 ] && out=benchmarks/discrete_fac_exact_n4_c8.json
  [ -f "$out" ] && return
  nice -n 10 $G $PY scripts/discrete_fac_exact.py --n $1 --min-c $2 --max-c $2 --loops $3 \
      --workers "$W" --out "$out" >> benchmarks/discrete_fac_exact.log 2>&1
}
exact 4 8 8
for c in 7 8 9; do exact 5 $c $((2*c-10)); done
[ -f benchmarks/discrete_fac_search.json ] ||
  nice -n 10 $G $PY scripts/discrete_fac_search.py --n 4 5 6 7 8 9 10 11 12 --minutes 15 \
      --chains 8 --workers "$W" --out benchmarks/discrete_fac_search.json \
      >> benchmarks/discrete_fac_search.log 2>&1
echo "campaign done $(date)" >> benchmarks/discrete_fac_exact.log
