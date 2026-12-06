#!/bin/bash
# 15-hour discrete-FAC campaign (resumable; one memguarded job at a time).
# Exact enumeration uses W=6 workers (each wallenum process is ~1 MB; user-approved
# 2026-12-05 over the default 2-worker cap); Python annealing uses 4.
# 1) n=5,C=9 exact enumeration, resumed from its .partial.jsonl checkpoint (<=5h)
# 2) n=5,C=10 exact enumeration, checkpointed to .partial.jsonl (<=5h, resumable later)
# 3) long annealing for n=4..9 (remaining time, split evenly)
# Set END=<epoch seconds> to keep an earlier deadline across a restart.
cd "$(dirname "$0")/.."
PY=.venv/bin/python3
G="python3 scripts/memguard.py --max-gb 3 --"
W=${WORKERS:-6}
LOG=benchmarks/campaign_15h.log
END=${END:-$(( $(date +%s) + 15*3600 ))}
left() { echo $(( END - $(date +%s) )); }
cap() { local l=$(left); [ "$1" -lt "$l" ] && echo "$1" || echo "$l"; }
say() { echo "[$(date '+%F %T')] $*" >> $LOG; }
# timeout(1) is absent on stock macOS.  memguard runs its child in a new session, so on the
# deadline signal that child's process group (driver + wallenum workers); memguard then exits.
timeout() {
  local t=$1; shift
  "$@" & local p=$!
  ( sleep "$t"; for c in $(pgrep -P $p); do kill -TERM -- -"$c" 2>/dev/null; done ) &
  local w=$!
  wait $p; local rc=$?
  pkill -P $w 2>/dev/null; kill $w 2>/dev/null
  return $rc
}
say "start (workers $W); deadline $(date -r $END)"
# 1) C=9
c9=benchmarks/discrete_fac_exact_n5_c9.json
t=$(cap 18000)
[ -f $c9 ] || {
  say "stage1 n=5 C=9 (cap ${t}s)"
  timeout "$t" nice -n 10 $G $PY scripts/discrete_fac_exact.py --n 5 --min-c 9 --max-c 9 \
    --loops 8 --workers "$W" --out $c9 >> benchmarks/discrete_fac_exact.log 2>&1
  say "stage1 exit $? (c9 json exists: $([ -f $c9 ] && echo yes || echo no))"; }
# 2) C=10
t=$(cap 18000); [ "$t" -gt 600 ] && {
  say "stage2 n=5 C=10 (cap ${t}s)"
  timeout "$t" nice -n 10 $G $PY scripts/discrete_fac_exact.py --n 5 --min-c 10 --max-c 10 \
    --loops 10 --workers "$W" --out benchmarks/discrete_fac_exact_n5_c10.json \
    >> benchmarks/discrete_fac_exact.log 2>&1
  say "stage2 exit $?"; }
# 3) long annealing, one n at a time
for n in 5 4 6 7 8 9; do
  l=$(left); [ "$l" -lt 1200 ] && break
  per=$(( l / 3 )); [ "$per" -gt 7200 ] && per=7200; [ "$per" -lt 1200 ] && per=$l
  mins=$(( per / 60 - 2 ))
  say "stage3 anneal n=$n for ${mins} min"
  timeout "$per" nice -n 10 $G $PY scripts/discrete_fac_search.py --n $n --minutes $mins \
    --chains 8 --workers 4 --out benchmarks/discrete_fac_search_15h_n$n.json \
    >> benchmarks/discrete_fac_search.log 2>&1
  say "anneal n=$n exit $?"
done
say "campaign done"
