#!/bin/bash
# Queued 15h+ marathon: higher-degree non-constant calibrations (degrees 6/8/10) in L^inf_n,
# then the mixed pair+triple LP, then the geodesic-web part. Resumable (jsonl, fsync).
# Waits until the discrete-FAC campaign (and any other numerics job) has finished, so only
# one numerics job runs at a time. Each stage is memguarded (3 GB cap), 2 workers, nice 10.
cd "$(dirname "$0")/.."
PY=.venv/bin/python3
G="python3 scripts/memguard.py --max-gb 3 --"
LOG=benchmarks/higher_order_queue_15h.log
say() { echo "[$(date '+%F %T')] $*" >> $LOG; }
say "queued; waiting for running numerics jobs to finish"
[ -z "$NOWAIT" ] && while pgrep -f "discrete_fac_(exact|search)|run_15h_campaign|run_discrete_fac_campaign|wallenum|marathon_|hypercompute" >/dev/null; do sleep 120; done
END=$(( $(date +%s) + 16*3600 ))
say "start; deadline $(date -r $END)"
run() { local name=$1; shift
  [ $(date +%s) -ge $END ] && { say "skip $name (deadline)"; return; }
  say "stage $name"; nice -n 10 $G $PY scripts/marathon_12h_higher_order_discovery.py "$@" \
    --workers 2 >> benchmarks/marathon_12h_higher_order.log 2>&1; say "stage $name exit $?"; }
run t3 --part t3 --degrees 6 8 10 --t3-cap 7200
run lp --part lp --degrees 6 8 10 --lp-cap 7200
run web --part web
run summary --part summary
say "queue done"
