#!/bin/sh
# Sequential saddle-point sweep; one numerics job at a time, 2 GB cap each.
cd "$(dirname "$0")/.." || exit 1
run() {
  echo "=== $*" 
  python3 scripts/memguard.py --max-gb 2 -- .venv/bin/python3 \
    scripts/saddle_point_calibration.py "$@" --iters 60000 --max-rows 300000 | tail -3
}
run 4 --grid explicit4
run 4 --mesh 0.0625
run 4 --mesh 0.05
run 5 --mesh 0.25
run 5 --mesh 0.125
run 6 --mesh 0.5
run 6 --mesh 0.25
