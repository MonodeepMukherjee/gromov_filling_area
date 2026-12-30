#!/bin/sh
# All bounds, two jobs at a time under the memory watchdog.  Logs go to $1.
cd "$(dirname "$0")" || exit 1
export OMP_NUM_THREADS=1 LOG="${1:-/tmp}"
xargs -P 2 -I{} sh -c 'python3 ../memguard.py --max-gb 5 -- python3 {} --save \
  > "$LOG/$(echo {} | tr " " _).log" 2>&1' <<'J'
flux_lower.py 3 2 4 6 8 12 16 --seconds 500
flux_upper.py 3 2 4 8 16 32
flux_lower.py 4 2 4 6 --seconds 700
flux_upper.py 4 2 4 8 16 32
flux_lower.py 5 2 --seconds 300
flux_upper.py 5 4 8 16
flux_upper.py 6 4 8 16
flux_upper.py 8 4 8 16
J
