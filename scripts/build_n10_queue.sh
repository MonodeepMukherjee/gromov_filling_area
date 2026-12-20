#!/bin/sh
# Build the remaining n=10 Zust chain one module at a time (8 GB RAM host).
cd "$(dirname "$0")/.."
S=CertifiedZustSplitN10M05S
mods=""
for t in 9_8 9_9 9_10 9_11 8_6 8_7 8_8 8_9 8_10; do
  mods="$mods ${S}${t}P0 ${S}${t}P1 ${S}${t}P2 ${S}${t}P3 ${S}${t}"
done
mods="$mods ${S}8 ${S}9 CertifiedZustSplitN10M05"
mods="$mods CertifiedZustN8Grid18 CertifiedZustBoxesN8M05 CertifiedZustBoxesN6M025"
for M in $mods; do
  if [ -f ".lake/build/lib/lean/GromovFillingArea/$M.olean" ] && [ "$1" != "--force" ]; then
    echo "skip $M (built)"; continue; fi
  echo "=== $M $(date)"
  python3 scripts/verify_and_log.py "GromovFillingArea.$M" "GromovFillingArea/$M.lean" \
    claude-app 2>&1 | grep -E "PASS|FAIL|error" | head -5
done
echo "QUEUE DONE $(date)"
