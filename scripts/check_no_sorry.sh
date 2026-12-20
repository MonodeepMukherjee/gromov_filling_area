#!/usr/bin/env bash
# Hygiene gate: the library may not contain `sorry`, `admit` or a custom `axiom`.
set -euo pipefail
cd "$(dirname "$0")/.."
hits=$(grep -rnE '^\s*(axiom|admit)\b|(:=|by|^)\s*sorry\s*$|\bsorry\b\s*$' \
  --include='*.lean' GromovFillingArea GromovFillingArea.lean || true)
if [[ -n "$hits" ]]; then echo "$hits"; echo "[FAIL] sorry/admit/axiom found"; exit 1; fi
echo "[PASS] no sorry, admit or custom axiom in $(find GromovFillingArea -name '*.lean' | wc -l | tr -d ' ') files"
