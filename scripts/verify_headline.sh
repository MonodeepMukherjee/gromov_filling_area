#!/usr/bin/env bash
# Check the headline theorems: builds their modules, elaborates verify/Headline.lean,
# and fails unless every `#print axioms` lists only Lean's three standard axioms.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build GromovFillingArea.DiamondAreaBound GromovFillingArea.NAnchorBound \
  GromovFillingArea.ConformalHemisphereFilling
out=$(lake env lean verify/Headline.lean 2>&1) || { echo "$out"; exit 1; }
echo "$out"
flat=$(tr -s '\n ' '  ' <<<"$out")  # Lean wraps long axiom lists
n=$(grep -o "depends on axioms: \[propext, Classical.choice, Quot.sound\]" <<<"$flat" | wc -l)
if [[ "$n" -eq 3 ]] && ! grep -qiE "sorryAx|error" <<<"$out"; then
  echo "[PASS] 3 headline theorems: statements match, standard axioms only."
else
  echo "[FAIL] unexpected axioms or errors above."; exit 1
fi
