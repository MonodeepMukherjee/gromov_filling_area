#!/usr/bin/env bash
# Regenerate the certificates of the bound 6.0289 (Petrie21Table, Petrie21Data/P000..P370 and
# Petrie21Cover) from the weights in results/polyhedral/cube_n21_b8_lean.json, in the directory
# given as argument, and compare them with the committed files. Takes about a minute and 7 GB.
# The diagonals come from floating-point numerics, so another machine can find other ones that
# are just as good. Lean checks the certificates itself; these scripts are not trusted.
#
# The weights continue the optimisation of cube_n21_b8.json:
#   cube_certificate.py 21 --blocks 1 1 1 1 1 1 1 1 --resume results/polyhedral/cube_n21_b8.json \
#       --delta 0.01 --tol 1.2e-5
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); repo=$(cd "$here/../../.." && pwd)
work=$(realpath -m "${1:?usage: run21.sh <work directory>}"); mkdir -p "$work/lean"
export PYTHONDONTWRITEBYTECODE=1
r="$repo/results/polyhedral/cube_n21_b8_lean"
python3 "$repo/scripts/memguard.py" --max-gb 7 -- python3 "$repo/scripts/polyhedral/certify.py" \
    "$r.json" --out "$work/certificate.npz"
python3 "$here/formats.py" "$work/certificate.npz" "$r.npz"
python3 "$here/table.py" --n 21 --out "$work/lean"
python3 "$here/modules.py" --n 21 --out "$work/lean"
if diff -rq "$work/lean/Petrie21Data" "$repo/GromovFillingArea/Petrie21Data" &&
    cmp "$work/lean/Petrie21Table.lean" "$repo/GromovFillingArea/Petrie21Table.lean" &&
    cmp "$work/lean/Petrie21Cover.lean" "$repo/GromovFillingArea/Petrie21Cover.lean"; then
  echo "[OK] identical to the committed modules"
else
  echo "[DIFFERENT] certificates differ from the committed ones; Lean decides whether they are valid"
fi
