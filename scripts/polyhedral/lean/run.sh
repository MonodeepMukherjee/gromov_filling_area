#!/usr/bin/env bash
# Regenerate PetrieTable, PetrieData0..68 and PetrieCover of the bound 6 from
# results/polyhedral/cube_n19_b7.npz, in the empty directory given as argument, and compare them
# with the committed files. Needs numpy; takes a few seconds. Lean checks the certificates
# itself, so these scripts are not trusted by the proof.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); repo=$(cd "$here/../../.." && pwd)
work=$(realpath -m "${1:?usage: run.sh <work directory>}"); mkdir -p "$work"
export PYTHONDONTWRITEBYTECODE=1
python3 "$here/table.py" --out "$work"
python3 "$here/modules.py" --out "$work"
for f in "$work"/Petrie*.lean; do cmp "$f" "$repo/GromovFillingArea/$(basename "$f")"; done
[ "$(ls "$work" | grep -c PetrieData)" -eq "$(ls "$repo"/GromovFillingArea/PetrieData*.lean | wc -l)" ]
echo "[OK] $(ls "$work" | wc -l) modules identical to the committed ones"
