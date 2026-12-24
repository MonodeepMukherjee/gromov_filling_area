#!/usr/bin/env bash
# Regenerate the certificate modules TorusData0..15 and TorusCover of the 5.917 bound from
# results/directions/torus_n12_m1.json, in the empty directory given as argument, and compare them
# with the committed files. Needs numpy; takes under a minute. Lean checks the certificates
# itself, so these scripts are not trusted by the proof.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); repo=$(cd "$here/../../.." && pwd)
work=$(realpath -m "${1:?usage: run.sh <work directory>}"); mkdir -p "$work/lean"; cd "$work"
export OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
sed -n '1,/^module$/p' "$repo/GromovFillingArea/TorusWalk.lean" > hdr.txt; echo >> hdr.txt
for s in "01_weights" "02_boxes" "03_diagonals" "04_round" "tree 3" "06_modules" "07_cover"; do
  set -- $s; echo "== $1"; python3 "$here/$1.py" "${@:2}" > "$1.log" || { tail "$1.log"; exit 1; }
done
for f in lean/*.lean; do cmp "$f" "$repo/GromovFillingArea/$(basename "$f")"; done
echo "[OK] $(ls lean | wc -l) modules identical to the committed ones"
