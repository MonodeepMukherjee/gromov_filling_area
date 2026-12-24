"""Collect the two-sided bounds on J_n: certified calibrations below, explicit surfaces above."""
from __future__ import annotations

import json
import math
import re

from minimise import ROOT

RES = ROOT / "results" / "john"


def table():
    H = {r["n"]: r["hemisphere_john_area"]
         for r in json.loads((RES / "hemisphere.json").read_text())}
    lo, by_mesh = {}, {}
    ver = json.loads((ROOT / "results" / "directions" / "verified.json").read_text())
    for r in ver:
        n = int(re.match(r"torus_n(\d+)_", r["file"])[1])
        by_mesh.setdefault(n, {})[r["mesh"]] = r["bound"]
        if r["bound"] > lo.get(n, (0, ""))[0]:
            lo[n] = (r["bound"], r["file"])
    rows = []
    for n in range(2, 13):
        d = json.loads((RES / f"disc_n{n}.json").read_text())
        up, src = min((d["area"], "disc"), (H[n], "hemisphere"))
        rows.append(dict(n=n, lower=lo[n][0], certificate=lo[n][1], upper=up, surface=src,
                         disc=d["area"], hemisphere=H[n], threshold=2 * math.pi * (1 - 1 / n) ** 2,
                         window=(up - lo[n][0]) / lo[n][0]))
    return rows, by_mesh


if __name__ == "__main__":
    rows, _ = table()
    for r in rows:
        print("| {n} | {lower:.4f} | {upper:.4f} | {window:.2%} | {hemisphere:.4f} | {threshold:.4f} |"
              .format(**r), r["surface"], r["certificate"])
    (RES / "bounds.json").write_text(json.dumps(rows, indent=1) + "\n")
