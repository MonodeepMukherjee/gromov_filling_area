#!/usr/bin/env python3
"""Hemispheres bounded by the loop, over left-invariant metrics (1, l2, l3) and page angles phi.

(l2, l3, phi) and (l3, l2, pi/2 - phi) are isometric, so only l3 <= l2 is computed."""
import argparse

import numpy as np

from core import evaluate, hemisphere, load_json, save_json


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--shard", default="0/1")
    ap.add_argument("--merge", type=int, default=0)
    a = ap.parse_args()
    g = np.exp(np.linspace(np.log(.4), np.log(2.5), 13))
    if a.merge:
        rows = [r for i in range(a.merge) for r in load_json(f"phase_shard{i}")]
        rows += [dict(r, l2=r["l3"], l3=r["l2"], phi=np.pi / 2 - r["phi"])
                 for r in rows if r["l2"] != r["l3"]]
        save_json("phase_diagram", dict(grid=g.tolist(), rows=rows))
        print(len(rows), "min rho", min(rows, key=lambda r: r["rho"]))
        return
    i, m = map(int, a.shard.split("/"))
    jobs = [(x, y, p) for x in g for y in g if y <= x for p in (0., np.pi / 4, np.pi / 2)]
    rows = [dict(l2=float(x), l3=float(y), phi=float(p),
                 **evaluate(*hemisphere(16, p), (1, x, y), times=1, k=3, step=24))
            for x, y, p in jobs[i::m]]
    save_json(f"phase_shard{i}", rows)


if __name__ == "__main__":
    main()
