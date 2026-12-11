#!/usr/bin/env python3
"""Greedy non-uniform grid refinement for the Zust l_inf^n LP (float search only).

Start from a symmetric grid and repeatedly add the symmetric breakpoint pair (from a candidate
lattice of step `--step`) that raises the LP value most.  Results go to a JSONL file; the best
grid can then be certified with `scripts/certify_exact_grid.py`.

    python3 scripts/memguard.py --max-gb 2 -- .venv/bin/python3 scripts/zust_grid_greedy.py \
        --n 6 --start 1/2 --step 1/4 --steps 6 --out benchmarks/zust_grid_greedy_n6.jsonl
"""
from __future__ import annotations

import argparse
import json
import math
import os
import sys
import time
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from certify_exact_grid import build_lp_grid, solve  # noqa: E402


def value(n, grid, max_rows):
    try:
        lp = build_lp_grid(n, grid, strict=True, max_rows=max_rows)
    except MemoryError:
        return None, 0
    return -solve(lp).fun, len(lp["rows"])


def sym(grid):
    return sorted(set(grid) | {-v for v in grid})


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--start", type=Fr, default=Fr(1, 2))
    ap.add_argument("--step", type=Fr, default=Fr(1, 4))
    ap.add_argument("--steps", type=int, default=4)
    ap.add_argument("--max-rows", type=int, default=60000)
    ap.add_argument("--out", required=True)
    ap.add_argument("--grid", default=None, help="comma-separated start grid (overrides start)")
    a = ap.parse_args()
    n = a.n
    half = Fr(n, 2)
    grid = sym([-half + a.start * m for m in range(int(n / a.start) + 1)])
    if a.grid:
        grid = sym([Fr(v) for v in a.grid.split(",")])
    best, nr = value(n, grid, a.max_rows)
    log = open(a.out, "a")

    def rec(kind, g, v, nrows):
        d = {"n": n, "kind": kind, "grid": [str(x) for x in g], "cells": len(g) - 1,
             "rows": nrows, "A": v, "bound": None if v is None else (math.pi / n) ** 2 * v}
        log.write(json.dumps(d) + "\n")
        log.flush()
        print(json.dumps(d), flush=True)

    rec("start", grid, best, nr)
    cand = [a.step * m for m in range(1, int(half / a.step))]
    for it in range(a.steps):
        t0 = time.time()
        top = None
        for c in cand:
            if c in grid:
                continue
            g = sym(grid + [c])
            v, nrows = value(n, g, a.max_rows)
            print(f"  cand {c}: A={v} rows={nrows}", flush=True)
            if v is not None and (top is None or v > top[0] + 1e-12):
                top = (v, g, nrows)
        if top is None or top[0] <= best + 1e-9:
            print(f"step {it}: no improvement ({time.time()-t0:.0f}s)", flush=True)
            break
        best, grid, nr = top
        rec(f"step{it}", grid, best, nr)


if __name__ == "__main__":
    sys.exit(main())
