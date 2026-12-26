#!/usr/bin/env python3
"""Best weights W for the cube certificate: a linear program with semidefinite cuts.

The program maximises the objective of cube_core over W subject to one semidefinite inequality
per admissible word.  Cuts come from block coordinate ascent.  The linear program is kept in a
box around the best point found so far (box step method), which avoids wild early iterates.

    python3 scripts/memguard.py --max-gb 3 -- python3 scripts/polyhedral/cube_certificate.py \
        16 --blocks 1 1 1 1 1
"""
from __future__ import annotations

import argparse
import json
import math
import time
from pathlib import Path

import highspy
import numpy as np

from cube_core import ascend, full_grid, merged_grid, round_start, variables, words

OUT = Path(__file__).resolve().parents[2] / "results" / "polyhedral"


def cut_rows(lev, sel, Y, var, nv):
    """Rows sum_{i<j} W_ij Im<y_i, y_j> <= 1 as a dense (len(sel), nv) array."""
    n = lev.shape[1]
    iu, ju = np.triu_indices(n, 1)
    R, I = Y[..., 0], Y[..., 1]  # shape (words, n, r)
    s = (R[:, iu] * I[:, ju] - I[:, iu] * R[:, ju]).sum(2)
    cols = var[ju - iu, lev[sel][:, iu], lev[sel][:, ju]]
    flat = (np.arange(len(sel))[:, None] * nv + cols).ravel()
    return np.bincount(flat, s.ravel(), minlength=len(sel) * nv).reshape(len(sel), nv)


class Master:
    """max obj.x over the cuts and a box, by the warm-started dual simplex method."""

    def __init__(self, obj, box):
        self.h = highspy.Highs()
        self.h.setOptionValue("output_flag", False)
        self.h.setOptionValue("threads", 1)
        self.nv = len(obj)
        self.cols = np.arange(self.nv, dtype=np.int32)
        self.h.addVars(self.nv, np.full(self.nv, -box), np.full(self.nv, box))
        self.h.changeColsCost(self.nv, self.cols, -obj)
        self.rows, self.age, self.big = 0, np.zeros(0, int), box

    def box(self, center, delta):
        lo = np.maximum(center - delta, -self.big)
        hi = np.minimum(center + delta, self.big)
        self.h.changeColsBounds(self.nv, self.cols, lo, hi)

    def add(self, A):
        A = np.where(np.abs(A) < 1e-13, 0, A)
        m, nz = len(A), np.nonzero(A)
        start = np.concatenate([[0], np.cumsum(np.bincount(nz[0], minlength=m))[:-1]])
        self.h.addRows(m, np.full(m, -highspy.kHighsInf), np.ones(m), len(nz[0]),
                       start.astype(np.int32), nz[1].astype(np.int32), A[nz])
        self.rows += m
        self.age = np.concatenate([self.age, np.zeros(m, int)])

    def solve(self):
        self.h.run()
        sol = self.h.getSolution()
        x = np.array(sol.col_value)
        slack = 1 - np.array(sol.row_value)
        self.age = np.where(slack > 1e-7, self.age + 1, 0)
        drop = np.flatnonzero((self.age > 12) | ((self.age > 3) & (slack > 0.05)))
        if self.rows > 3 * self.nv and len(drop) > self.rows // 6:
            self.h.deleteRows(len(drop), drop.astype(np.int32))
            self.age = np.delete(self.age, drop)
            self.rows -= len(drop)
        return x


def solve(n, grid, tol=2e-5, budget=1e9, rank=2, seed=0, verbose=True, start=None, big=6.0,
          per_round=800, delta=None):
    t0 = time.time()
    lev, size = words(n, grid)
    var, obj16 = variables(n, grid)
    obj = obj16 / 16
    nv, m = len(obj), len(lev)
    unit = (math.pi / n) ** 2
    if verbose:
        print(f"n={n} walls/2={grid.tolist()}\n  {size.sum()} words, {m} classes, {nv} weights",
              flush=True)
    lp = Master(obj, big)
    rng = np.random.default_rng(seed)
    everything = np.arange(m)
    Y = round_start(m, n, rank, 0.3, seed)

    def look(x, sweeps):
        nonlocal Y
        # a little noise frees coordinates that vanished at a critical point
        Y += 0.02 * rng.normal(size=Y.shape)
        v = ascend(lev, everything, var, x, Y, sweeps, 1e-8)
        hot = np.flatnonzero(v > 1 + 1e-7)
        if len(hot) > per_round:
            hot = hot[np.argpartition(-v[hot], per_round)[:per_round]]
        return v.max(), (cut_rows(lev, hot, Y[hot], var, nv) if len(hot) else None)

    s0 = everything if m <= 2000 else np.sort(rng.choice(m, 2000, replace=False))
    lp.add(cut_rows(lev, s0, round_start(len(s0), n, rank, 0.0, 0), var, nv))
    # feasible start: a constant weight on right angles seen from the pole, or a given point
    center = np.full(nv, 1.0 / n ** 2) if start is None else start.copy()
    c, A = look(center, 100)
    if A is not None:
        lp.add(A)
    center /= c
    best = float(obj @ center)
    delta = delta or 0.5 * np.abs(center).max()
    hist, r = [], 0
    while True:
        lp.box(center, delta)
        x = lp.solve()
        up = float(obj @ x)
        inside = np.abs(x - center).max() < delta * (1 - 1e-9)
        gap = (up - best) / best
        moved = False
        for step in (0.5, 1.0):
            y = center + step * (x - center)
            c, A = look(y, 80 if gap > 1e-3 else 200)
            if A is not None:
                lp.add(A)
            val = float(obj @ y) / max(c, 1e-9)
            if val > best:
                moved = val > best + 0.1 * (up - best) or moved
                best, center = val, y / c
            if c > 1 + 4 * gap + 1e-3:
                break
        if moved and not inside:
            delta *= 1.6
        elif not moved and r % 3 == 2 and delta > 1e-3:
            delta *= 0.8
        hist.append((round(up * unit, 6), round(best * unit, 6)))
        if verbose and r % 20 == 0:
            print(f"  r{r:4d} rows {lp.rows:5d} model {up * unit:.5f}{'' if inside else '*'} "
                  f"found {best * unit:.5f} box {delta:.4f} {time.time() - t0:.0f}s", flush=True)
        r += 1
        if gap < tol and inside or time.time() - t0 > budget:
            break
        if gap < tol:
            delta *= 4  # optimal within the box only
    return dict(n=n, walls2=grid.tolist(), words=int(size.sum()), classes=m, weights=nv,
                rounds=r, seconds=round(time.time() - t0, 1), upper=up * unit if inside else None,
                lower=best * unit, history=hist), center, var


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int)
    ap.add_argument("--blocks", type=int, nargs="*", help="block sizes from the rim inwards")
    ap.add_argument("--tol", type=float, default=2e-5)
    ap.add_argument("--budget", type=float, default=1e9, help="seconds")
    ap.add_argument("--rank", type=int, default=2)
    ap.add_argument("--quiet", action="store_true")
    ap.add_argument("--resume", type=Path, help="start from the weights of this result file")
    ap.add_argument("--delta", type=float, help="first half width of the box")
    ap.add_argument("--out", type=Path, default=OUT)
    a = ap.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    grid = full_grid(a.n) if a.blocks is None else merged_grid(a.n, a.blocks)
    start = None
    if a.resume:
        var, obj = variables(a.n, grid)
        start = np.zeros(len(obj))
        for k, i, j, w in json.loads(a.resume.read_text())["table"]:
            start[var[k, i, j]] = w
    info, x, var = solve(a.n, grid, a.tol, a.budget, a.rank, verbose=not a.quiet, start=start,
                         delta=a.delta)
    tag = "full" if a.blocks is None else "b" + "-".join(map(str, a.blocks))
    table = [[int(k), int(i), int(j), float(x[var[k, i, j]])]
             for k, i, j in np.argwhere(var >= 0)]
    (a.out / f"cube_n{a.n}_{tag}.json").write_text(json.dumps({**info, "table": table}))
    print(f"n={a.n} blocks={a.blocks}: {info['lower']:.5f} = {info['lower'] / 2 / math.pi:.3%}"
          f" of 2 pi, model {info['history'][-1][0]:.5f}, {info['classes']} classes, "
          f"{info['weights']} weights, {info['rounds']} rounds, {info['seconds']} s", flush=True)


if __name__ == "__main__":
    main()
