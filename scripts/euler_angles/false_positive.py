#!/usr/bin/env python3
"""A false counterexample, kept on purpose: slivers plus a coarse shortest-path graph.

The first solver (no sliver penalty, one Steiner point per edge, weak mesh control) reports a
genus-1 filling with rho far below 1, which would contradict the theorem of Bangert-Croke-Ivanov-Katz.  Refining the PATH graph shows why."""
import numpy as np

from core import evaluate, save_json, surface
from optimize import METRICS, solve


def main():
    V, F, rim = surface("handle1", 12)
    rng = np.random.default_rng(1)
    inner = np.setdiff1d(np.arange(len(V)), rim)
    a, b = rng.normal(size=(2, 4))
    V[inner] += .12 * np.sin(2 * V[inner] @ a)[:, None] * b
    out = {}
    for name, kw in (("first solver", dict(k=1, sliver=0., weak=True)), ("final solver", {})):
        W, lam, _ = solve(V, F, rim, METRICS["free-a"][0], True, **kw)
        out[name] = dict(lam=lam.tolist(), rows=[
            dict(k=k, **evaluate(W, F, rim, lam, times=1, k=k, step=6)) for k in (1, 2, 4, 8, 16)])
        print(name, np.round(lam, 3), [round(r["rho"], 4) for r in out[name]["rows"]], flush=True)
    save_json("false_positive", out)


if __name__ == "__main__":
    main()
