#!/usr/bin/env python3
"""Second, independent solver: SLSQP on a low-dimensional family of discs and metrics.

Unknowns: log l2, log l3, page angle phi0, and 8 coefficients of a bump phi(r, s) vanishing on
the rim.  Hard inequality constraints d_M(p, q) >= d_circle(p, q); no penalty, no mesh motion.
Genus 0 is a theorem (area >= 2 pi), so this run calibrates the constrained search."""
import argparse

import numpy as np
from scipy.optimize import minimize

from core import Steiner, TWO_PI, arc, areas, disc_mesh, evaluate, page, save_json

r, s, F, rim = disc_mesh(12)
S = Steiner(page(r * np.pi / 2, s, 0.), F, 2)
SRC = np.arange(0, 72, 6)
TGT = arc(72)[np.ix_(SRC, SRC)] * (72 / np.pi * np.sin(np.pi / 72))
IU = np.triu_indices(12, 2)
# The coarse mesh loses about 5e-4 of some rim distances even on the round hemisphere.  Without
# this tolerance the exact optimum is infeasible and SLSQP inflates l2, l3 to 1.021 instead.
TOL = 2e-3
BASIS = [(1 - r ** 2)] + [(1 - r ** 2) * r ** m * f(m * s) for m in (1, 2, 3)
                          for f in (np.cos, np.sin)] + [(1 - r ** 2) * (1 - 3 * r ** 2)]


def build(x):
    phi = x[2] + sum(c * b for c, b in zip(x[3:], BASIS))
    return page(r * np.pi / 2, s, phi), np.array([1, np.exp(x[0]), np.exp(x[1])])


def area(x):
    V, lam = build(x)
    return areas(V, F, lam).sum() / TWO_PI


def slack(x):
    V, lam = build(x)
    return (S.distances(V, lam, rim[SRC])[:, rim[SRC]] - (1 - TOL) * TGT)[IU]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()
    rng = np.random.default_rng(a.seed)
    out = []
    for t in range(3):
        x0 = np.r_[rng.uniform(-.5, .5, 2), rng.uniform(0, np.pi), .25 * rng.normal(size=8)]
        path = [x0.tolist()]
        res = minimize(area, x0, method="SLSQP", constraints=dict(type="ineq", fun=slack),
                       bounds=[(-1, 1)] * 2 + [(-9, 9)] + [(-1.2, 1.2)] * 8,
                       callback=lambda x: path.append(x.tolist()),
                       options=dict(maxiter=40, ftol=1e-6, eps=1e-5))
        V, lam = build(res.x)
        out.append(dict(seed=a.seed, trial=t, x0=x0.tolist(), x=res.x.tolist(), lam=lam.tolist(),
                        start=float(area(x0)), area_over_2pi=float(res.fun),
                        min_slack=float(slack(res.x).min()), status=res.message,
                        history=[float(area(np.array(p))) for p in path],
                        fine=evaluate(V, F, rim, lam, times=2, k=3)))
        o = out[-1]
        print(a.seed, t, "lam", np.round(lam, 3), "A/2pi", round(o["start"], 4), "->",
              round(res.fun, 5), "slack", round(o["min_slack"], 5), "rho",
              round(o["fine"]["rho"], 5), res.message, flush=True)
    save_json(f"slsqp_{a.seed}", out)


if __name__ == "__main__":
    main()
