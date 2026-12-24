#!/usr/bin/env python3
"""Direction 3: how small can Santalo's integral be under an optimised scattering map?

Coordinates on the inward unit bundle of the rim: s in R/2pi and u = sin(angle to the normal);
the invariant measure is ds du (total 4 pi).  Santalo: area of non-trapped part
= (1/2pi) int tau ds du,  tau >= d(s, s').
 A. Only measure preservation: F(s,u) = (s,-u) is allowed and gives 0.
 B. Exactness as well (d tau = u' ds' - u ds, the first variation formula).  Rotation-invariant maps
    s' = s + rho(u), u' = u have tau(u) = tau(0) + int_0^u v rho'(v) dv.  With rho(0) = pi
    (the chord through the pole), rho, tau even and tau >= |rho|:
        minimise 2 int_0^1 tau du,   an LP.   Closed form for one jump: 2 pi (4 sqrt 2 - 5).
"""
import json
import math
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

OUT = Path(__file__).resolve().parents[2] / "results" / "directions"


def lp(m, pin=True):
    """rho piecewise linear on m cells; tau_j - tau_{j-1} = v_mid (rho_j - rho_{j-1})."""
    u = np.linspace(0, 1, m + 1)
    mid = (u[1:] + u[:-1]) / 2
    nv = 2 * (m + 1)
    T, R = np.arange(m + 1), np.arange(m + 1) + m + 1
    i = np.arange(m)
    E = coo_matrix((np.concatenate([np.ones(m), -np.ones(m), -mid, mid]),
                    (np.tile(i, 4), np.concatenate([T[1:], T[:-1], R[1:], R[:-1]]))),
                   shape=(m, nv))
    j = np.arange(m + 1)
    one = np.ones(m + 1)
    G = vstack([coo_matrix((np.concatenate([s * one, -one]), (np.tile(j, 2),
                np.concatenate([R, T]))), shape=(m + 1, nv)) for s in (1, -1)])
    w = np.full(m + 1, 1 / m)
    w[[0, -1]] /= 2
    c = np.concatenate([2 * w, 0 * w])
    bd = [(0, None)] * (m + 1) + [(-math.pi, math.pi)] * (m + 1)
    if pin:
        bd[m + 1] = (math.pi, math.pi)
    r = linprog(c, A_eq=E.tocsr(), b_eq=np.zeros(m), A_ub=G.tocsr(), b_ub=np.zeros(2 * m + 2),
                bounds=bd, method="highs")
    return r.fun, u, r.x[:m + 1], r.x[m + 1:]


def main():
    rows = [dict(m=m, value=lp(m)[0]) for m in (50, 100, 200, 400, 800, 1600)]
    f, u, tau, rho = lp(800)
    closed = 2 * math.pi * (4 * math.sqrt(2) - 5)
    free = lp(200, pin=False)[0]
    # one-jump family rho: pi -> -a at u1, a = tau after the jump
    u1 = np.linspace(0.01, 1, 400)
    fam = 2 * math.pi * (u1 + (1 - u1)**2 / (1 + u1))
    out = dict(lp=rows, closed_form=closed, closed_u=math.sqrt(2) - 1, without_pole=free,
               u=u.tolist(), tau=tau.tolist(), rho=rho.tolist(), family_u=u1.tolist(),
               family=fam.tolist(), hemisphere=2 * math.pi)
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "santalo.json").write_text(json.dumps(out))
    print(rows, "closed form", closed, "without pole", free)


if __name__ == "__main__":
    main()
