#!/usr/bin/env python3
"""Approach 9: one polygon, every constant curvature -- from hyperbolic to the hemisphere.

For each pairing of the regular 2k-gon (chi(N) odd) sweep the circumradius R and the sign of
the curvature.  At K = 1, R = pi/2 the polygon IS the round hemisphere of area 2 pi and the
pairing re-glues the equator: the antipodal pairing gives RP^2 with rho = 1, every other
pairing keeps the area and changes the topology.  Is the hemisphere still the best polygon?
"""
import math

import numpy as np

from common import (AQUA, BLUE, INK2, ORANGE, PI, bound_line, plt_setup, rho, save_fig,
                    save_json)
from polygons import boundary, chi, pairings, rev_systole


def main():
    # signed curvature coordinate kappa = K R^2 for a polygon of circumradius 1
    kap = np.r_[-np.array([4., 3.5, 3., 2.5, 2., 1.2, .6]) ** 2, 0, np.linspace(.3, PI / 2, 7) ** 2]
    out, equator = {}, []
    for k, m in ((3, 13), (4, 9), (5, 7)):
        ps = [p for p in pairings(k) if any(r for *_, r in p) and chi(k, p) % 2]
        if k == 5:                                 # genus-2 fillings need chi = -3
            ps = [p for p in ps if chi(k, p) == -3]
            ps = [ps[i] for i in np.random.default_rng(0).permutation(len(ps))[:150]]
        for x in kap:
            K, R = (0, 1.) if x == 0 else (int(np.sign(x)), math.sqrt(abs(x)))
            D, A, _ = boundary(k, R, K, m)
            for i, p in enumerate(ps):
                s, _ = rev_systole(k, p, D, m)
                out.setdefault((k, i), dict(k=k, chi=chi(k, p), pairing=p, rho=[]))[
                    "rho"].append(rho(A, s))
        print(k, len(ps), flush=True)
    rows = list(out.values())
    env = {}
    for c in (1, -1, -3):
        R = np.array([r["rho"] for r in rows if r["chi"] == c])
        env[c] = R.min(0)
        print("filling genus", (1 - c) // 2, "argmin K R^2", round(float(kap[env[c].argmin()]), 2), "n", len(R), "lower envelope",
              np.round(env[c], 3).tolist(), flush=True)
        equator += [(c, v) for v in R[:, -1]]
    save_json("a09_curvature_sweep", dict(kappa=kap.tolist(), rows=rows,
                                          envelope={str(c): v.tolist() for c, v in env.items()}))
    plt = plt_setup()
    fig, ax = plt.subplots(1, 2, figsize=(11, 4.2))
    for c, col, mk in ((1, BLUE, "o"), (-1, ORANGE, "s"), (-3, AQUA, "^")):
        ax[0].plot(kap, env[c], color=col, marker=mk, ms=7,
                   label=f"filling genus {(1 - c) // 2}")
    ax[0].set_yscale("log"); ax[0].set_ylim(.85, 60)
    ax[0].set_yticks([1, 2, 5, 10, 25], ["1", "2", "5", "10", "25"]); ax[0].minorticks_off()
    bound_line(ax[0], x=.01, ha="left")
    ax[0].axvline(PI ** 2 / 4, color=INK2, lw=1, ls=":")
    ax[0].text(PI ** 2 / 4, ax[0].get_ylim()[1], "hemisphere ", ha="right", va="top", color=INK2)
    ax[0].set_xlabel("K·R²  (negative: hyperbolic, 0: flat, π²/4: hemisphere)")
    ax[0].set_ylabel("smallest ρ over pairings (log scale)"); ax[0].legend(loc="upper center")
    ax[0].set_title("Best gluing at each curvature")
    rng = np.random.default_rng(0)
    for c, col in ((1, BLUE), (-1, ORANGE), (-3, AQUA)):
        q = np.array([v for d, v in equator if d == c])
        ax[1].scatter((1 - c) // 2 + rng.uniform(-.2, .2, len(q)), q, s=18, color=col, lw=0,
                      alpha=.6)
    ax[1].set_yscale("log"); bound_line(ax[1]); ax[1].set_xticks([0, 1, 2])
    ax[1].set_xlabel("genus of filling"); ax[1].set_ylabel("ρ (log scale)")
    ax[1].set_title("Hemisphere with its equator re-glued: area stays 2π")
    fig.tight_layout(); save_fig(fig, "a09_curvature_sweep")


if __name__ == "__main__":
    main()
