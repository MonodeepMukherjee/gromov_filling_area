#!/usr/bin/env python3
"""Approach 4: flat cone metrics -- every side pairing of the regular 2k-gon, k <= 5.

Exhaustive up to dihedral symmetry.  All curvature sits at the glued corners.
Pairings with chi(N) even (Klein bottle, N_4, ...) are not fillings; they are plotted for
comparison only.  (*) is false for them in general -- a thin flat Klein bottle has rho -> 0 --
although regular polygons with k <= 5 do not produce such an example.
A pairing with a single vertex class has rho >= Area / ((2/pi) side^2) as soon as one side is
glued reversingly, because that side is then a reversing loop: this is why chi = -3 is so bad.

Usage: a04_flat_gluings.py [--plot-only]
"""
import json
import os
import sys

import numpy as np

from common import BLUE, ORANGE, RES, bound_line, plt_setup, rho, save_fig, save_json
from polygons import boundary, chi, pairings, rev_systole


def draw(ax, plt, k, p, title):
    n = 2 * k
    a = 2 * np.pi * np.arange(n + 1) / n
    C = np.stack([np.cos(a), np.sin(a)], 1)
    ax.plot(*C.T, color="#c2c2c2", lw=2)
    M = (C[1:] + C[:-1]) / 2
    for i, j, rev in p:
        t = np.linspace(0, 1, 30)[:, None]
        z = (1 - t) ** 2 * M[i] + t ** 2 * M[j]
        ax.plot(*z.T, color=ORANGE if rev else BLUE, lw=2)
    ax.set_aspect("equal"); ax.set_axis_off(); ax.set_title(title)


def compute():
    rows = []
    for k, m in ((2, 25), (3, 15), (4, 9), (5, 7)):
        D, A, _ = boundary(k, 1., 0, m)
        ps = [p for p in pairings(k) if any(r for *_, r in p)]
        for p in ps:
            c = chi(k, p)
            s, _ = rev_systole(k, p, D, m)
            rows.append(dict(k=k, chi=c, sys_rev=s, area=A, rho=rho(A, s), pairing=p))
        print(k, len(ps), flush=True)
    # refine the best odd ones with a finer boundary
    best = {}
    for c in (1, -1, -3):
        q = sorted((r for r in rows if r["chi"] == c), key=lambda r: r["rho"])[:12]
        for r in q:
            m = 150 // r["k"]
            D, A, _ = boundary(r["k"], 1., 0, m)
            r["sys_fine"], _ = rev_systole(r["k"], r["pairing"], D, m)
            r["rho_fine"] = rho(A, r["sys_fine"])
        best[c] = min(q, key=lambda r: r["rho_fine"])
        print("chi", c, "filling genus", (1 - c) // 2, "best", best[c], flush=True)
    save_json("a04_flat_gluings", dict(rows=rows, best={str(c): b for c, b in best.items()}))


def main():
    if "--plot-only" not in sys.argv:
        compute()
    with open(os.path.join(RES, "a04_flat_gluings.json")) as h:
        d = json.load(h)
    rows, best = d["rows"], {int(c): b for c, b in d["best"].items()}
    plt = plt_setup()
    fig, ax = plt.subplots(1, 3, figsize=(12.5, 4))
    for i, c in enumerate((-1, -3)):
        b = best[c]
        draw(ax[i], plt, b["k"], b["pairing"],
             f"Best flat gluing, filling genus {(1 - c) // 2}: ρ = {b['rho_fine']:.3f}")
    ax[0].plot([], [], color=ORANGE, label="reversing"); ax[0].plot([], [], color=BLUE,
                                                                   label="preserving")
    ax[0].legend(loc="upper center", bbox_to_anchor=(.5, 0), ncol=2)
    rng = np.random.default_rng(0)
    for c in sorted({r["chi"] for r in rows}):
        q = np.array([r["rho"] for r in rows if r["chi"] == c])
        ax[2].scatter(c + rng.uniform(-.25, .25, len(q)), q, s=12, lw=0, alpha=.5,
                      color=BLUE if c % 2 else ORANGE)
    ax[2].scatter([], [], color=BLUE, label="χ odd (fillings)")
    ax[2].scatter([], [], color=ORANGE, label="χ even (not fillings)")
    ax[2].set_yscale("log"); bound_line(ax[2], "ρ = 1"); ax[2].legend(loc="upper center", bbox_to_anchor=(.5, -.14), ncol=2)
    ax[2].set_xlabel("χ(N)"); ax[2].set_ylabel("ρ (log scale)")
    ax[2].set_title(f"All {len(rows)} non-orientable pairings, k ≤ 5")
    fig.tight_layout(); save_fig(fig, "a04_flat_gluings")


if __name__ == "__main__":
    main()
