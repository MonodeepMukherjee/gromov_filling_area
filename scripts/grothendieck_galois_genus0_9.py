"""Dessins d'enfants of genus 0..9: enumeration, monodromy groups and figures.

Companion to GromovFillingArea/GrothendieckGaloisFilling.lean.

A degree-d dessin is a transitive triple (s0, s1, sinf) in S_d with s0*s1*sinf = 1;
Riemann-Hurwitz gives 2 - 2g = c(s0) + c(s1) + c(sinf) - d, hence d >= 2g + 1 (proved in Lean
as `IsDessin.degree_ge`, sharp via the cyclic dessin of degree 2g + 1).

Exhaustive enumeration of S_d x S_d is only feasible for tiny d, so for d <= 24 we use
(1) explicit families (cyclic, dihedral, star/tree, extremal unicellular) and
(2) seeded random sampling, computing each sample's genus, monodromy group order (sympy
Schreier-Sims) and group class (cyclic / dihedral / alternating / symmetric / other).

Column `pullback_ratio` = 2d / e_max, with e_max the largest ramification index. It is the
ratio d*A/(2*pi*c) of `BelyiPullbackModel.two_pi_le_area` for the round form (A = 4*pi) under
the HEURISTIC comass proxy c = e_max; it is not a proved area bound for any filling.

Run: python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 \
       scripts/grothendieck_galois_genus0_9.py
"""
from __future__ import annotations

import argparse
import json
import math
import os
import random

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from sympy.combinatorics import Permutation, PermutationGroup  # noqa: E402

FIG_DIR = os.path.join("docs", "figures")
LOG = os.path.join("logs", "grothendieck_galois_genus0_9.json")


def cycles(p):
    seen, out = set(), []
    for i in range(len(p)):
        if i not in seen:
            c, j = [], i
            while j not in seen:
                seen.add(j)
                c.append(j)
                j = p[j]
            out.append(c)
    return out


def compose(p, q):  # (p*q)(i) = p(q(i))
    return [p[q[i]] for i in range(len(p))]


def inverse(p):
    r = [0] * len(p)
    for i, v in enumerate(p):
        r[v] = i
    return r


def transitive(s0, s1):
    d, seen, stack = len(s0), {0}, [0]
    while stack:
        i = stack.pop()
        for j in (s0[i], s1[i]):
            if j not in seen:
                seen.add(j)
                stack.append(j)
    return len(seen) == d


def genus(s0, s1, sinf):
    d = len(s0)
    chi = len(cycles(s0)) + len(cycles(s1)) + len(cycles(sinf)) - d
    return (2 - chi) // 2


def group_class(s0, s1):
    d = len(s0)
    if d == 1:
        return "cyclic", 1
    G = PermutationGroup([Permutation(s0), Permutation(s1)])
    n = int(G.order())
    if G.is_cyclic:
        return "cyclic", n
    if n == math.factorial(d):
        return "symmetric", n
    if n == math.factorial(d) // 2:
        return "alternating", n
    if n == 2 * d and G.is_solvable:
        return "dihedral", n
    return "other (PSL/affine/...)", n


def record(s0, s1, family):
    sinf = inverse(compose(s0, s1))  # s0*s1*sinf = 1
    d = len(s0)
    cls, order = group_class(s0, s1)
    emax = max(len(c) for p in (s0, s1, sinf) for c in cycles(p))
    return dict(d=d, g=genus(s0, s1, sinf), family=family, group=cls, order=order,
                passport=[sorted((len(c) for c in cycles(p)), reverse=True)
                          for p in (s0, s1, sinf)],
                emax=emax, pullback_ratio=2 * d / emax, s0=s0, s1=s1, sinf=sinf)


def cyclic_dessin(d):
    sh = [(i + 1) % d for i in range(d)]
    return sh, sh[:]


def dihedral_dessin(n):
    """Two reflections of the n-gon acting on 2n flags-free labels: d = n, s0, s1 involutions."""
    s0 = [(-i) % n for i in range(n)]
    s1 = [(1 - i) % n for i in range(n)]
    return s0, s1


def star_dessin(d):  # planar tree: one black vertex of degree d
    return [(i + 1) % d for i in range(d)], list(range(d))


def random_dessin(d, rng):
    while True:
        s0 = list(range(d))
        s1 = list(range(d))
        rng.shuffle(s0)
        rng.shuffle(s1)
        if transitive(s0, s1):
            return s0, s1


def enumerate_all(max_d, samples, seed):
    rng = random.Random(seed)
    recs = []
    for g in range(10):
        recs.append(record(*cyclic_dessin(2 * g + 1), "cyclic extremal d=2g+1"))
    for d in range(2, max_d + 1):
        recs.append(record(*star_dessin(d), "star tree"))
        recs.append(record(*dihedral_dessin(d), "dihedral"))
        recs.append(record(*cyclic_dessin(d), "cyclic"))
        for _ in range(samples):
            recs.append(record(*random_dessin(d, rng), "random"))
    return [r for r in recs if r["g"] <= 9]


def draw_dessin(ax, r):
    """Embed edges on a circle: black vertex per s0-cycle, white per s1-cycle."""
    d, c0, c1 = r["d"], cycles(r["s0"]), cycles(r["s1"])
    nb, nw = len(c0), len(c1)
    bpos = {k: (math.cos(2 * math.pi * k / nb), math.sin(2 * math.pi * k / nb)) for k in
            range(nb)}
    wpos = {k: (0.55 * math.cos(2 * math.pi * (k + .5) / nw),
                0.55 * math.sin(2 * math.pi * (k + .5) / nw)) for k in range(nw)}
    b_of = {e: k for k, c in enumerate(c0) for e in c}
    w_of = {e: k for k, c in enumerate(c1) for e in c}
    for e in range(d):
        (x0, y0), (x1, y1) = bpos[b_of[e]], wpos[w_of[e]]
        bend = 1.2 * (e / max(d - 1, 1) - 0.5)
        mx, my = (x0 + x1) / 2 - bend * (y1 - y0), (y0 + y1) / 2 + bend * (x1 - x0)
        ts = [t / 20 for t in range(21)]
        ax.plot([(1 - t) ** 2 * x0 + 2 * t * (1 - t) * mx + t * t * x1 for t in ts],
                [(1 - t) ** 2 * y0 + 2 * t * (1 - t) * my + t * t * y1 for t in ts],
                color="#4a6fa5", lw=1)
    ax.scatter(*zip(*bpos.values()), s=40, c="black", zorder=3)
    ax.scatter(*zip(*wpos.values()), s=40, c="white", edgecolors="black", zorder=3)
    faces = sorted(r["passport"][2], reverse=True)
    ax.set_title(f"g={r['g']}, d={d}\nfaces {faces[:4]}{'…' if len(faces) > 4 else ''}",
                 fontsize=8)
    ax.set_aspect("equal")
    ax.axis("off")


def figures(recs):
    os.makedirs(FIG_DIR, exist_ok=True)
    # (a) representative extremal dessins
    fig, axes = plt.subplots(2, 5, figsize=(14, 6.4))
    for g, ax in zip(range(10), axes.flat):
        r = next(x for x in recs if x["family"].startswith("cyclic extremal") and x["g"] == g)
        draw_dessin(ax, r)
    fig.suptitle("Extremal dessins d'enfants of genus 0–9 (cyclic monodromy, d = 2g+1)")
    fig.savefig(os.path.join(FIG_DIR, "grothendieck_dessins_genus0_9.png"), dpi=300,
                bbox_inches="tight")
    plt.close(fig)

    # (b) degree / genus phase diagram with 2π threshold of the round pullback model
    fig, (a1, a2) = plt.subplots(1, 2, figsize=(12, 4.6))
    gs = list(range(10))
    pts = {(r["g"], r["d"]) for r in recs}
    a1.scatter([p[1] for p in pts], [p[0] for p in pts], s=10, c="#999", label="observed")
    a1.plot([2 * g + 1 for g in gs], gs, "o-", c="#c0392b",
            label="d = 2g+1 (Lean: degree_ge, sharp)")
    a1.set_xlabel("degree d")
    a1.set_ylabel("genus g")
    a1.set_title("Riemann–Hurwitz: realized (d, g)")
    a1.legend(fontsize=8)
    a2.plot(gs, [2 * (2 * g + 1) for g in gs], "s-", c="#27ae60",
            label="max comass c = 2d with Area ≥ 2π (two_pi_le_area_round)")
    a2.plot(gs, [4 * math.pi * (2 * g + 1) / (2 * (2 * g + 1)) / (2 * math.pi)] * 10, "--",
            c="#c0392b", label="d·4π/(c·2π) at the admissible edge = 1")
    a2.set_xlabel("genus g (minimal degree d = 2g+1)")
    a2.set_title("Belyi pullback model: comass budget for Area ≥ 2π")
    a2.legend(fontsize=8)
    fig.savefig(os.path.join(FIG_DIR, "galois_belyi_area_bounds_g0_9.png"), dpi=300,
                bbox_inches="tight")
    plt.close(fig)

    # (c) pullback ratio spectrum by monodromy class
    classes = ["cyclic", "dihedral", "other (PSL/affine/...)", "alternating", "symmetric"]
    fig, ax = plt.subplots(figsize=(10, 4.8))
    rng = random.Random(1)
    for k, cl in enumerate(classes):
        rs = [r for r in recs if r["group"] == cl]
        ax.scatter([r["g"] + 0.15 * (k - 2) + 0.03 * rng.random() for r in rs],
                   [r["pullback_ratio"] for r in rs], s=8, label=f"{cl} ({len(rs)})")
    ax.axhline(1, color="k", ls="--", lw=1, label="2π threshold (ratio 1)")
    ax.set_yscale("log")
    ax.set_xlabel("genus g")
    ax.set_ylabel("2d / e_max  (heuristic comass proxy)")
    ax.set_title("Belyi pullback ratio spectrum by monodromy class (heuristic, not a bound)")
    ax.legend(fontsize=7, ncol=2)
    fig.savefig(os.path.join(FIG_DIR, "monodromy_orbit_pullback_spectrum.png"), dpi=300,
                bbox_inches="tight")
    plt.close(fig)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-d", type=int, default=24)
    ap.add_argument("--samples", type=int, default=40)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()
    recs = enumerate_all(a.max_d, a.samples, a.seed)
    for g in range(10):
        ds = [r["d"] for r in recs if r["g"] == g]
        assert min(ds) == 2 * g + 1, (g, min(ds))
    figures(recs)
    os.makedirs("logs", exist_ok=True)
    summary = {g: dict(min_degree=min(r["d"] for r in recs if r["g"] == g),
                       count=sum(r["g"] == g for r in recs),
                       classes=sorted({r["group"] for r in recs if r["g"] == g}))
               for g in range(10)}
    with open(LOG, "w") as f:
        json.dump(dict(args=vars(a), summary=summary,
                       records=[{k: v for k, v in r.items() if k not in ("s0", "s1", "sinf")}
                                for r in recs]), f)
    for g, s in summary.items():
        print(g, s)


if __name__ == "__main__":
    main()
