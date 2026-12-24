"""Rhombus disks: reversible Finsler disks that beat the hemisphere for Gromov's mass.

Tile a regular 2n-gon by n(n-1)/2 rhombi (always possible, in many ways) and give every rhombus
the l1 metric of a unit square. Then add a collar: a rectangle 1 x 1/2, again with the l1 metric,
on each of the 2n boundary edges. The result is a disk whose boundary is a circle of length 2n.

Claim: it has no shortcuts. The points of the disk are points of the cube [0,1]^n, one coordinate
per direction of the tiling, and the length of a path is the total variation of its coordinates
plus its movement in the collar. Without the collar, two boundary points can be closer than their
arc distance by at most 1 (twice min(1-s, t) for two points on opposite edges, t <= s). Crossing
the collar twice costs exactly that 1.

``check`` tests the claim in integers. It subdivides every cell into k x k squares; distances
between grid points of an l1 square complex are exactly the graph distances.

    .venv/bin/python3 scripts/finsler_areas/rhombus_disk.py
"""

from __future__ import annotations

import json
from fractions import Fraction
from itertools import combinations
from pathlib import Path

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra

ROOT = Path(__file__).resolve().parents[2]
RES = ROOT / "results" / "finsler_areas"

# area of a unit l1 square for each definition, and the hemisphere-normalised limit
CELL = {"gromov_mass": 1.0, "holmes": 4 / np.pi, "busemann": np.pi / 2, "mass_star": 2.0,
        "riemannian": 2.0}


def directions(n):
    t = np.pi * np.arange(n) / n
    return np.column_stack([np.cos(t), np.sin(t)])


def tiling(n, offsets=None):
    """Rhombus tiling of the 2n-gon dual to the lines {x : x.u_k = offset_k}.

    Returns tiles ``(i, j, s)``: the rhombus spanned by directions i < j whose other coordinates
    are the 0/1 vector s. For odd n the default is the rosette (all lines tangent to one circle).
    """
    U = directions(n)
    if offsets is None:
        if n % 2 == 0:
            raise ValueError("the rosette needs odd n; pass offsets")
        offsets = (-1.0) ** np.arange(n)
    offsets = np.asarray(offsets, float)
    tiles = []
    for i, j in combinations(range(n), 2):
        z = np.linalg.solve(U[[i, j]], offsets[[i, j]])
        gap = U @ z - offsets
        gap[[i, j]] = np.inf
        if np.abs(gap).min() < 1e-9:
            raise ValueError("three lines meet; perturb the offsets")
        s = (gap > 0).astype(np.int64)
        s[[i, j]] = 0
        tiles.append((i, j, s))
    return tiles


def boundary(n):
    """The 2n corners as 0/1 vectors, counter-clockwise, and the direction of each edge."""
    corners, dirs = [], []
    th = np.pi * np.arange(n) / n
    # seen from far away in the direction phi, coordinate k is 1 while |phi - th_k| < pi/2
    for m in range(2 * n):
        phi = np.pi * (m + 0.5) / n - np.pi / 2
        corners.append((np.cos(phi - th) > 0).astype(np.int64))
    for m in range(2 * n):
        d = np.flatnonzero(corners[m] != corners[(m + 1) % (2 * n)])
        assert len(d) == 1
        dirs.append(int(d[0]))
    return corners, dirs


def complex_graph(n, tiles, k, collar=True):
    """Unit-weight graph of the k-fold subdivision; returns (csr matrix, boundary node ids)."""
    index, edges = {}, []

    def node(v):
        return index.setdefault(v.tobytes(), len(index))

    for i, j, s in tiles:
        ids = np.empty((k + 1, k + 1), int)
        v = s * k
        for a in range(k + 1):
            for b in range(k + 1):
                v[i], v[j] = a, b
                ids[a, b] = node(v)
        edges += list(zip(ids[:-1].ravel(), ids[1:].ravel()))
        edges += list(zip(ids[:, :-1].ravel(), ids[:, 1:].ravel()))
    corners, dirs = boundary(n)
    rim = []
    for m, (c, d) in enumerate(zip(corners, dirs)):
        v = c * k
        step = 1 if corners[(m + 1) % (2 * n)][d] else -1
        for a in range(k):
            v[d] = c[d] * k + step * a
            key = v.tobytes()
            assert key in index
            rim.append(index[key])
    total = len(index)
    if collar:
        assert k % 2 == 0
        L = len(rim)
        for h in range(1, k // 2 + 1):
            new = [total + q for q in range(L)]
            total += L
            edges += list(zip(rim, new)) + [(new[q], new[(q + 1) % L]) for q in range(L)]
            rim = new
    e = np.unique(np.sort(np.array(edges), axis=1), axis=0)
    g = coo_matrix((np.ones(len(e)), (e[:, 0], e[:, 1])), shape=(total, total)).tocsr()
    return g, np.array(rim)


def check(n, tiles, k=4, collar=True):
    """min and max over rim pairs of (distance in the disk) - (arc distance), in edge lengths."""
    g, rim = complex_graph(n, tiles, k, collar)
    D = dijkstra(g, directed=False, unweighted=True, indices=rim)[:, rim]
    L = len(rim)
    q = np.abs(np.subtract.outer(np.arange(L), np.arange(L)))
    gap = np.rint(D).astype(int) - np.minimum(q, L - q)
    return Fraction(int(gap.min()), k), Fraction(int(gap.max()), k)


def cells(n):
    """Number of unit cells: the tiles plus 2n collar pieces of area 1/2."""
    return Fraction(n * (n - 1), 2) + Fraction(2 * n, 2)


def share(n, kind):
    """Area of the disk as a share of the hemisphere, after scaling the rim to length 2 pi."""
    return CELL[kind] * float(cells(n)) * (np.pi / n) ** 2 / (2 * np.pi)


def main():
    RES.mkdir(parents=True, exist_ok=True)
    rng = np.random.default_rng(7)
    rows = []
    for n in (3, 4, 5, 6, 8, 9, 12, 15, 21, 25):
        kinds = [("rosette", None)] if n % 2 else []
        kinds += [(f"random {r}", rng.normal(size=n)) for r in range(3)]
        for name, off in kinds:
            T = tiling(n, off)
            assert len(T) == n * (n - 1) // 2
            k = 8 if n <= 6 else 4
            bare, glued = check(n, T, k, False), check(n, T, k, True)
            assert glued == (0, 0) and bare == (-1, 0), (n, name, bare, glued)
        rows.append({"n": n, "tilings_checked": len(kinds), "subdivision": k,
                     "rim_points": 2 * n * k, "unit_cells": str(cells(n)),
                     "defect_without_collar": str(bare[0]), "defect_with_collar": str(glued[0]),
                     "share_of_2pi": {q: round(share(n, q), 6) for q in CELL}})
        r = rows[-1]["share_of_2pi"]
        print(f"n={n:3d}: {len(kinds)} tilings, rim distances exact; "
              f"mass {100*r['gromov_mass']:.2f}%"
              f"  HT {100*r['holmes']:.2f}%  BH {100*r['busemann']:.2f}%  Riemannian "
              f">= {100*r['riemannian']:.2f}%", flush=True)
    limit = {q: CELL[q] * np.pi / 4 for q in CELL}
    first = next(n for n in range(2, 99) if share(n, "gromov_mass") < 1)
    print("limits", {q: f"{100*v:.3f}%" for q, v in limit.items()}, "first n below 2 pi:", first)
    (RES / "rhombus_disks.json").write_text(json.dumps(
        {"disks": rows, "limit_share_of_2pi": limit, "first_n_below_2pi": first}, indent=1) + "\n")


if __name__ == "__main__":
    main()
