#!/usr/bin/env python3
"""Urysohn-width numerics for the round hemisphere (the conjectured optimal filling).

Run under the RAM watchdog (CLAUDE.md):

    python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/urysohn_width_numerics.py

What is computed (all distances are intrinsic great-circle distances on the unit sphere, which
on the closed upper hemisphere equal its intrinsic metric, since the hemisphere is convex):

1. Interval maps f : H -> R.  fibreWidth of the height / polar angle (fibres = latitude circles,
   widest = the boundary, diameter pi) and of the distance to a boundary point.  The Lean
   theorem `UrysohnFilling.ofReal_pi_le_widthInto_real` says every such map has width >= pi,
   so the polar angle is optimal and widthInto(H, R) = pi.
2. N-pod (star tree) maps H -> Star_N.  Sector k of the azimuth, leg coordinate
   s = distance to the union of the N sector meridians.  The central fibre is the union of the
   N meridians.  For N = 3 the width is 2 pi / 3 (= boundary tripod bound), so
   UW_1(H) <= 2 pi / 3 < pi: tree targets beat interval targets.
3. Boundary circle -> tree: for comparison, the expected sharp bound 2 pi / 3 for maps from
   S^1 (length 2 pi) to trees, matching Katz's FillRad(S^1) = pi / 3 (not proved in Lean).
4. Coarea sanity checks on a PL mesh of H: for the 1-Lipschitz polar angle,
   sum_T area_T |grad_T f| (= integral of PL level-set lengths, exact for PL f) vs area 2 pi;
   and the integer graph coarea identity of `DiscreteCoarea.sum_pos_part_eq_sum_outCut`.

Fibre diameters are computed from samples binned by the map value (bin width `--bin`), pairwise
distances in blocks of at most `--block` rows (never a dense points x points matrix).
"""

from __future__ import annotations

import argparse
import json
import math
import time

import numpy as np
from scipy.spatial import ConvexHull

PI = math.pi


def hemisphere_points(n: int, n_bdry: int) -> np.ndarray:
    """Fibonacci points on the open upper hemisphere plus `n_bdry` equator points."""
    i = np.arange(n) + 0.5
    z = i / n                      # uniform in z on (0, 1): uniform area on the hemisphere
    phi = i * PI * (3.0 - math.sqrt(5.0))
    r = np.sqrt(1.0 - z * z)
    pts = np.stack([r * np.cos(phi), r * np.sin(phi), z], axis=1)
    a = 2 * PI * np.arange(n_bdry) / n_bdry
    bd = np.stack([np.cos(a), np.sin(a), np.zeros(n_bdry)], axis=1)
    return np.vstack([pts, bd])


def sphere_dist(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return np.arccos(np.clip(a @ b.T, -1.0, 1.0))


def set_diam(p: np.ndarray, block: int) -> float:
    """Max pairwise great-circle distance, computed in row blocks."""
    best = 0.0
    for s in range(0, len(p), block):
        d = sphere_dist(p[s:s + block], p)
        best = max(best, float(d.max()))
    return best


def fibre_width(pts: np.ndarray, labels: np.ndarray, block: int) -> tuple[float, object]:
    """Max over label classes of the class diameter; returns (width, worst label)."""
    best, arg = 0.0, None
    for lab in np.unique(labels, axis=0):
        mask = np.all(labels == lab, axis=1) if labels.ndim == 2 else labels == lab
        if mask.sum() < 2:
            continue
        d = set_diam(pts[mask], block)
        if d > best:
            best, arg = d, lab.tolist() if hasattr(lab, "tolist") else lab
    return best, arg


def polar(pts: np.ndarray) -> np.ndarray:
    return np.arccos(np.clip(pts[:, 2], -1.0, 1.0))


def azimuth(pts: np.ndarray) -> np.ndarray:
    return np.mod(np.arctan2(pts[:, 1], pts[:, 0]), 2 * PI)


def npod_map(pts: np.ndarray, n_legs: int) -> tuple[np.ndarray, np.ndarray]:
    """(leg index, leg coordinate s) of the N-pod map; s = 0 is the centre."""
    az = azimuth(pts)
    width = 2 * PI / n_legs
    leg = np.floor(az / width).astype(int) % n_legs
    # distance on the sphere to the meridian plane through azimuth beta is asin(|<x, n>|)
    # (the nearest point of the great circle; within a sector of angle < pi it lies on the
    # half-meridian).  s = min over the two bounding meridians of the sector.
    b0 = leg * width
    b1 = b0 + width
    n0 = np.stack([-np.sin(b0), np.cos(b0), np.zeros_like(b0)], axis=1)
    n1 = np.stack([-np.sin(b1), np.cos(b1), np.zeros_like(b1)], axis=1)
    s0 = np.arcsin(np.clip(np.abs(np.sum(pts * n0, axis=1)), 0, 1))
    s1 = np.arcsin(np.clip(np.abs(np.sum(pts * n1, axis=1)), 0, 1))
    return leg, np.minimum(s0, s1)


def interval_width(pts, values, h, block):
    lab = np.floor(values / h).astype(int)
    return fibre_width(pts, lab, block)


def npod_width(pts, n_legs, h, block):
    leg, s = npod_map(pts, n_legs)
    sb = np.floor(s / h).astype(int)
    leg = np.where(sb == 0, -1, leg)  # the first bin of every leg is merged into the centre
    return fibre_width(pts, np.stack([leg, sb], axis=1), block)


def pl_coarea(n_mesh: int, n_bdry: int) -> dict:
    """PL mesh of H from the convex hull of sphere points; coarea checks for the polar angle."""
    up = hemisphere_points(n_mesh, n_bdry)
    pts = np.vstack([up, np.array([[0.0, 0.0, -1.0]])])  # one point below closes the hull
    hull = ConvexHull(pts)
    tri = hull.simplices[np.all(hull.simplices < len(up), axis=1)]
    v = up
    f = polar(v)
    a, b, c = v[tri[:, 0]], v[tri[:, 1]], v[tri[:, 2]]
    area = 0.5 * np.linalg.norm(np.cross(b - a, c - a), axis=1)
    # PL gradient magnitude of f on each flat triangle
    e1, e2 = b - a, c - a
    g11, g12, g22 = np.sum(e1 * e1, 1), np.sum(e1 * e2, 1), np.sum(e2 * e2, 1)
    d1, d2 = f[tri[:, 1]] - f[tri[:, 0]], f[tri[:, 2]] - f[tri[:, 0]]
    det = g11 * g22 - g12 * g12
    grad_sq = (g22 * d1 * d1 - 2 * g12 * d1 * d2 + g11 * d2 * d2) / det
    coarea = float(np.sum(area * np.sqrt(np.maximum(grad_sq, 0))))
    # integer graph coarea identity: sum over darts of (dphi)^+ vs sum_t outCut(phi <= t)
    edges = np.unique(np.sort(np.vstack([tri[:, [0, 1]], tri[:, [1, 2]], tri[:, [0, 2]]]), 1),
                      axis=0)
    darts = np.vstack([edges, edges[:, ::-1]])
    phi = np.round(f / (PI / 2) * 64).astype(int)
    lhs = int(np.sum(np.maximum(phi[darts[:, 1]] - phi[darts[:, 0]], 0)))
    rhs = 0
    for t in range(int(phi.min()), int(phi.max())):
        rhs += int(np.sum((phi[darts[:, 0]] <= t) & (phi[darts[:, 1]] > t)))
    return {"vertices": int(len(v)), "triangles": int(len(tri)),
            "pl_area": float(area.sum()), "two_pi": 2 * PI,
            "pl_coarea_integral_of_level_lengths": coarea,
            "coarea_over_area": coarea / float(area.sum()),
            "graph_coarea_lhs_sum_pos_part": lhs, "graph_coarea_rhs_sum_outCut": rhs,
            "graph_coarea_identity_holds": lhs == rhs}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=20000, help="interior samples")
    ap.add_argument("--n-bdry", type=int, default=720)
    ap.add_argument("--bin", type=float, default=0.01, help="fibre bin width")
    ap.add_argument("--block", type=int, default=2000)
    ap.add_argument("--mesh", type=int, default=6000)
    ap.add_argument("--max-legs", type=int, default=8)
    ap.add_argument("--out", default="benchmarks/urysohn_width.json")
    args = ap.parse_args()
    t0 = time.time()
    pts = hemisphere_points(args.n, args.n_bdry)
    res: dict = {"script": "scripts/urysohn_width_numerics.py", "args": vars(args),
                 "pi": PI, "two_pi_over_3": 2 * PI / 3}

    w, lab = interval_width(pts, polar(pts), args.bin, args.block)
    res["interval_polar_angle"] = {"width": w, "worst_bin": lab,
                                   "lean_lower_bound": PI, "ratio_to_pi": w / PI}
    p0 = np.array([1.0, 0.0, 0.0])
    w2, lab2 = interval_width(pts, sphere_dist(pts, p0[None, :])[:, 0], args.bin, args.block)
    res["interval_dist_to_boundary_point"] = {"width": w2, "worst_bin": lab2,
                                              "ratio_to_pi": w2 / PI}
    pods = {}
    for n_legs in range(2, args.max_legs + 1):
        wn, labn = npod_width(pts, n_legs, args.bin, args.block)
        centre = 2 * PI * (n_legs // 2) / n_legs  # diameter of the N meridian endpoints
        pods[str(n_legs)] = {"width": wn, "worst_fibre": labn,
                             "centre_fibre_boundary_diam": min(centre, PI),
                             "ratio_to_two_pi_over_3": wn / (2 * PI / 3)}
        print(f"N={n_legs}: width {wn:.4f}", flush=True)
    res["npod_maps"] = pods
    best = min(pods, key=lambda k: pods[k]["width"])
    res["best_tree_map"] = {"legs": int(best), "width": pods[best]["width"]}
    res["pl_coarea"] = pl_coarea(args.mesh, args.n_bdry // 4)
    res["summary"] = {
        "widthInto_R_hemisphere": "= pi (Lean lower bound pi, polar angle attains it)",
        "UW1_hemisphere_upper": pods[best]["width"],
        "tree_targets": "2 pi / 3 = Lean lower bound for every finite tree (UrysohnTreeSet); "
                        "tripod attains it (UrysohnHemisphere); binned estimate overshoots by O(bin)",
    }
    res["seconds"] = round(time.time() - t0, 2)
    with open(args.out, "w") as fh:
        json.dump(res, fh, indent=2)
    print(json.dumps(res["summary"], indent=2))
    print(json.dumps({k: res[k] for k in ["interval_polar_angle", "best_tree_map"]}, indent=2))
    print(json.dumps(res["pl_coarea"], indent=2))


if __name__ == "__main__":
    main()
