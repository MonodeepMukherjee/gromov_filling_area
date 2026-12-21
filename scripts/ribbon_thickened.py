#!/usr/bin/env python3
"""Thickened ribbon graphs: isometry deficit vs width (area).

Each edge e of a one-face ribbon graph becomes a flat strip [0, l_e] x [-w/2, w/2];
each vertex of degree d >= 3 becomes a regular d-gon of side w (d = 2: the strips
are joined straight; d = 1: the strip end is capped, and the boundary runs across
the cap).  The surface metric is approximated by a 16-neighbour grid graph on the
strips plus exact Euclidean (convex) distances inside each vertex polygon.  The
boundary is rescaled to length 2*pi, and we report

    delta(w) = max_{x,y on boundary} d_S1(x, y) - d_surface(x, y)

minimised over edge lengths, together with the area.  Zero width gives back the
ribbon-graph sweep, where delta >= 2*pi/3 (proved in RibbonGraphDeficit.lean).
The grid slightly overestimates d_surface, so delta is slightly underestimated.
"""
import argparse
import json
import math
import os
import sys
import time

import numpy as np
from scipy.optimize import minimize
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra

sys.path.insert(0, os.path.dirname(__file__))
from ribbon_graph_filling import RibbonMap  # noqa: E402

TWO_PI = 2 * math.pi
NBR = [(1, 0), (0, 1), (1, 1), (1, -1), (2, 1), (1, 2), (2, -1), (1, -2)]


def build(p, lengths, w, h):
    rm = RibbonMap(tuple(p), 2)
    m2 = len(p)
    sigma = [(p[c] + 1) % m2 for c in range(m2)]
    mcross = max(3, int(round(w / h)) + 1)
    hu = w / (mcross - 1)
    rows, cols, wts = [], [], []
    node = 0
    strips = {}
    for e, i in enumerate(rm.canon):
        L = max(lengths[e], 1e-9)
        K = max(2, int(round(L / h)) + 1)
        ht = L / (K - 1)
        ids = np.arange(node, node + K * mcross).reshape(K, mcross)
        node += K * mcross
        strips[e] = (ids, K)
        for da, db in NBR:
            a0, a1 = 0, K - da
            for b in range(mcross):
                bb = b + db
                if not (0 <= bb < mcross) or a1 <= 0:
                    continue
                d = math.hypot(da * ht, db * hu)
                rows.extend(ids[a0:a1, b])
                cols.extend(ids[a0 + da:a1 + da, bb])
                wts.extend([d] * (a1 - a0))
    # vertex polygons
    seen, area_poly = set(), 0.0
    for c0 in range(m2):
        if c0 in seen:
            continue
        cyc = [c0]
        while sigma[cyc[-1]] != c0:
            cyc.append(sigma[cyc[-1]])
        seen.update(cyc)
        d = len(cyc)
        if d >= 3:
            R = w / (2 * math.sin(math.pi / d))
            P = {c: np.array([R * math.cos(2 * math.pi * k / d),
                              R * math.sin(2 * math.pi * k / d)])
                 for k, c in enumerate(cyc)}
            area_poly += 0.25 * d * w * w / math.tan(math.pi / d)
        pts, pid = [], []
        for c in cyc:
            sc = sigma[c]
            if d >= 3:
                A, B = P[c], P[sc]
            elif d == 2:
                A, B = ((np.array([0.0, 0]), np.array([w, 0.0])) if c == cyc[0]
                        else (np.array([w, 0.0]), np.array([0.0, 0])))
            else:
                A, B = np.array([0.0, 0]), np.array([w, 0.0])
            # polygon side c -> sigma(c) is the strip end where side c starts
            e = rm.edge_of[c]
            ids, K = strips[e]
            if c < p[c]:          # canonical side starts at t = 0, u = +w/2 at corner c
                col = ids[0, :]             # b = 0 is u = +w/2
            else:                 # side c is the twin: starts at t = l, u = -w/2
                col = ids[K - 1, ::-1]      # reversed so index 0 is u = -w/2
            for b in range(mcross):
                pts.append(A + (B - A) * b / (mcross - 1))
                pid.append(col[b])
        pts = np.array(pts)
        D = np.hypot(*(pts[:, None, :] - pts[None, :, :]).transpose(2, 0, 1))
        for x in range(len(pid)):
            for y in range(x + 1, len(pid)):
                rows.append(pid[x])
                cols.append(pid[y])
                wts.append(max(D[x, y], 1e-12))
    # boundary walk
    bnd = []
    for i in range(m2):
        e = rm.edge_of[i]
        ids, K = strips[e]
        if i < p[i]:
            bnd.extend(ids[:, 0])
        else:
            bnd.extend(ids[::-1, -1])
        if sigma[(i + 1) % m2] == (i + 1) % m2:   # leaf corner: run across the cap
            ids2, K2 = strips[e]
            colend = ids2[-1, :] if i < p[i] else ids2[0, ::-1]
            bnd.extend(colend[1:-1])
    G = coo_matrix((wts, (rows, cols)), shape=(node, node)).tocsr()
    area = w * sum(lengths) + area_poly
    return G, np.array(bnd), area


def deficit(p, lengths, w, h):
    G, bnd, area = build(p, lengths, w, h)
    D = dijkstra(G, directed=False, indices=bnd)[:, bnd]
    step = np.array([D[k, (k + 1) % len(bnd)] for k in range(len(bnd))])
    total = step.sum()
    sc = TWO_PI / total
    pos = np.r_[0, np.cumsum(step)[:-1]] * sc
    diff = np.abs(pos[:, None] - pos[None, :])
    ds1 = np.minimum(diff, TWO_PI - diff)
    return float((ds1 - D * sc).max()), area * sc * sc


def lengths_from(z, n, floor):
    v = np.exp(z - z.max())
    v = v / v.sum()
    return math.pi * (floor / n + (1 - floor) * v)


def optimise(p, w, h, floor, starts, rng, x0=None):
    n = len(p) // 2
    best = None
    for s in range(starts):
        z0 = (np.zeros(n) if s == 0 else rng.normal(0, 0.6, n)) if x0 is None or s else x0
        f = lambda z: deficit(p, lengths_from(z, n, floor), w, h)[0]  # noqa: E731
        r = minimize(f, z0, method="Nelder-Mead",
                     options={"maxiter": 60 * n, "xatol": 1e-3, "fatol": 1e-4})
        if best is None or r.fun < best[0]:
            best = (float(r.fun), r.x)
    L = lengths_from(best[1], n, floor)
    d, area = deficit(p, L, w, h)
    return d, area, L, best[1]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--widths", default="0.02,0.05,0.1,0.2,0.4,0.8")
    ap.add_argument("--h", type=float, default=0.02)
    ap.add_argument("--starts", type=int, default=3)
    ap.add_argument("--out", default="results/ribbon_graph/thickened.json")
    ap.add_argument("--genera", default="0,1,2,3")
    ap.add_argument("--variants", default="free,handles_kept")
    a = ap.parse_args()
    recs = json.load(open("results/ribbon_graph/summary.json"))["records"]
    maps = {}
    for r in recs:
        g = r["genus"]
        if g not in maps or r["best_opt_deficit"] < maps[g]["best_opt_deficit"] - 1e-9:
            maps[g] = r
    # genus 0: prefer the 3-edge tripod; forced variant keeps every edge >= floor
    rng = np.random.default_rng(1)
    out = json.load(open(a.out)) if os.path.exists(a.out) else []
    done = {(r["genus"], r["variant"], r["width"]) for r in out}
    genera = [int(x) for x in a.genera.split(",")]
    for g in [g for g in sorted(maps) if g in genera]:
        p = maps[g]["pairing"]
        for variant, floor in (("free", 0.0), ("handles_kept", 0.5)):
            if (g == 0 and variant == "handles_kept") or variant not in a.variants:
                continue
            x0 = None
            for w in [float(x) for x in a.widths.split(",")]:
                if (g, variant, w) in done:
                    continue
                t = time.time()
                hh = min(max(a.h, w / 10), w / 2)
                d, area, L, x0 = optimise(p, w, hh, floor, a.starts, rng, x0)
                rec = {"genus": g, "variant": variant, "width": w, "deficit": d,
                       "area": area, "lengths": [float(x) for x in L], "pairing": p}
                out.append(rec)
                print(f"g={g} {variant:12s} w={w:5.2f} area={area:7.4f} "
                      f"delta/pi={d / math.pi:.4f} ({time.time() - t:.0f}s)", flush=True)
                json.dump(out, open(a.out, "w"), indent=1)


if __name__ == "__main__":
    main()
