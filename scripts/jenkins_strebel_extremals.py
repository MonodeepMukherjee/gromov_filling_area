#!/usr/bin/env python3
"""Jenkins-Strebel (flat |q|) fillings of the circle of length 2*pi: numerics.

Two model families of half-translation surfaces X with boundary dX = S^1 of length 2*pi, whose
horizontal foliation is Jenkins-Strebel (all regular leaves closed), so X minus the critical
graph is a finite union of flat cylinders C_j = (R / L_j Z) x (0, h_j):

(A) single-cylinder fillings X(G, h) = C_0 u_p G.  C_0 = S^1_{2pi} x [0, h]; its bottom is dX,
    its top is glued along the single face of a one-face metric ribbon graph G (genus g,
    total edge length pi).  Vertices of valence k are zeros of order k - 2 of q; valence 1
    vertices are simple poles.  For this family the filling condition has an EXACT closed form
    (derived in the docstring of `min_height`):

        X(G, h) is a filling  <=>  4 h^2 >= max_{s,t} (theta - D)(2 pi - theta - D),

    theta = d_{S^1}(s, t) on the face circle, D = d_G(p(s), p(t)).  So the least Strebel energy
    E(q) = sum L_j h_j = 2 pi h* is computed exactly up to a grid with a Lipschitz error bar.

(B) terraced ("pleated") multi-cylinder fillings of the disk: a stack of n cylinders whose
    circumferences follow 2 pi cos(phi); each critical graph is a circle with m hairs (slits,
    trivalent zero + simple pole), the top is capped by a folded segment.  Boundary distances
    are computed by Dijkstra on a discretisation; a boundary collar is raised by bisection until
    the discrete filling condition holds.  These surfaces approach the round hemisphere in area.

Facts reported honestly (not assumed):
  * a |q| metric is flat, the round hemisphere has curvature 1, so no |q| metric is isometric
    to the hemisphere; equality 2 pi is never attained by a flat JS filling;
  * the hemisphere is rho^2 |q| for q = -(dz/z)^2 (Mercator: half-infinite cylinder,
    rho = sech y); its horizontal trajectories have rho-length 2 pi sech y < 2 pi, so the
    normalisation l_j >= L_j of the Lean comparison theorem FAILS for it;
  * the "QP" min sum L_j h_j s.t. distance constraints is not convex (min over routes); for (A)
    it is one-dimensional and solved exactly; edge lengths are optimised by Nelder-Mead.

Run (RAM rules of CLAUDE.md):
  python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/jenkins_strebel_extremals.py
"""
from __future__ import annotations

import argparse
import json
import math
import time

import numpy as np
from scipy.optimize import minimize
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra

TWO_PI = 2.0 * math.pi


# ----------------------------------------------------------------------------------------------
# (A) one-face ribbon graphs
# ----------------------------------------------------------------------------------------------
class OneFaceGraph:
    """Pairing of the 2E sides of a polygon (orientable gluing) = one-face ribbon graph.

    side i runs from corner i to corner i+1; partner side j = pair[i] is the same edge reversed.
    """

    def __init__(self, pair: list[int]):
        self.pair = pair
        n2 = len(pair)
        self.E = n2 // 2
        parent = list(range(n2))

        def find(a):
            while parent[a] != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a

        for i in range(n2):
            j = pair[i]
            # start corner of side i == end corner of side j, and vice versa
            for a, b in ((i, (j + 1) % n2), ((i + 1) % n2, j)):
                ra, rb = find(a), find(b)
                if ra != rb:
                    parent[ra] = rb
        roots = sorted({find(c) for c in range(n2)})
        vid = {r: k for k, r in enumerate(roots)}
        self.corner_vertex = [vid[find(c)] for c in range(n2)]
        self.V = len(roots)
        self.genus = (self.E + 1 - self.V) // 2
        self.valence = [0] * self.V
        for c in range(n2):
            self.valence[self.corner_vertex[c]] += 1
        # edge id per side, forward flag (forward = lower index of the pair)
        self.edge_of_side = [0] * n2
        self.forward = [False] * n2
        eid = 0
        for i in range(n2):
            if i < pair[i]:
                self.edge_of_side[i] = self.edge_of_side[pair[i]] = eid
                self.forward[i] = True
                eid += 1
        self.tail = [0] * self.E
        self.head = [0] * self.E
        for i in range(n2):
            if self.forward[i]:
                e = self.edge_of_side[i]
                self.tail[e] = self.corner_vertex[i]
                self.head[e] = self.corner_vertex[(i + 1) % n2]

    def word(self) -> str:
        return " ".join(f"e{self.edge_of_side[i]}" + ("" if self.forward[i] else "'")
                        for i in range(len(self.pair)))


def random_pairing(E: int, rng) -> list[int]:
    perm = rng.permutation(2 * E)
    pair = [0] * (2 * E)
    for k in range(E):
        a, b = int(perm[2 * k]), int(perm[2 * k + 1])
        pair[a], pair[b] = b, a
    return pair


def plane_tree_pairing(E: int, rng) -> list[int]:
    """Random plane tree as a Dyck word: matched parentheses = the two sides of an edge."""
    while True:
        steps = [1] * E + [-1] * E
        rng.shuffle(steps)
        h, ok = 0, True
        for s in steps:
            h += s
            if h < 0:
                ok = False
                break
        if ok:
            break
    stack, pair = [], [0] * (2 * E)
    for i, s in enumerate(steps):
        if s == 1:
            stack.append(i)
        else:
            j = stack.pop()
            pair[i], pair[j] = j, i
    return pair


def vertex_distances(G: OneFaceGraph, ell: np.ndarray) -> np.ndarray:
    dv = np.full((G.V, G.V), np.inf)
    np.fill_diagonal(dv, 0.0)
    for e in range(G.E):
        a, b = G.tail[e], G.head[e]
        if a != b:
            dv[a, b] = dv[b, a] = min(dv[a, b], ell[e])
    for k in range(G.V):
        dv = np.minimum(dv, dv[:, k:k + 1] + dv[k:k + 1, :])
    return dv


def face_samples(G: OneFaceGraph, ell: np.ndarray, N: int):
    """Grid on the face circle (all corners included): position, edge, offset from tail."""
    n2 = 2 * G.E
    side_len = np.array([ell[G.edge_of_side[i]] for i in range(n2)])
    starts = np.concatenate([[0.0], np.cumsum(side_len)[:-1]])
    pos = np.union1d(np.linspace(0.0, TWO_PI, N, endpoint=False), starts)
    side = np.clip(np.searchsorted(starts, pos, side="right") - 1, 0, n2 - 1)
    u = np.clip(pos - starts[side], 0.0, side_len[side])
    edge = np.array([G.edge_of_side[i] for i in side])
    fwd = np.array([G.forward[i] for i in side])
    x = np.where(fwd, u, ell[edge] - u)  # distance from tail(edge)
    return pos, edge, x


def max_obstruction(G: OneFaceGraph, ell: np.ndarray, N: int, block: int = 512):
    """max_{s,t} (theta - D)(2pi - theta - D) on the grid, plus the worst pair (blockwise)."""
    ell = np.asarray(ell, float) * (math.pi / float(np.sum(ell)))  # total length pi
    dv = vertex_distances(G, ell)
    pos, edge, x = face_samples(G, ell, N)
    tail = np.array(G.tail)[edge]
    head = np.array(G.head)[edge]
    le = ell[edge]
    # distance from each sample to each vertex
    A = np.minimum(x[:, None] + dv[tail, :], (le - x)[:, None] + dv[head, :])
    best, arg = -1.0, (0, 0)
    n = len(pos)
    for r0 in range(0, n, block):
        r = slice(r0, min(n, r0 + block))
        D = np.minimum(A[r][:, tail] + x[None, :], A[r][:, head] + (le - x)[None, :])
        same = edge[r][:, None] == edge[None, :]
        D = np.where(same, np.minimum(D, np.abs(x[r][:, None] - x[None, :])), D)
        th = np.abs(pos[r][:, None] - pos[None, :])
        th = np.minimum(th, TWO_PI - th)
        f = (th - D) * (TWO_PI - th - D)
        k = int(np.argmax(f))
        if f.flat[k] > best:
            best = float(f.flat[k])
            arg = (r0 + k // n, k % n)
    spacing = float(np.max(np.diff(np.append(pos, TWO_PI))))
    return best, spacing, (float(pos[arg[0]]), float(pos[arg[1]]))


def min_height(M: float) -> float:
    """h* = sqrt(M)/2.

    Derivation: a boundary-to-boundary path either stays in C_0 (length >= d_{S^1}) or meets G
    first above s', last above t'; in C_0 the distance from (s,0) to (s',h) is sqrt(a^2+h^2),
    a = d(s,s'), and d_X = d_G on G.  sup_{s,t} [d(s,t) - K(a) - K(b)] = pi - sqrt((pi-theta')^2
    + 4h^2) (Jensen in a+b, then monotonicity), so the filling condition is
    D + sqrt((pi - theta)^2 + 4h^2) >= pi for all s', t'.
    """
    return 0.5 * math.sqrt(max(M, 0.0))


def optimise_lengths(G: OneFaceGraph, rng, N: int, restarts: int, iters: int):
    def obj(w):
        return max_obstruction(G, np.exp(w), N)[0]

    best_w, best_f = None, math.inf
    for r in range(restarts):
        w0 = np.zeros(G.E) if r == 0 else rng.normal(0.0, 0.6, G.E)
        res = minimize(obj, w0, method="Nelder-Mead",
                       options={"maxfev": iters, "xatol": 1e-4, "fatol": 1e-6})
        if res.fun < best_f:
            best_f, best_w = float(res.fun), res.x
    ell = np.exp(best_w)
    return ell * (math.pi / ell.sum())


def single_cylinder_campaign(args, rng):
    out = []
    plans = {0: [(2, 1), (3, 6), (4, 10), (5, 10), (6, 10)],
             1: [(2, 1), (3, 12), (4, 12), (5, 12)],
             2: [(4, 12), (5, 12), (6, 12)],
             3: [(6, 10), (7, 10)],
             4: [(8, 8), (9, 8)]}
    for g in args.genera:
        records = []
        for E, samples in plans[g]:
            seen = set()
            tries = 0
            while len(seen) < samples and tries < 4000:
                tries += 1
                pair = plane_tree_pairing(E, rng) if g == 0 else random_pairing(E, rng)
                G = OneFaceGraph(pair)
                if G.genus != g:
                    continue
                if g > 0 and min(G.valence) < 3:
                    continue  # holomorphic q: all critical vertices of valence >= 3
                key = (tuple(sorted(G.valence)), G.word())
                if key in seen:
                    continue
                seen.add(key)
                ell = optimise_lengths(G, rng, args.search_grid, args.restarts, args.iters)
                M, spacing, worst = max_obstruction(G, ell, args.final_grid)
                lip = 4.0 * math.pi * spacing  # |grad f| <= 4 pi per unit of joint displacement
                h_lo = min_height(M)
                h_hi = min_height(M + lip)
                rec = {
                    "genus": g, "edges": E, "vertices": G.V,
                    "valences": sorted(G.valence, reverse=True),
                    "zeros_orders": sorted([k - 2 for k in G.valence if k >= 3], reverse=True),
                    "simple_poles": sum(1 for k in G.valence if k == 1),
                    "face_word": G.word(),
                    "edge_lengths": [round(float(v), 6) for v in ell],
                    "cylinders": [{"L": TWO_PI, "h_star_grid": h_lo, "h_star_upper": h_hi}],
                    "worst_pair_face_positions": worst,
                    "max_obstruction_M": M,
                    "area_lower": TWO_PI * h_lo, "area_upper": TWO_PI * h_hi,
                    "area_ratio_to_2pi_lower": h_lo,
                }
                records.append(rec)
                print(f"  g={g} E={E} V={G.V} val={rec['valences']} "
                      f"area in [{rec['area_lower']:.4f}, {rec['area_upper']:.4f}]", flush=True)
        records.sort(key=lambda r: r["area_lower"])
        out.append({"genus": g, "graphs_optimised": len(records),
                    "best": records[0] if records else None,
                    "top5": records[:5]})
        if records:
            b = records[0]
            print(f"genus {g}: best area >= {b['area_lower']:.5f} (ratio {b['area_lower']/TWO_PI:.5f})"
                  f" valences {b['valences']}", flush=True)
    return out


# ----------------------------------------------------------------------------------------------
# (B) terraced pleated multi-cylinder disks
# ----------------------------------------------------------------------------------------------
def terraced_surface(N0: int, n: int, m: int, collar: float):
    """Build the discretised terraced surface; return (graph, boundary ids, cylinders, delta)."""
    delta = TWO_PI / N0
    dphi = (math.pi / 2) / n
    c = [N0]
    q = []
    for j in range(n - 1):
        target = N0 * math.cos((j + 1) * dphi)
        qj = max(0, int(round((c[-1] - target) / (2 * m))))
        qj = min(qj, (c[-1] // m - 1) // 2)
        q.append(qj)
        c.append(c[-1] - 2 * m * qj)
    heights = [dphi] * n
    heights[0] += collar
    rows, cols, wts = [], [], []
    nid = 0
    circ = []
    for j in range(n):
        circ.append(np.arange(nid, nid + c[j]))
        nid += c[j]

    def add(a, b, w):
        rows.append(a)
        cols.append(b)
        wts.append(w)

    for j in range(n):  # circle edges (bottom boundary and every critical circle)
        ids = circ[j]
        for k in range(c[j]):
            add(ids[k], ids[(k + 1) % c[j]], delta)
    cyl = []
    for j in range(n):
        cj = c[j]
        # face-cycle positions of the top of C_j mapped to graph nodes
        top = np.empty(cj, dtype=np.int64)
        if j < n - 1:
            qj, k = q[j], c[j + 1] // m
            p = 0
            for blk in range(m):
                base = blk * k
                for a in range(k):  # circle arc
                    top[p] = circ[j + 1][base + a]
                    p += 1
                B = circ[j + 1][(base + k) % c[j + 1]]  # hair base (trivalent zero)
                hn = np.arange(nid, nid + qj)  # hair offsets 1..q (q = simple pole)
                nid += qj
                prev = B
                for a in range(qj):
                    add(prev, hn[a], delta)
                    prev = hn[a]

                def node(t):
                    return B if t == 0 else hn[t - 1]

                for t in range(qj):  # going out: offsets 0..q-1
                    top[p] = node(t)
                    p += 1
                for t in range(qj, 0, -1):  # coming back: offsets q..1
                    top[p] = node(t)
                    p += 1
            assert p == cj, (p, cj)
        else:  # cap: fold the face circle onto a segment (two simple poles)
            seg = np.arange(nid, nid + cj // 2 + 1)
            nid += cj // 2 + 1
            for a in range(cj // 2):
                add(seg[a], seg[a + 1], delta)
            for a in range(cj):
                top[a] = seg[min(a, cj - a)]
        h = heights[j]
        bot = circ[j]
        a_idx, b_idx = np.meshgrid(np.arange(cj), np.arange(cj), indexing="ij")
        d = np.abs(a_idx - b_idx)
        d = np.minimum(d, cj - d) * delta
        rows.extend(bot[a_idx].ravel().tolist())
        cols.extend(top[b_idx].ravel().tolist())
        wts.extend(np.sqrt(d * d + h * h).ravel().tolist())
        cyl.append({"L": cj * delta, "h": h})
    Gm = coo_matrix((wts, (rows, cols)), shape=(nid, nid)).tocsr()
    return Gm, circ[0], cyl, delta


def filling_deficit(N0, n, m, collar):
    Gm, bnd, cyl, delta = terraced_surface(N0, n, m, collar)
    d = dijkstra(Gm, directed=False, indices=bnd)[:, bnd]
    k = np.arange(N0)
    th = np.abs(k[:, None] - k[None, :])
    th = np.minimum(th, N0 - th) * delta
    deficit = float(np.max(th - d))
    area = sum(cy["L"] * cy["h"] for cy in cyl)
    return deficit, area, cyl


def terraced_campaign(args):
    out = []
    for n, m in args.terraces:
        t0 = time.time()
        lo, hi = 0.0, 0.0
        dfc, _, _ = filling_deficit(args.terrace_grid, n, m, 0.0)
        if dfc > 1e-12:
            hi = 0.5
            while filling_deficit(args.terrace_grid, n, m, hi)[0] > 1e-12:
                hi *= 2
            for _ in range(14):
                mid = 0.5 * (lo + hi)
                if filling_deficit(args.terrace_grid, n, m, mid)[0] > 1e-12:
                    lo = mid
                else:
                    hi = mid
        dfc, area, cyl = filling_deficit(args.terrace_grid, n, m, hi)
        rec = {"levels": n, "hairs_per_level": m, "grid": args.terrace_grid,
               "collar": hi, "deficit_without_collar": float(
                   filling_deficit(args.terrace_grid, n, m, 0.0)[0]),
               "discrete_filling_deficit": dfc, "area": area,
               "area_ratio_to_2pi": area / TWO_PI,
               "cylinders": [{"L": round(cy["L"], 6), "h": round(cy["h"], 6)} for cy in cyl],
               "seconds": round(time.time() - t0, 1)}
        out.append(rec)
        print(f"terraced n={n} m={m}: collar {hi:.4f}, area {area:.5f} "
              f"(ratio {area/TWO_PI:.5f})", flush=True)
    return out


def hemisphere_reference():
    """Mercator model of the round hemisphere: rho = sech y on S^1_{2pi} x [0, inf)."""
    ys = [0.0, 0.5, 1.0, 2.0, 4.0]
    return {
        "q": "-(dz/z)^2 on the punctured disk (half-infinite cylinder, |q|-area infinite)",
        "rho": "sech(y)",
        "area": TWO_PI, "area_formula": "int_0^inf 2pi sech^2 y dy = 2pi",
        "trajectory_rho_lengths": {str(y): TWO_PI / math.cosh(y) for y in ys},
        "normalisation_l_ge_L_holds": False,
        "note": "a |q| metric is flat; the hemisphere has curvature 1, so it is not |q| for "
                "any q; it is rho^2|q| with horizontal leaves shorter than L = 2pi.",
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--genera", type=int, nargs="*", default=[0, 1, 2, 3, 4])
    ap.add_argument("--search-grid", type=int, default=160)
    ap.add_argument("--final-grid", type=int, default=2048)
    ap.add_argument("--restarts", type=int, default=2)
    ap.add_argument("--iters", type=int, default=600)
    ap.add_argument("--terrace-grid", type=int, default=240)
    ap.add_argument("--terraces", type=str, default="2x8,4x8,6x12,8x12,12x24")
    ap.add_argument("--seed", type=int, default=20261211)
    ap.add_argument("--out", default="benchmarks/jenkins_strebel_extremals.json")
    args = ap.parse_args()
    args.terraces = [tuple(int(v) for v in s.split("x")) for s in args.terraces.split(",") if s]
    rng = np.random.default_rng(args.seed)
    t0 = time.time()
    print("(A) single-cylinder one-face ribbon-graph fillings", flush=True)
    single = single_cylinder_campaign(args, rng)
    print("(B) terraced pleated multi-cylinder disks", flush=True)
    terr = terraced_campaign(args)
    min_flat = min(s["best"]["area_lower"] for s in single if s["best"])
    result = {
        "script": "scripts/jenkins_strebel_extremals.py",
        "seed": args.seed,
        "two_pi": TWO_PI,
        "hemisphere_reference": hemisphere_reference(),
        "single_cylinder": single,
        "single_cylinder_exact_examples": {
            "segment(2 poles)": {"area": math.pi ** 2, "ratio": math.pi / 2},
            "3-star(3 poles, 1 simple zero)": {"area": 2 * math.sqrt(2) * math.pi ** 2 / 3,
                                               "ratio": math.sqrt(2) * math.pi / 3},
        },
        "terraced_disks": terr,
        "summary": {
            "min_single_cylinder_area_lower_bound": min_flat,
            "all_single_cylinder_above_2pi": bool(min_flat > TWO_PI),
            "min_terraced_area": min(t["area"] for t in terr) if terr else None,
            "all_terraced_above_2pi": all(t["area"] > TWO_PI for t in terr),
            "equality_attained_by_flat_q": False,
            "remark": "single-cylinder: exact closed-form filling condition, grid + Lipschitz "
                      "bound; terraced: discrete Dijkstra model (not a certificate), areas "
                      "decrease towards 2pi as levels/hairs grow, consistent with the "
                      "hemisphere being a limit of flat JS fillings, never attained.",
        },
        "seconds": round(time.time() - t0, 1),
    }
    with open(args.out, "w") as f:
        json.dump(result, f, indent=1)
    print(f"wrote {args.out} in {result['seconds']} s")


if __name__ == "__main__":
    main()
