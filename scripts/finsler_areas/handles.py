"""Can handles make a Finsler cell cheaper for Riemannian surfaces? An attack on our own theorem.

The cell is the unit square with the l1 metric. A Riemannian surface imitates it if its boundary
is the boundary of the square and d(p, q) >= |p - q|_1 for all boundary points p, q. Theorem C in
visualizations/finsler_areas/README.md: such a surface has area >= 2, whatever its genus. Without
handles 2 is attained, by sqrt(2) times the Euclidean metric.

Here an optimiser looks for a cheaper surface. Cut pairs of parallel slits into the square and
glue them crosswise: going into one slit you come out of its partner. Each pair adds a handle.
On the glued surface take a conformal metric rho |dz| with rho constant on the cells of a grid.
Minimising the area under all distance constraints is a convex quadratic program:

    minimise sum w_v rho_v^2   subject to   length_rho(path) >= |p - q|_1  for all grid paths.

Violated shortest paths are added as cutting planes and the program is solved by dual coordinate
ascent. Printed areas are lower bounds of the program (its dual value) and feasible values (the
final rho rescaled until no grid path is too short).

    .venv/bin/python3 scripts/finsler_areas/handles.py
"""

from __future__ import annotations

import json
from concurrent.futures import ProcessPoolExecutor
from math import gcd
from pathlib import Path

import numpy as np
from numba import njit
from scipy.sparse import coo_matrix, csr_matrix
from scipy.sparse.csgraph import dijkstra

ROOT = Path(__file__).resolve().parents[2]
RES = ROOT / "results" / "finsler_areas"
STENCIL = [(a, b) for a in range(-2, 3) for b in range(-2, 3) if gcd(a, b) == 1]


class Surface:
    """Unit square with an (N+1) x (N+1) grid of nodes and cross-glued pairs of slits.

    A slit pair is ``(kind, x, y, m, s, t)`` in grid units: kind 'v' (vertical) or 'h', first slit
    from the half-integer point (x + 1/2, y + 1/2) over m steps, partner translated by (s, t).
    """

    def __init__(self, N, slits=()):
        self.N, self.slits = N, tuple(slits)
        self.cuts = []
        for kind, x, y, m, s, t in slits:
            self.cuts += [(kind, x + 0.5, y + 0.5, m, s, t),
                          (kind, x + s + 0.5, y + t + 0.5, m, -s, -t)]
        k = np.arange(N + 1)
        e = np.where((k == 0) | (k == N), 0.5, 1.0)
        self.w = np.outer(e, e).ravel() / N**2  # areas of the cells around the nodes
        self._edges()
        side = [(i, 0) for i in range(N)] + [(N, j) for j in range(N)]
        side += [(N - i, N) for i in range(N)] + [(0, N - j) for j in range(N)]
        self.rim_xy = np.array(side)
        self.rim = self.rim_xy[:, 0] * (N + 1) + self.rim_xy[:, 1]
        p = self.rim_xy / N
        self.need = np.abs(p[:, None] - p[None]).sum(2)

    def _shift(self, x, y, dx, dy, t0, t1):
        """Earliest crossing of a cut by (x, y) + t (dx, dy) for t0 < t <= t1."""
        best = None
        for kind, cx, cy, m, s, t in self.cuts:
            if kind == "v" and dx:
                q = (cx - x) / dx
                hit = cy < y + q * dy < cy + m
            elif kind == "h" and dy:
                q = (cy - y) / dy
                hit = cx < x + q * dx < cx + m
            else:
                continue
            if hit and t0 < q <= t1 and (best is None or q < best[0]):
                best = (q, s, t)
        return best

    def _edges(self):
        N, n1 = self.N, self.N + 1
        U, V, L, rows, cols, vals = [], [], [], [], [], []
        eps = 1e-9
        for dx, dy in STENCIL:
            if (dx, dy) < (0, 0):
                continue
            # parameters where the segment leaves a cell (half-integer coordinates)
            br = sorted({0.0, 1.0}
                        | {(k + 0.5) / abs(d) for d in (dx, dy) if d for k in range(abs(d))})
            for i in range(n1):
                for j in range(n1):
                    x, y, t, w = float(i), float(j), 0.0, {}
                    ok = True
                    for a, b in zip(br[:-1], br[1:]):
                        cut = self._shift(x, y, dx, dy, t - eps, a + eps) if a > 0 else None
                        if cut:
                            x, y, t = x + cut[1], y + cut[2], a + 2 * eps
                        mid = 0.5 * (a + b)
                        c = (round(x + mid * dx), round(y + mid * dy))
                        if not (0 <= x + mid * dx <= N and 0 <= y + mid * dy <= N):
                            ok = False
                            break
                        w[c] = w.get(c, 0.0) + b - a
                    ex, ey = round(x + dx), round(y + dy)
                    if not ok or not (0 <= ex <= N and 0 <= ey <= N):
                        continue
                    k = len(U)
                    U.append(i * n1 + j)
                    V.append(ex * n1 + ey)
                    ln = np.hypot(dx, dy) / N
                    for (p, q), f in w.items():
                        rows.append(k)
                        cols.append(p * n1 + q)
                        vals.append(f * ln)
        self.u, self.v = np.array(U), np.array(V)
        self.A = csr_matrix((vals, (rows, cols)), shape=(len(U), n1 * n1))  # edge -> cell lengths
        order = {}
        for k, (a, b) in enumerate(zip(U, V)):
            order.setdefault((a, b), k)
            order.setdefault((b, a), k)
        self.edge_id = order

    def distances(self, rho, pred=False):
        n = len(self.w)
        c = self.A @ rho
        # keep the shortest of parallel edges
        key = np.minimum(self.u, self.v) * n + np.maximum(self.u, self.v)
        o = np.lexsort((c, key))
        first = np.r_[True, key[o][1:] != key[o][:-1]]
        e = o[first]
        g = coo_matrix((c[e], (self.u[e], self.v[e])), shape=(n, n)).tocsr()
        out = dijkstra(g, directed=False, indices=self.rim, return_predecessors=pred)
        if pred:
            lo = np.minimum(self.u[e], self.v[e]) * n + np.maximum(self.u[e], self.v[e])
            s = np.argsort(lo)
            return out[0][:, self.rim], out[1], lo[s], e[s]
        return out[:, self.rim]


@njit(cache=True)
def ascend(ptr, idx, val, need, w, lam, rho, sweeps):
    """Dual coordinate ascent for min sum w rho^2 s.t. A rho >= need, rho = A^T lam / (2 w)."""
    for _ in range(sweeps):
        for r in range(len(need)):
            dot, nn = 0.0, 0.0
            for k in range(ptr[r], ptr[r + 1]):
                dot += val[k] * rho[idx[k]]
                nn += val[k] * val[k] / (2 * w[idx[k]])
            step = max(-lam[r], (need[r] - dot) / nn)
            if step != 0.0:
                lam[r] += step
                for k in range(ptr[r], ptr[r + 1]):
                    rho[idx[k]] += step * val[k] / (2 * w[idx[k]])


def optimise(S, rounds=60, sweeps=60, tol=2e-3):
    """Returns (lower bound, feasible area, rho) for the grid problem."""
    n, R = len(S.w), len(S.rim)
    rho = np.full(n, 1.0)
    rows, need, lam = None, np.zeros(0), np.zeros(0)
    best = (np.inf, None)
    lower = 0.0
    for _ in range(rounds):
        D, P, keys, eid = S.distances(rho, True)
        ratio = np.where(S.need > 0, S.need / np.maximum(D, 1e-12), 0)
        worst = ratio.max()
        feas = float((S.w * rho**2).sum() * worst**2)
        if feas < best[0]:
            best = (feas, rho * worst)
        if lam.size:
            dual = float(lam @ need - (S.w * rho**2).sum())  # rho = A^T lam / 2w
            lower = max(lower, dual)
            if best[0] - lower < tol:
                break
        # for each rim point, its most violated partners; one path each
        I, J = np.nonzero(np.triu(ratio > 1 + 1e-4))
        if I.size == 0 and lam.size:
            I, J = np.nonzero(np.triu(ratio > 1 + 1e-7))
        if I.size > 1500:
            o = np.argsort(-ratio[I, J])[:: max(1, I.size // 1500)][:1500]
            I, J = I[o], J[o]
        r_, c_, new = [], [], []
        for q, (i, j) in enumerate(zip(I, J)):
            b, ks = S.rim[j], []
            while b != S.rim[i]:
                a = P[i, b]
                ks.append(min(a, b) * n + max(a, b))
                b = a
            e = eid[np.searchsorted(keys, ks)]
            r_ += [q] * len(e)
            c_ += list(e)
            new.append(S.need[i, j])
        if new:
            M = csr_matrix((np.ones(len(r_)), (r_, c_)), shape=(len(new), S.A.shape[0])) @ S.A
            keep = lam > 0
            if rows is None:
                rows, need, lam = M, np.array(new), np.zeros(len(new))
            else:
                from scipy.sparse import vstack
                rows = vstack([rows[keep], M]).tocsr()
                need = np.r_[need[keep], new]
                lam = np.r_[lam[keep], np.zeros(len(new))]
        rho = np.asarray(rows.T @ lam).ravel() / (2 * S.w)
        ascend(rows.indptr, rows.indices, rows.data, need, S.w, lam, rho, sweeps)
        rho = np.asarray(rows.T @ lam).ravel() / (2 * S.w)  # drop the rounding drift; rho >= 0
    return lower, best[0], best[1]


def fits(N, slits):
    """Slits stay away from the rim and from each other."""
    used = np.zeros((N + 3, N + 3), bool)
    for kind, x, y, m, s, t in slits:
        ex, ey = (1, m + 1) if kind == "v" else (m + 1, 1)
        for a, b in ((x, y), (x + s, y + t)):
            if a < 1 or b < 1 or a + ex > N - 1 or b + ey > N - 1:
                return False
            box = (slice(a, a + ex + 1), slice(b, b + ey + 1))
            if used[box].any():
                return False
            used[box] = True
    return True


def random_slits(rng, N, g, short):
    """g slit pairs; ``short`` limits the length of the slits and of the jump between partners."""
    out = []
    for _ in range(20000):
        if len(out) == g:
            return out
        jump = rng.integers(-short, short + 1, 2)
        trial = ("vh"[rng.integers(2)], int(rng.integers(1, N)), int(rng.integers(1, N)),
                 int(rng.integers(1, short + 1)), int(jump[0]), int(jump[1]))
        if fits(N, out + [trial]):
            out.append(trial)
    return None


def search(task):
    """Random start, then a local search over the slits that tries to lower the area."""
    N, g, seed, steps = task
    rng = np.random.default_rng([g, seed])
    slits = random_slits(rng, N, g, int(rng.integers(2, N // 2)))
    if slits is None:
        return []
    lo, up, _ = optimise(Surface(N, slits), rounds=50, sweeps=20, tol=1e-2)
    log = [(lo, up, slits)]
    for _ in range(steps):
        k = int(rng.integers(g))
        kind, x, y, m, s, t = log[-1][2][k]
        d = rng.integers(-2, 3, 5)
        new = (kind, int(x + d[0]), int(y + d[1]), max(1, int(m + min(d[2], 1))), int(s + d[3]),
               int(t + d[4]))
        cand = log[-1][2][:k] + [new] + log[-1][2][k + 1:]
        if (new[4], new[5]) == (0, 0) or not fits(N, cand):
            continue
        lo2, up2, _ = optimise(Surface(N, cand), rounds=50, sweeps=20, tol=1e-2)
        if up2 < log[-1][1]:
            log.append((lo2, up2, cand))
    return [{"genus": g, "seed": seed, "lower": a, "area": b, "slits": [list(q) for q in c]}
            for a, b, c in (log if len(log) == 1 else (log[0], log[-1]))]


# surfaces for the figure, on a finer grid; the second one is a pinwheel
GRID = 60
SHOW = {
    1: [("v", 17, 20, 18, 24, 0)],
    4: [("v", 12, 10, 11, 11, 0), ("h", 38, 12, 11, 0, 11), ("v", 36, 38, 11, 11, 0),
        ("h", 10, 36, 11, 0, 11)],
    9: [("v", x, y, 7, 7, 0) if (x + y) // 18 % 2 == 0 else ("h", x, y, 7, 0, 7)
        for x in (8, 26, 44) for y in (8, 26, 44)],
}


def show(g):
    slits = SHOW[g]
    assert len(slits) == g and fits(GRID, slits)
    return g, optimise(Surface(GRID, slits), rounds=120, sweeps=60, tol=8e-3)


def main():
    RES.mkdir(parents=True, exist_ok=True)
    lo, base, rho = optimise(Surface(20))
    assert abs(base - 2) < 1e-6 and abs(rho - np.sqrt(2)).max() < 1e-3
    print(f"no handles: area {base:.6f}, attained by sqrt(2) times the Euclidean metric")
    tasks = [(16, g, seed, 12) for g in range(1, 7) for seed in range(14)]
    shown, fields = {}, {}
    with ProcessPoolExecutor(2) as pool:
        big = [pool.submit(show, g) for g in SHOW]
        rows = [r for part in pool.map(search, tasks, chunksize=2) for r in part]
        for f in big:
            g, (lo, up, rho) = f.result()
            assert 2 < lo <= up < lo + 0.02, (g, lo, up)
            shown[g] = {"lower": lo, "area": up, "slits": [list(q) for q in SHOW[g]]}
            fields[f"genus{g}"] = rho.reshape(GRID + 1, GRID + 1).astype(np.float32)
            print(f"figure, genus {g}: area between {lo:.4f} and {up:.4f}", flush=True)
    for g in range(1, 7):
        a = np.array([r["area"] for r in rows if r["genus"] == g])
        b = np.array([r["lower"] for r in rows if r["genus"] == g])
        print(f"genus {g}: {len(a)} optimised surfaces, areas {a.min():.3f} to {a.max():.3f}; "
              f"smallest lower bound {b.min():.3f}", flush=True)
    assert min(r["lower"] for r in rows) > 2
    np.savez_compressed(RES / "handle_metrics.npz", **fields)
    (RES / "handles.json").write_text(json.dumps(
        {"theorem": "area >= 2 for every genus", "no_handles": round(base, 9), "search_grid": 16,
         "surfaces": rows, "figure_grid": GRID, "figure": shown}) + "\n")


if __name__ == "__main__":
    main()
