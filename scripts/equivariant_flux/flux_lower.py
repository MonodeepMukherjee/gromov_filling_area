"""Lower bounds: the largest flux of a closed 2-form with comass <= 1, for any n.

omega = d alpha with alpha a Whitney 1-form, i.e. one number per edge, on the J1 triangulation of
the cube (grid with N cells a side, N even).  omega is constant on every simplex and closed
automatically.  alpha is taken invariant under the rotations s -> s + pi/n of the rim and
anti-invariant under reflections; averaging shows that this loses nothing.  Comass is imposed by
cutting planes; the result is divided by the certified comass.
"""
import argparse
import json
import os
import time
from itertools import permutations

import highspy
import numpy as np
from scipy.sparse import csr_matrix, vstack

from flux_core import comass, sdp_comass, pairs, rim_w, w_to_g, PI

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../results/equivariant_flux")


def grid(N, kind):
    t = np.linspace(-1, 1, N + 1)
    return np.sin(PI / 2 * t) if kind == "graded" else t


def group(n):
    """Signed permutations (perm, sign, orientation of the rim): (g v)_i = sign_i v_perm_i."""
    rot = (np.r_[1:n, 0], np.r_[np.ones(n - 1, int), -1])
    ref = (np.arange(n)[::-1].copy(), np.ones(n, int))
    out, p, s = [], np.arange(n), np.ones(n, int)
    for _ in range(2 * n):
        for q, t, o in ((p, s, 1), (ref[0][p], ref[1][p] * s, -1)):
            out.append((q, t, o))
        p, s = rot[0][p], rot[1][p] * s
    return out


class Complex:
    def __init__(self, n, N, kind="uniform"):
        assert N % 2 == 0
        self.n, self.N, self.x = n, N, grid(N, kind)
        self.G = group(n)
        self.pow = (N + 1) ** np.arange(n)
        self.edge_id, self.next = {}, 0
        cells = np.stack(np.meshgrid(*[np.arange(N)] * n, indexing="ij"), -1).reshape(-1, n)
        start = cells + cells % 2          # the corner of each cube with even coordinates
        step = 1 - 2 * (cells % 2)
        S = []
        for p in permutations(range(n)):
            v = np.repeat(start[:, None], n + 1, 1)
            for k, a in enumerate(p):
                v[:, k + 1:, a] += step[:, None, a]
            S.append(v)
        S = np.concatenate(S)
        # keep one simplex per orbit
        code = np.sort(S @ self.pow, 1)
        best = code.copy()
        for q, t, _ in self.G:
            c = np.sort(self.act(S, q, t) @ self.pow, 1)
            d = c - best
            k = (d != 0).argmax(1)
            less = d[np.arange(len(d)), k] < 0
            best[less] = c[less]
        self.cells = len(S)
        self.S = S[(code == best).all(1)]
        _, u = np.unique(np.sort(self.S @ self.pow, 1), axis=0, return_index=True)
        self.S = self.S[u]
        self._edges()

    def act(self, v, q, t):
        return self.N // 2 + t * (v[..., q] - self.N // 2)

    def edge(self, a, b):
        """Orbit number and sign of the oriented edges a -> b (0 if forced to vanish)."""
        keys, sg = [], []
        M = (self.N + 1) ** self.n
        for q, t, o in self.G:
            c, d = self.act(a, q, t) @ self.pow, self.act(b, q, t) @ self.pow
            keys.append(np.minimum(c, d) * M + np.maximum(c, d))
            sg.append(o * np.where(c < d, 1, -1))
        keys, sg = np.array(keys), np.array(sg)
        m = keys.min(0)
        hit = keys == m
        up, dn = (hit & (sg > 0)).any(0), (hit & (sg < 0)).any(0)
        return m, np.where(up & dn, 0, np.where(up, 1, -1))

    def _edges(self):
        n, S, x = self.n, self.S, self.x
        i, j = np.triu_indices(n + 1, 1)
        key, sg = self.edge(S[:, i].reshape(-1, n), S[:, j].reshape(-1, n))
        self.keys, inv = np.unique(key, return_inverse=True)
        self.nv = len(self.keys)
        R = len(S)
        E, sg = inv.reshape(R, -1), sg.reshape(R, -1)
        pos = {(a, b): k for k, (a, b) in enumerate(zip(i, j))}
        # omega(e_a, e_b) for the edge vectors e_a = v_a - v_0 is twice the circulation of alpha
        P = [(a, b) for a in range(1, n + 1) for b in range(a + 1, n + 1)]
        V = w_to_g(x[S])
        self.V = V
        A = V[:, 1:] - V[:, :1]
        I, J = pairs(n)
        # rows: (e_a ^ e_b)_{ij};  solve  W b = 2 circ
        W = np.stack([A[:, a - 1][:, I] * A[:, b - 1][:, J] - A[:, a - 1][:, J] * A[:, b - 1][:, I]
                      for a, b in P], 1)
        Wi = np.linalg.inv(W)
        rows, cols, vals = [], [], []
        m = len(I)
        for k, (a, b) in enumerate(P):
            for e, s in ((pos[0, a], 1), (pos[a, b], 1), (pos[0, b], -1)):
                rows.append((np.arange(R)[:, None] * m + np.arange(m)).ravel())
                cols.append(np.repeat(E[:, e], m))
                vals.append((2 * s * sg[:, e, None] * Wi[:, :, k]).ravel())
        self.B = csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                            (R * m, self.nv))
        self.B.sum_duplicates()
        # rim integral
        q = np.zeros(self.nv)
        c = np.rint((rim_w(n, PI * np.arange(2 * n + 1) / n) + 1) / 2 * self.N).astype(int)
        for a, b in zip(c[:-1], c[1:]):
            d = np.sign(b - a)
            path = np.array([a + k * d for k in range(self.N + 1)])
            k, s = self.edge(path[:-1], path[1:])
            np.add.at(q, np.searchsorted(self.keys, k), s)
        self.q = q


def solve(n, N, kind="uniform", rounds=40, tol=3e-5, log=True, seconds=1e9):
    t0 = time.time()
    C = Complex(n, N, kind)
    R, (I, J) = len(C.S), pairs(n)
    m = len(I)
    rng = np.random.default_rng(1)

    def rows(r, th):
        return cut(r, np.sin(th[:, J] - th[:, I]))

    def cut(r, s):
        P = csr_matrix((s.ravel(), (np.repeat(np.arange(len(r)), m),
                                    (r[:, None] * m + np.arange(m)).ravel())), (len(r), R * m))
        return (P @ C.B).tocsr()
    if log:
        print(f"n={n} N={N} {kind}: {C.cells} simplices, {R} orbits, {C.nv} unknowns", flush=True)
    k0 = 8 * m
    base = rows(np.repeat(np.arange(R), k0), rng.uniform(0, 2 * PI, (R * k0, n)))
    extra = base[:0]
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm")
    h.setOptionValue("run_crossover", "off")
    best, idle = None, np.zeros(0, int)
    for it in range(rounds):
        A = vstack([base, extra]).tocsr()
        lp = highspy.HighsLp()
        lp.num_col_, lp.num_row_ = C.nv, A.shape[0]
        lp.col_cost_ = -C.q
        lp.col_lower_, lp.col_upper_ = np.full(C.nv, -10.), np.full(C.nv, 10.)
        lp.row_lower_, lp.row_upper_ = np.full(A.shape[0], -1e30), np.ones(A.shape[0])
        lp.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
        lp.a_matrix_.start_, lp.a_matrix_.index_, lp.a_matrix_.value_ = A.indptr, A.indices, A.data
        h.passModel(lp)
        h.run()
        x = np.array(h.getSolution().col_value)
        b = (C.B @ x).reshape(R, m)
        c, th, up = comass(b, n, 12, 30, it)
        val = C.q @ x
        # where the cheap certificate is loose, solve the semidefinite programme
        loose = np.flatnonzero(up > max(1 + tol, c.max())) if c.max() < 1.01 else []
        sd = [sdp_comass(b[i], n) for i in loose]
        for i, (u, _) in zip(loose, sd):
            up[i] = min(up[i], u)
        if best is None or val / up.max() > best["value"]:
            best = dict(value=val / up.max(), x=x / up.max(), b=b / up.max(), relaxed=val)
        if log and it % 5 == 0:
            print(f"  {it:2d} relaxed {val:.6f} comass {c.max():.6f} sdp {up.max():.6f} "
                  f"certified {val / up.max():.6f}  {time.time() - t0:.0f}s", flush=True)
        if up.max() < 1 + tol or time.time() - t0 > seconds:
            break
        k = np.flatnonzero(c > 1 + tol / 3)
        deep = [(i, z) for i, (u, z) in zip(loose, sd) if u > 1 + tol / 3]
        new = [rows(k, th[k])]
        for _ in range(2):
            new.append(rows(k, th[k] + .1 * .6**it * rng.normal(size=(len(k), n))))
        if deep:
            new.append(cut(np.array([i for i, _ in deep]), np.array([z for _, z in deep])))
        act = np.array(h.getSolution().row_value)[base.shape[0]:] > .9
        idle = np.where(act, 0, idle + 1)
        act = idle < 15
        idle = np.r_[idle[act], np.zeros(3 * len(k) + len(deep), int)]
        extra = vstack([extra[act]] + new).tocsr()
    best.update(relaxed=min(best["relaxed"], val), n=n, N=N, kind=kind, cells=C.cells, orbits=R,
                unknowns=C.nv, seconds=time.time() - t0, C=C)
    return best


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int)
    ap.add_argument("N", type=int, nargs="+")
    ap.add_argument("--kind", default="graded")
    ap.add_argument("--seconds", type=float, default=1500)
    ap.add_argument("--save", action="store_true")
    a = ap.parse_args()
    for N in a.N:
        r = solve(a.n, N, a.kind, seconds=a.seconds)
        C = r.pop("C")
        x, b = r.pop("x"), r.pop("b")
        print(r, flush=True)
        if a.save:
            f = os.path.join(OUT, f"lower_n{a.n}_N{N}_{a.kind}")
            json.dump(r, open(f + ".json", "w"), indent=1)
            np.savez_compressed(f + ".npz", x=x.astype(np.float64))
