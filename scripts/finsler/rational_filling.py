"""Rational filling numbers f_Q(n) of the cycle C_{2n}, with exact certificates.

``f_Q(n)`` is the least total weight of a nonnegative rational combination of oriented squares of
the bipartite hull of C_{2n} whose boundary is the cycle. It bounds from below the number of
squares of every oriented even square-celled filling, of any genus; the round hemisphere gives
``n (n - 1) / 2``. Cossarini (arXiv:2009.02415, section 14.1) asked for the first values below that.

The linear program is solved on orbits of the dihedral group by cutting planes. Both optimal
solutions are then rounded to rationals and checked in exact integer arithmetic:

* primal: weights w_c >= 0 on squares c with boundary exactly the cycle  =>  f_Q(n) <= sum w_c;
* dual: an antisymmetric edge function with flux <= 1 through every square  =>  f_Q(n) >= flux.

The two values agree exactly for n <= 9. From n = 10 on the dual is rounded and rescaled, which
leaves a gap below 1e-6.

    python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/finsler/rational_filling.py 2 9

writes ``results/finsler/rational_filling_n<n>.json``.
"""

from __future__ import annotations

import json
import sys
import time
from fractions import Fraction
from math import lcm
from pathlib import Path

import highspy
import numba as nb
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hull import Hull, neighbours, orbit_reps  # noqa: E402

OUT = Path(__file__).resolve().parents[2] / "results" / "finsler"


@nb.njit(cache=True)
def separate(R, ptr, adj, val, thr, N):
    """Largest oscillation of alpha(u,m) + alpha(m,v) over common neighbours m, and all violators.

    The oscillation is the largest flux through a square with diagonal (u, v)."""
    hi = np.zeros(N, val.dtype)
    lo = np.zeros(N, val.dtype)
    am = np.zeros(N, np.int64)
    an = np.zeros(N, np.int64)
    stamp = np.full(N, -1, np.int64)
    touched = np.empty(N, np.int64)
    best = val[0] * 0
    out = []
    for ui in range(len(R)):
        u, nt = R[ui], 0
        for t in range(ptr[u], ptr[u + 1]):
            m, a = adj[t], val[t]
            for w in range(ptr[m], ptr[m + 1]):
                v = adj[w]
                if v == u:
                    continue
                q = a + val[w]
                if stamp[v] != ui:
                    stamp[v], touched[nt] = ui, v
                    nt += 1
                    hi[v] = lo[v] = q
                    am[v] = an[v] = m
                elif q > hi[v]:
                    hi[v], am[v] = q, m
                elif q < lo[v]:
                    lo[v], an[v] = q, m
        for i in range(nt):
            v = touched[i]
            o = hi[v] - lo[v]
            best = max(best, o)
            if o > thr:
                out.append((o, np.int64(u), am[v], np.int64(v), an[v]))
    return best, out


class FillingLP:
    def __init__(self, n):
        self.n, self.H = n, Hull(n)
        self.ptr, self.adj = neighbours(n)
        self.R = orbit_reps(n)
        self.src = np.repeat(np.arange(1 << n), np.diff(self.ptr))
        o, s = zip(*(self.H.var(int(u), int(v)) for u, v in zip(self.src, self.adj)))
        self.o, self.s = np.array(o), np.array(s)
        self.ob = np.zeros(self.H.k, np.int64)
        B = self.H.cycle()
        for a, b in zip(B, B[1:] + B[:1]):
            i, sg = self.H.var(a, b)
            self.ob[i] += sg

    def directed(self, x):
        return np.where(self.o >= 0, self.s * x[self.o], 0).astype(x.dtype)

    def row(self, cyc):
        d = {}
        for a, b in zip(cyc, cyc[1:] + cyc[:1]):
            i, sg = self.H.var(a, b)
            if i >= 0:
                d[i] = d.get(i, 0) + sg
        return tuple(sorted((i, w) for i, w in d.items() if w))

    def solve(self, add=4000, tol=1e-9, maxit=200):
        k, n = self.H.k, self.n
        h = highspy.Highs()
        h.setOptionValue("output_flag", False)
        h.addVars(k, np.full(k, -2.0 * n), np.full(k, 2.0 * n))
        h.changeColsCost(k, np.arange(k, dtype=np.int32), -self.ob.astype(float))
        rows, x = {}, np.sign(self.ob).astype(float)
        for it in range(maxit):
            best, out = separate(self.R, self.ptr, self.adj, self.directed(x), 1 + tol, 1 << n)
            if best <= 1 + tol and it:
                break
            out.sort(key=lambda r: -r[0])
            new = 0
            for _, u, m, v, m2 in out:
                cyc = [int(u), int(m), int(v), int(m2)]
                key = self.row(cyc)
                if not key or key in rows:
                    continue
                rows[key] = cyc
                h.addRow(-highspy.kHighsInf, 1.0, len(key), np.array([i for i, _ in key], np.int32),
                         np.array([float(w) for _, w in key]))
                new += 1
                if new >= add:
                    break
            if not new:
                break
            h.run()
            x = np.array(h.getSolution().col_value)
        w = -np.array(h.getSolution().row_dual)
        return x, w, list(rows.items())

    def exact(self, x, w, rows):
        """Round both optimal solutions to rationals; return them only if they check exactly."""
        xq = wq = None
        for D in (12, 60, 420, 5000, 50000, 10**6):
            if xq is None:
                q = [Fraction(float(t)).limit_denominator(D) for t in x]
                den = lcm(*(f.denominator for f in q))
                if den < 2**40:
                    xi = np.array([int(f * den) for f in q], np.int64)
                    best, _ = separate(self.R, self.ptr, self.adj, self.directed(xi), 2**60,
                                       1 << self.n)
                    if best <= den:
                        xq = q
            if wq is None:
                sup = [(Fraction(float(t)).limit_denominator(D), r) for t, r in zip(w, rows)
                       if t > 1e-9]
                tot = [Fraction(0)] * self.H.k
                for t, (key, _) in sup:
                    for i, c in key:
                        tot[i] += t * c
                if all(a == int(b) for a, b in zip(tot, self.ob)) and all(t > 0 for t, _ in sup):
                    wq = [(t, cyc) for t, (_, cyc) in sup]
        if xq is None:  # no small denominators: round, and divide by the exact largest flux
            xi = np.round(x * 2**32).astype(np.int64)
            top = int(separate(self.R, self.ptr, self.adj, self.directed(xi), 2**60,
                               1 << self.n)[0])
            xq = [Fraction(int(v), top) for v in xi]
        return xq, wq


def main():
    lo, hi = int(sys.argv[1]), int(sys.argv[-1])
    OUT.mkdir(parents=True, exist_ok=True)
    for n in range(lo, hi + 1):
        t0 = time.time()
        lp = FillingLP(n)
        x, w, rows = lp.solve()
        xq, wq = lp.exact(x, w, rows)
        val = float(lp.ob @ x)
        lower = None if xq is None else sum(int(o) * f for o, f in zip(lp.ob, xq))
        upper = None if wq is None else sum(t for t, _ in wq)
        rec = {
            "n": n, "conjectured": n * (n - 1) // 2, "lp_value": val,
            "exact_lower": None if lower is None else str(lower),
            "exact_upper": None if upper is None else str(upper),
            "dual": None if xq is None else [[*lp.H.rep[i], str(f)] for i, f in enumerate(xq) if f],
            "primal": None if wq is None else [[str(t), *cyc] for t, cyc in wq],
        }
        (OUT / f"rational_filling_n{n}.json").write_text(json.dumps(rec, separators=(",", ":")))
        print(f"n={n:2d}  LP {val:.9f}  exact lower {lower}  exact upper {upper}  "
              f"n(n-1)/2 = {n*(n-1)//2}  ratio {2*val/(n*(n-1)):.6f}  orbits {lp.H.k}  "
              f"{time.time()-t0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
