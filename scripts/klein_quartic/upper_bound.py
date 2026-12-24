"""Near-optimal metrics in the conformal class, and their audited cost.

Unknown: a piecewise linear ratio field psi >= 0 (metric = psi x hyperbolic metric) with the
symmetry of the 14-gon.  Minimise the area subject to length(path) >= arc(endpoints) for all
boundary-to-boundary paths.  Paths enter as cuts: shortest paths of a trial metric that violate or
nearly violate the condition.  The trial metric is a mix of the best admissible metric so far and
the minimiser for the cuts collected so far, which keeps the iteration stable.

The final metric is audited on a finer path graph with all sources of a full wedge, scaled until
no boundary pair has a shortcut, and only that audited cost is reported.

    python3 upper_bound.py K R [seconds]
"""
import sys
import time

import numba as nb
import numpy as np

from geodesics import Geodesics, _dijkstra, _functional
from lower_bound import lower_bound
from mesh import Mesh
from surface import PI


@nb.njit(cache=True)
def _ascent(h, d, mu, sweeps, tol):
    """Maximise d.mu - mu.h.mu/2 over mu >= 0 by coordinate ascent (warm start)."""
    n, g = len(d), d.copy()
    for i in range(n):
        if mu[i] > 0:
            for j in range(n):
                g[j] -= mu[i] * h[i, j]
    for _ in range(sweeps):
        change = 0.
        for i in range(n):
            new = max(0., mu[i] + g[i] / h[i, i])
            e = new - mu[i]
            if e != 0:
                mu[i] = new
                change = max(change, abs(e) * h[i, i])
                for j in range(n):
                    g[j] -= e * h[i, j]
        if change < tol:
            break


class CuttingPlanes:
    """basis: optional (nodes x p) matrix restricting psi = basis @ c (e.g. radial functions)."""

    def __init__(self, mesh, m=5, basis=None):
        self.mesh, self.geo = mesh, Geodesics(mesh, m)
        mass = np.zeros(mesh.nv)
        for i in range(3):
            np.add.at(mass, mesh.tri[:, i], 14 * self.geo.areas / 3)
        self.mass, self.basis = mass, basis
        size = mesh.nv if basis is None else basis.shape[1]
        self.inv = None if basis is None else np.linalg.inv(basis.T @ (mass[:, None] * basis))
        self.rows, self.d, self.mu = np.zeros((0, size)), np.zeros(0), np.zeros(0)
        self.h, self.turn = np.zeros((0, 0)), 0

    def area(self, psi):
        """Lumped, slightly larger than the exact area; the audit uses the exact one."""
        return (self.mass * psi ** 2).sum() / 2 / PI

    def scan(self, psi, per_source=6, tol=1e-3):
        """Add cuts from shortest paths of psi; return min length/arc over the sources tried."""
        mesh, geo = self.mesh, self.geo
        wt, lam, rows, arcs = geo.weights(psi[mesh.tri]), 9., [], []
        for s in range(self.turn % 2, mesh.nr + 1, 2):
            dist, prev, code = _dijkstra(geo.loc, geo.inc, geo.ptr, wt, mesh.nt,
                                         int(mesh.rim[s]), geo.n, 3.8)
            arc = mesh.arc(s)
            arc[s] = 1
            q = dist[mesh.rim] / arc
            q[s] = 9
            lam = min(lam, q.min())
            low = np.flatnonzero((q <= np.roll(q, 1)) & (q <= np.roll(q, -1)) & (q < 1 + tol))
            pick = list(low[np.argsort(q[low])][:per_source])
            bad = np.flatnonzero(q < 1 - tol / 2)
            pick += list(bad[::max(1, len(bad) // per_source)])
            for y in set(pick):
                row = np.zeros(mesh.nv)
                _functional(prev, code, mesh.rim[y], geo.loc.shape[1], geo.len, geo.bar, mesh.tri,
                            row)
                rows.append(row)
                arcs.append(arc[y])
        self.turn += 1
        if rows:
            self._append(np.array(rows), np.array(arcs))
        return lam

    def _append(self, r, d):
        if self.basis is None:
            pre = r / self.mass
        else:
            r = r @ self.basis
            pre = r @ self.inv
        n, x = len(self.d), self.rows @ pre.T
        h = np.empty((n + len(d),) * 2)
        h[:n, :n], h[:n, n:], h[n:, :n], h[n:, n:] = self.h, x, x.T, r @ pre.T
        self.h, self.rows = h, np.r_[self.rows, r]
        self.d, self.mu = np.r_[self.d, d], np.r_[self.mu, np.zeros(len(d))]

    def solve(self, sweeps=400, tol=1e-7):
        """Minimiser for the current cuts, and its area (a lower bound on this mesh)."""
        _ascent(self.h, self.d, self.mu, sweeps, tol)
        c = self.rows.T @ self.mu
        psi = c / self.mass if self.basis is None else self.basis @ (self.inv @ c)
        val = 2 * (self.d @ self.mu) - self.mu @ (self.h @ self.mu)
        return psi, val / 2 / PI

    def prune(self, psi, slack=.01):
        lens = self.rows @ (psi if self.basis is None else
                            np.linalg.lstsq(self.basis, psi, rcond=None)[0])
        k = (self.mu > 0) | (lens < self.d * (1 + slack))
        self.rows, self.d, self.mu, self.h = self.rows[k], self.d[k], self.mu[k], self.h[k][:, k]

    def run(self, psi, seconds=60, mix=.8, gap=3e-3, verbose=False):
        """Returns the best admissible metric found (before the audit) and its cost."""
        t0 = time.time()
        lam = min(self.scan(psi, 20, .03), self.scan(psi, 20, .03))
        good, best, low = psi / lam, self.area(psi) / lam ** 2, 0.
        last = (9., 9.)
        while time.time() - t0 < seconds:
            new, val = self.solve()
            low = max(low, val)
            trial = mix * good + (1 - mix) * new
            last = (last[1], self.scan(trial))
            lam = min(last) if min(last) < 1 else last[1]
            cost = self.area(trial) / lam ** 2
            if cost < best:
                good, best = trial / lam, cost
            if verbose:
                print(f"  cuts {len(self.d)} model {low:.5f} best {best:.5f}", flush=True)
            if best < low * (1 + gap):
                break
            if len(self.d) > 2500:
                self.prune(new)
        return good, best


def dual_start(mesh, phi, layers=3):
    """Ratio field from the density of the lower-bound certificate, averaged along the rim."""
    from geodesics import hyperbolic_areas
    ah = hyperbolic_areas(mesh.w, mesh.tri)
    val, mass = np.zeros(mesh.nv), np.zeros(mesh.nv)
    for i in range(3):
        np.add.at(val, mesh.tri[:, i], ah * phi * np.sqrt(mesh.area / ah))
        np.add.at(mass, mesh.tri[:, i], ah)
    psi, nr = val / mass, mesh.nr
    for j in range(layers + 1):
        i = np.arange(j * (nr + 1), (j + 1) * (nr + 1))
        psi[i] = (psi[i].sum() - .5 * (psi[i[0]] + psi[i[-1]])) / nr
    return psi


def audit(mesh, psi, m=10):
    """Exact area over lambda^2, all sources of a wedge, finer path graph: (cost, lambda)."""
    geo = Geodesics(mesh, m)
    field = psi[mesh.tri]
    lam = geo.worst(geo.weights(field), lim=4.)
    return geo.area(field) / (2 * PI * lam ** 2), lam


def upper_bound(k, r, seconds=60, n=12, verbose=False, marking=0.):
    mesh = Mesh(k, r, n, 1, n // 2, marking=marking)
    phi = lower_bound(mesh, 300)[2]
    psi, _ = CuttingPlanes(mesh, 5).run(dual_start(mesh, phi), seconds, verbose=verbose)
    cost, lam = audit(mesh, psi)
    return mesh, psi / lam, cost


if __name__ == "__main__":
    k, r = int(sys.argv[1]), float(sys.argv[2])
    sec = float(sys.argv[3]) if len(sys.argv) > 3 else 60
    print("audited cost", upper_bound(k, r, sec, verbose=True)[2])
