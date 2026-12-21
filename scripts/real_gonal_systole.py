#!/usr/bin/env python3
"""Real-gonal conformal systole attack on Gromov's filling area conjecture (FAC).

Reduction (classical, see Bangert-Croke-Ivanov-Katz, GAFA 2005).  Glue the boundary of a
genus-g filling M of the length-2*pi circle to itself by the antipodal map: N = M/~ is
non-orientable and every orientation-REVERSING loop of N has length >= pi.  Its orientation
double cover X is a closed Riemann surface of genus 2g with a fixed-point-free
anti-conformal involution tau (an *ovalless real curve*), and
        disp_tau(X) := min_x d(x, tau x) >= pi,   Area(X) = 2 Area(M).
So FAC for genus-g fillings follows from the real systolic inequality
        Area(X) >= (4/pi) * disp_tau(X)^2          (equality: round S^2, antipodal map).
BCIK proved it on the hyperelliptic locus.  Every curve built here is NON-hyperelliptic for
genus >= 4: X is a simply branched 3-sheeted cover of CP^1 whose branch locus is antipodally
symmetric, and tau lifts the antipodal map A.

Complex systole.  For a fixed complex structure the best metric is a conformal-extremal-length
problem:  SR(X,tau) := inf_rho Area(rho)/disp_rho^2 = 1/EL(Gamma_tau), where Gamma_tau is
the family of paths x -> tau x.  We compute pi^2 * SR as the convex program
        minimise sum_x A_x rho_x^2   s.t.  every path x -> tau x has rho-length >= pi
on a triangulated X (sheets = copies of an antipodally symmetric icosphere glued along
cuts), by cutting planes (shortest paths: Dijkstra).  Relaxation optima are lower bounds,
rescaled iterates are upper bounds.  The same code on S^2 (degree 1) calibrates the mesh:
    R(X) = Opt(X) / Opt(S^2, same mesh);   R < 1 would be a counterexample signal.

Real-gonal Pu inequality (proved in the README): if f: X -> CP^1 has ODD degree d and
f o tau = A o f, every permutation of the d lifts of a path w -> -w has an odd cycle, so
disp_rho(X) <= L_sigma(path) for the push-forward sigma = sum of sheet densities, and Pu
gives Area(X) >= (4/pi) disp^2 / kappa,  kappa = Area(sigma)/Area(X) in [1, d].
"""
import argparse
import json
import math
import time

import numpy as np
from scipy.sparse import coo_matrix, csr_matrix
from scipy.sparse import vstack as _vstack
from scipy.sparse.csgraph import connected_components, dijkstra
from scipy.spatial import cKDTree
from numba import njit


def vstack_csr(a, b):
    return _vstack([a, b], format='csr')


PI = math.pi
TRANSP = {(0, 1): (1, 0, 2), (1, 2): (0, 2, 1), (0, 2): (2, 1, 0)}


@njit(cache=True)
def _hildreth(indptr, idx, val, aw, lam, x, sweeps, tol):
    m = len(indptr) - 1
    nrm = np.empty(m)
    for i in range(m):
        t = 0.0
        for k in range(indptr[i], indptr[i + 1]):
            t += val[k] * val[k] / (2 * aw[idx[k]])
        nrm[i] = t
    for sw in range(sweeps):
        worst = 0.0
        for i in range(m):
            t = 0.0
            for k in range(indptr[i], indptr[i + 1]):
                t += val[k] * x[idx[k]]
            sl = t - np.pi
            if -sl > worst:
                worst = -sl
            dl = -sl / nrm[i]
            if dl < -lam[i]:
                dl = -lam[i]
            if dl != 0.0:
                lam[i] += dl
                for k in range(indptr[i], indptr[i + 1]):
                    x[idx[k]] += dl * val[k] / (2 * aw[idx[k]])
        if worst < tol:
            break
    return sw


def qp_solve(aw, C, lam0=None):
    """Dual coordinate ascent (Hildreth) for min sum aw x^2 s.t. C x >= pi.
    lam stays >= 0, so the dual value is a rigorous lower bound at any stopping point."""
    C = C.tocsr()
    lam = np.zeros(C.shape[0]) if lam0 is None else lam0.astype(float).copy()
    x = (C.T @ lam) / (2 * aw)
    _hildreth(C.indptr, C.indices, C.data.astype(float), aw, lam, x, 1500, 3e-5)
    x = (C.T @ lam) / (2 * aw)
    dual = PI * lam.sum() - float(aw @ (x * x))
    return x, lam, dual


# ------------------------------------------------------------------ antipodal icosphere
def icosphere(level):
    t = (1 + 5 ** 0.5) / 2
    V = [(-1, t, 0), (1, t, 0), (-1, -t, 0), (1, -t, 0), (0, -1, t), (0, 1, t), (0, -1, -t),
         (0, 1, -t), (t, 0, -1), (t, 0, 1), (-t, 0, -1), (-t, 0, 1)]
    F = [(0, 11, 5), (0, 5, 1), (0, 1, 7), (0, 7, 10), (0, 10, 11), (1, 5, 9), (5, 11, 4),
         (11, 10, 2), (10, 7, 6), (7, 1, 8), (3, 9, 4), (3, 4, 2), (3, 2, 6), (3, 6, 8),
         (3, 8, 9), (4, 9, 5), (2, 4, 11), (6, 2, 10), (8, 6, 7), (9, 8, 1)]
    V = [np.array(v, float) / np.linalg.norm(v) for v in V]
    for _ in range(level):
        cache, F2 = {}, []

        def mid(a, b):
            k = (min(a, b), max(a, b))
            if k not in cache:
                m = V[a] + V[b]
                V.append(m / np.linalg.norm(m))
                cache[k] = len(V) - 1
            return cache[k]
        for a, b, c in F:
            ab, bc, ca = mid(a, b), mid(b, c), mid(c, a)
            F2 += [(a, ab, ca), (b, bc, ab), (c, ca, bc), (ab, bc, ca)]
        F = F2
    return np.array(V), np.array(F, dtype=np.int64)


class Mesh:
    def __init__(self, level):
        self.level = level
        V, F = icosphere(level)
        self.V, self.F = V, F
        nV = len(V)
        d, idx = cKDTree(V).query(-V)
        assert d.max() < 1e-9
        self.anti = idx
        eid, E, fe = {}, [], np.zeros((len(F), 3), np.int64)
        for fi, (a, b, c) in enumerate(F):
            for j, (u, v) in enumerate(((a, b), (b, c), (c, a))):
                k = (min(u, v), max(u, v))
                if k not in eid:
                    eid[k] = len(E)
                    E.append(k)
                fe[fi, j] = eid[k]
        self.eid, self.E, self.fe = eid, np.array(E), fe
        ef = [[] for _ in E]
        for fi in range(len(F)):
            for e in fe[fi]:
                ef[e].append(fi)
        self.ef = np.array(ef)
        self.fnb = [[(self.ef[e][0] if self.ef[e][1] == fi else self.ef[e][1]) for e in fe[fi]]
                    for fi in range(len(F))]
        fkey = {tuple(sorted(f)): i for i, f in enumerate(F)}
        self.fanti = np.array([fkey[tuple(sorted(idx[f]))] for f in F])
        a, b, c = V[F[:, 0]], V[F[:, 1]], V[F[:, 2]]
        num = np.abs(np.einsum('ij,ij->i', a, np.cross(b, c)))
        den = 1 + (a * b).sum(1) + (b * c).sum(1) + (c * a).sum(1)
        self.farea = 2 * np.arctan2(num, den)
        self.varea = np.zeros(nV)
        for j in range(3):
            np.add.at(self.varea, F[:, j], self.farea / 3)
        self.elen = np.arccos(np.clip((V[self.E[:, 0]] * V[self.E[:, 1]]).sum(1), -1, 1))
        self.fcen = (a + b + c) / np.linalg.norm(a + b + c, axis=1)[:, None]

    def arc(self, u, v):
        return float(np.arccos(np.clip(self.V[u] @ self.V[v], -1, 1)))

    def dual_bfs(self, src, dst, forbidden):
        prev = {src: -1}
        q = [src]
        for f in q:
            if f == dst:
                break
            for g in self.fnb[f]:
                if g not in prev and (g == dst or g not in forbidden):
                    prev[g] = f
                    q.append(g)
        if dst not in prev:
            return None
        path = [dst]
        while prev[path[-1]] != -1:
            path.append(prev[path[-1]])
        return path[::-1]

    def dual_dist(self, src):
        dist = {src: 0}
        q = [src]
        for f in q:
            for g in self.fnb[f]:
                if g not in dist:
                    dist[g] = dist[f] + 1
                    q.append(g)
        return dist


# ------------------------------------------------------------------ real branched covers
class Cover:
    """Degree-d cover of the icosphere, branched at face centres, with tau lifting -id."""

    def __init__(self, mesh, d, cuts, theta=None):
        self.mesh, self.d = mesh, d
        theta = tuple(range(d)) if theta is None else tuple(theta)
        self.theta = np.array(theta)
        ident = tuple(range(d))
        volt = {}
        used = set()
        self.cuts = []
        for path, t in cuts:
            tt = tuple(theta[t[theta[s]]] for s in range(d))  # theta t theta^{-1}
            for fpath, perm in ((path, t), ([mesh.fanti[f] for f in path], tt)):
                if used & set(fpath):
                    raise ValueError('cuts overlap')
                used |= set(fpath)
                self.cuts.append((list(map(int, fpath)), perm))
                for f, g in zip(fpath[:-1], fpath[1:]):
                    e = set(mesh.fe[f]) & set(mesh.fe[g])
                    (e,) = e
                    volt[int(e)] = perm
        self.volt = volt
        P = np.tile(np.arange(d), (len(mesh.E), 1))
        for e, p in volt.items():
            P[e] = p
        self.P = P
        nV = len(mesh.V)
        self.n = d * nV
        # graph edges (1-ring)
        U = (mesh.E[:, 0][:, None] * d + np.arange(d)[None, :]).ravel()
        W = (mesh.E[:, 1][:, None] * d + P).ravel()
        self.e1 = np.stack([U, W], 1)
        self.e1_len = np.repeat(mesh.elen, d)
        # faces of X and holonomy
        lifted, branch, ncyc = [], [], 0
        for fi, (a, b, c) in enumerate(mesh.F):
            pab, pbc, pca = (self.perm(a, b), self.perm(b, c), self.perm(c, a))
            hol = pca[pbc[pab]]
            seen = set()
            for s in range(d):
                if s in seen:
                    continue
                ncyc += 1
                x = s
                while x not in seen:
                    seen.add(x)
                    x = hol[x]
            if (hol != np.arange(d)).any():
                branch.append(fi)
                continue
            for s in range(d):
                lifted.append((a * d + s, b * d + pab[s], c * d + pbc[pab[s]]))
        self.Fx = np.array(lifted)
        self.branch = np.array(branch)
        chi = self.n - len(self.e1) + ncyc
        self.chi = chi
        self.genus = (2 - chi) // 2
        # tau on X vertices
        vv, ss = np.divmod(np.arange(self.n), d)
        self.tau = mesh.anti[vv] * d + self.theta[ss]
        assert (self.tau[self.tau] == np.arange(self.n)).all()
        G = coo_matrix((np.ones(len(self.e1)), (self.e1[:, 0], self.e1[:, 1])),
                       shape=(self.n, self.n)).tocsr()
        self.ncomp = connected_components(G, directed=False)[0]
        key = set(map(tuple, np.sort(self.e1, 1)))
        te = np.sort(self.tau[self.e1], 1)
        assert all(tuple(k) in key for k in te), 'tau is not a graph automorphism'
        self.varea = np.repeat(mesh.varea, d)

    def perm(self, u, v):
        return self.P[self.mesh.eid[(min(u, v), max(u, v))]]


def sample_cuts(mesh, m, rng, lmin, lmax, transp, tries=2000):
    """m cuts and their antipodal images, pairwise face-disjoint, branch faces well apart."""
    nF = len(mesh.F)
    for _ in range(tries):
        ends = []
        for j in range(m):
            p = int(rng.integers(nF))
            ring = [f for f, k in mesh.dual_dist(p).items() if lmin <= k <= lmax]
            ends.append((p, int(rng.choice(ring))))
        cuts = route(mesh, ends, transp)
        if cuts is not None:
            return cuts
    raise RuntimeError('could not place cuts')


# ------------------------------------------------------------------ conformal optimiser
class ConformalSystole:
    """min sum A rho^2 s.t. d_rho(x, tau x) >= pi, rho tau-invariant, rho per vertex."""

    def __init__(self, cov, flips=True):
        self.cov = cov
        n, tau = cov.n, cov.tau
        rep = np.minimum(np.arange(n), tau)
        uniq, orb = np.unique(rep, return_inverse=True)
        self.orb, self.reps, self.no = orb, uniq, len(uniq)
        self.aw = np.bincount(orb, weights=cov.varea, minlength=self.no)
        rows, cols, vals, ends = [], [], [], []
        k = 0
        for (x, y), L in zip(cov.e1, cov.e1_len):
            rows += [k, k]
            cols += [orb[x], orb[y]]
            vals += [L / 2, L / 2]
            ends.append((x, y))
            k += 1
        if flips:
            Fx = cov.Fx
            emap = {}
            for f in Fx:
                for j in range(3):
                    a, b, c = f[j], f[(j + 1) % 3], f[(j + 2) % 3]
                    emap.setdefault((min(a, b), max(a, b)), []).append(c)
            V, d = cov.mesh.V, cov.d
            for (a, b), opp in emap.items():
                if len(opp) != 2:
                    continue
                p, q = opp
                L = float(np.arccos(np.clip(V[p // d] @ V[q // d], -1, 1)))
                for z in (p, q, a, b):
                    rows.append(k)
                    cols.append(orb[z])
                    vals.append(L / 4)
                ends.append((p, q))
                k += 1
        self.W = coo_matrix((vals, (rows, cols)), shape=(k, self.no)).tocsr()
        self.ends = np.array(ends)
        self.ne = k
        ends2 = np.concatenate([self.ends, self.ends[:, ::-1]])
        eidx = np.concatenate([np.arange(k), np.arange(k)])
        self.EID = csr_matrix((eidx + 1, (ends2[:, 0], ends2[:, 1])), shape=(n, n))
        self.EID.sum_duplicates()
        self.src = self.reps  # one vertex per tau-orbit
        self.slack = 0.02  # also add near-tight paths, so the relaxation is bounded

    def graph(self, r):
        w = self.W @ r + 1e-12
        e = self.ends
        G = coo_matrix((np.concatenate([w, w]), (np.concatenate([e[:, 0], e[:, 1]]),
                                                 np.concatenate([e[:, 1], e[:, 0]]))),
                       shape=(self.cov.n, self.cov.n)).tocsr()
        G.sum_duplicates()  # parallel edges: keep min is not possible here; they are rare
        return G

    def displacements(self, r, block=384, want_paths=0, limit=None):
        """d(x, tau x) for orbit reps; optionally the want_paths most violated paths."""
        G = self.graph_min(r)
        tau = self.cov.tau
        disp = np.empty(self.no)
        cand = []
        for s in range(0, self.no, block):
            S = self.src[s:s + block]
            D, Pr = dijkstra(G, indices=S, return_predecessors=True,
                             limit=np.inf if limit is None else limit)
            dt = D[np.arange(len(S)), tau[S]]
            disp[s:s + block] = dt
            if want_paths:
                for i in np.argsort(dt)[:want_paths]:
                    if dt[i] < PI * (1 + self.slack):
                        v = [tau[S[i]]]
                        while v[-1] != S[i]:
                            v.append(Pr[i, v[-1]])
                        cand.append((dt[i], S[i], v[::-1]))
            del D, Pr
        cand.sort(key=lambda c: c[0])
        return disp, cand[:want_paths]

    def graph_min(self, r):
        # parallel edges (1-ring edge vs flip edge between same pair) -> keep the minimum
        w = self.W @ r + 1e-12
        e = self.ends
        a = np.concatenate([e[:, 0], e[:, 1]])
        b = np.concatenate([e[:, 1], e[:, 0]])
        ww = np.concatenate([w, w])
        order = np.lexsort((ww, b, a))
        a, b, ww = a[order], b[order], ww[order]
        keep = np.ones(len(a), bool)
        keep[1:] = (a[1:] != a[:-1]) | (b[1:] != b[:-1])
        self._minpairs = (a[keep], b[keep])
        return csr_matrix((ww[keep], (a[keep], b[keep])), shape=(self.cov.n, self.cov.n))

    def path_row(self, verts, w):
        eids = []
        for u, v in zip(verts[:-1], verts[1:]):
            # choose the cheapest parallel edge between u and v
            cands = self._pair_edges(u, v)
            eids.append(cands[np.argmin(w[cands])])
        row = np.asarray(self.W[eids].sum(0)).ravel()
        return row, verts

    def _pair_edges(self, u, v):
        if not hasattr(self, '_pe'):
            pe = {}
            for k, (a, b) in enumerate(self.ends):
                pe.setdefault((min(a, b), max(a, b)), []).append(k)
            self._pe = {k: np.array(v) for k, v in pe.items()}
        return self._pe[(min(u, v), max(u, v))]

    def area(self, r):
        return float(self.aw @ (r * r))

    def solve(self, iters=80, per_iter=250, gap=3e-3, log=None, r0=None):
        r = np.ones(self.no) if r0 is None else r0.copy()
        rows, paths, seen, C = [], [], set(), None
        hist = []
        best_ub, best_r = np.inf, None
        t0 = time.time()
        lam = None
        for it in range(iters):
            disp, cand = self.displacements(r, want_paths=per_iter, limit=2 * PI)
            dmin = float(disp.min())
            ub = self.area(r) * (PI / min(dmin, 2 * PI)) ** 2
            if ub < best_ub:
                best_ub, best_r = ub, r * PI / min(dmin, 2 * PI)
            lb = hist[-1]['lb'] if hist else 0.0
            hist.append(dict(it=it, lb=lb, ub=best_ub, disp=dmin, ncons=len(rows),
                             t=time.time() - t0))
            if log:
                log(f'  it {it:3d} lb {lb:.5f} ub {best_ub:.5f} disp {dmin:.4f} '
                    f'cons {len(rows)} t {time.time() - t0:.0f}s')
            if lb > 0 and (best_ub - lb) / best_ub < gap:
                break
            if not cand:
                break
            w = self.W @ r
            nnew = 0
            for _, s, verts in cand:
                key = tuple(verts)
                if key in seen:
                    continue
                seen.add(key)
                row, verts = self.path_row(verts, w)
                rows.append(row)
                paths.append(verts)
                nnew += 1
            if nnew == 0:
                break
            C = csr_matrix(np.array(rows[-nnew:])) if C is None else \
                vstack_csr(C, csr_matrix(np.array(rows[-nnew:])))
            lam0 = None if lam is None else np.concatenate([lam, np.zeros(C.shape[0] - len(lam))])
            r, lam, val = qp_solve(self.aw, C, lam0)
            # drop inactive cuts: the active set has at most #vars rows, keeps the KKT small
            keep = np.where(lam > 1e-7 * lam.max())[0]
            if len(keep) < C.shape[0]:
                C = C[keep]
                lam = lam[keep]
                rows = [rows[i] for i in keep]
                paths = [paths[i] for i in keep]
            hist[-1]['lb'] = val
            hist[-1]['lb'] = max(hist[-1]['lb'], lb)
        disp, _ = self.displacements(best_r, limit=2 * PI)
        return dict(lb=hist[-1]['lb'], ub=best_ub, r=best_r, hist=hist, lam=lam,
                    paths=paths, disp=disp)


# ------------------------------------------------------------------ analysis helpers
def sheet_stats(cov, cs, r):
    d, nV = cov.d, len(cov.mesh.V)
    rho = r[cs.orb].reshape(nV, d)
    A = cov.mesh.varea
    sig = rho.sum(1)
    area_x = float((A[:, None] * rho ** 2).sum())
    area_s = float((A * sig ** 2).sum())
    shares = (A[:, None] * rho ** 2).sum(0) / area_x
    return dict(kappa=area_s / area_x, sheet_share=shares.tolist(), area_x=area_x,
                area_sigma=area_s)


def run_case(mesh, d, cuts, theta, log, iters, per_iter, gap, flips=True, keep=False):
    cov = Cover(mesh, d, cuts, theta)
    cs = ConformalSystole(cov, flips=flips)
    log(f' genus {cov.genus} comps {cov.ncomp} branch {len(cov.branch)} n {cov.n} '
        f'vars {cs.no} edges {cs.ne}')
    res = cs.solve(iters=iters, per_iter=per_iter, gap=gap, log=log)
    st = sheet_stats(cov, cs, res['r'])
    out = dict(genus=int(cov.genus), ncomp=int(cov.ncomp), d=d, lb=res['lb'], ub=res['ub'],
               iters=len(res['hist']), hist=res['hist'], **st)
    if keep:
        out['_cov'], out['_cs'], out['_res'] = cov, cs, res
    return out


def objarr(xs):
    a = np.empty(len(xs), dtype=object)
    for i, x in enumerate(xs):
        a[i] = np.asarray(x)
    return a


def route(mesh, ends, tr, sep=2.5):
    """Face-disjoint dual-path cuts for ends and their antipodes; None if impossible."""
    allb = [f for pq in ends for f in pq]
    allb += [int(mesh.fanti[f]) for f in allb]
    if len(set(allb)) < len(allb):
        return None
    cen = mesh.fcen[allb]
    dd = np.arccos(np.clip(cen @ cen.T, -1, 1)) + 10 * np.eye(len(allb))
    for i in range(0, len(allb), 2):
        dd[i, i + 1] = dd[i + 1, i] = 10  # a cut's own two branch points may be close
    if dd.min() < sep * mesh.elen.mean():
        return None
    forb, cuts = set(allb), []
    for (a, b), t in zip(ends, tr):
        path = mesh.dual_bfs(a, b, forb - {a, b})
        if path is None:
            return None
        ap_ = {int(mesh.fanti[f]) for f in path}
        if ap_ & set(path):
            return None
        forb |= set(path) | ap_
        cuts.append((path, TRANSP[t]))
    return cuts


def save_npz(path, mesh, cov, cs, res, meta):
    lam = res['lam'] if res['lam'] is not None else np.zeros(0)
    act = np.where(lam > 1e-6 * max(lam.max(), 1e-30))[0] if len(lam) else []
    pv = [np.array(res['paths'][i]) for i in act]
    np.savez_compressed(
        path, V=mesh.V, F=mesh.F, anti=mesh.anti, varea=mesh.varea, d=cov.d,
        rho=res['r'][cs.orb].reshape(len(mesh.V), cov.d), disp=res['disp'],
        reps=cs.reps, tau=cov.tau, branch=cov.branch, fcen=mesh.fcen,
        cut_faces=objarr([c[0] for c in cov.cuts]),
        cut_perm=np.array([c[1] for c in cov.cuts]), lam=lam[act] if len(lam) else lam,
        paths=objarr(pv), meta=json.dumps(meta), allow_pickle=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--level', type=int, default=3)
    ap.add_argument('--mode', default='sweep',
                    choices=['calib', 'sweep', 'degen', 'adversary', 'refine'])
    ap.add_argument('--samples', type=int, default=12)
    ap.add_argument('--iters', type=int, default=80)
    ap.add_argument('--per-iter', type=int, default=200)
    ap.add_argument('--gap', type=float, default=3e-3)
    ap.add_argument('--seed', type=int, default=0)
    ap.add_argument('--out', default='results/real_gonal_systole')
    ap.add_argument('--families', default='g2,g2tw,g4,g4tw,g6,g6tw')
    ap.add_argument('--steps', type=int, default=30)
    ap.add_argument('--case', default='')
    args = ap.parse_args()
    import os
    os.makedirs(args.out, exist_ok=True)
    logf = open(f'{args.out}/run_{args.mode}_L{args.level}.log', 'a')

    def log(s):
        print(s, flush=True)
        logf.write(s + '\n')
        logf.flush()

    mesh = Mesh(args.level)
    log(f'== mode {args.mode} level {args.level} V {len(mesh.V)} F {len(mesh.F)} '
        f'{time.ctime()}')
    kw = dict(iters=args.iters, per_iter=args.per_iter, gap=args.gap)

    # calibration: S^2 with antipodal map, degree 1 (Pu: continuum optimum 4 pi)
    calib_path = f'{args.out}/calib_L{args.level}.json'
    if os.path.exists(calib_path) and args.mode != 'calib':
        calib = json.load(open(calib_path))
    else:
        log('-- calibration S^2 (degree 1)')
        c = run_case(mesh, 1, [], None, log, keep=True, **kw)
        calib = dict(lb=c['lb'], ub=c['ub'], level=args.level)
        json.dump(calib, open(calib_path, 'w'), indent=1)
        save_npz(f'{args.out}/sphere_L{args.level}.npz', mesh, c['_cov'], c['_cs'], c['_res'],
                 dict(family='sphere', level=args.level))
        log(f'   S^2: [{c["lb"]:.5f}, {c["ub"]:.5f}]  / 4pi = {c["ub"] / (4 * PI):.4f}')
    if args.mode == 'calib':
        return
    cal = calib['ub']

    fams = {'g2': (2, ((0, 1), (1, 2)), None),
            'g4': (3, ((0, 1), (1, 2), (0, 2)), None),
            'g4tw': (3, ((0, 1), (1, 2), (0, 1)), (0, 2, 1)),
            'g6': (4, ((0, 1), (1, 2), (0, 2), (0, 1)), None),
            'g2tw': (2, ((0, 1), (1, 2)), (0, 2, 1)),
            'g6tw': (4, ((0, 1), (1, 2), (0, 1), (1, 2)), (0, 2, 1))}
    rng = np.random.default_rng(args.seed)
    jl = open(f'{args.out}/{args.mode}_L{args.level}.jsonl', 'a')

    def record(tag, fam, cuts, theta, extra, keep_npz=False):
        log(f'-- {tag}')
        t0 = time.time()
        o = run_case(mesh, 3, cuts, theta, log, keep=keep_npz, **kw)
        o['R_ub'] = o['ub'] / cal
        o['R_lb'] = o['lb'] / calib['ub']
        o['R_lb_safe'] = o['lb'] / calib['ub']
        log(f'   genus {o["genus"]} Opt in [{o["lb"]:.4f},{o["ub"]:.4f}] '
            f'R = {o["R_ub"]:.4f} kappa {o["kappa"]:.3f} shares '
            f'{np.round(o["sheet_share"], 3).tolist()} ({time.time() - t0:.0f}s)')
        rec = dict(tag=tag, family=fam, level=args.level,
                   cuts=[(list(map(int, p)), list(t)) for p, t in cuts],
                   theta=None if theta is None else list(theta), **extra,
                   **{k: v for k, v in o.items() if not k.startswith('_')})
        jl.write(json.dumps(rec) + '\n')
        jl.flush()
        if keep_npz:
            save_npz(f'{args.out}/{tag}_L{args.level}.npz', mesh, o['_cov'], o['_cs'],
                     o['_res'], dict(rec, hist=None))
        return rec

    if args.mode == 'sweep':
        for fam in args.families.split(','):
            m, tr, th = fams[fam]
            for s in range(args.samples):
                lmin, lmax = [(1, 3), (3, 7), (6, 12)][s % 3]
                cuts = sample_cuts(mesh, m, rng, lmin, lmax, tr)
                clen = float(np.mean([len(p) for p, _ in cuts]))
                record(f'{fam}_s{s:02d}', fam, cuts, th, dict(cut_len=clen, seed=args.seed),
                       keep_npz=(s < 3))
    elif args.mode == 'degen':
        # fixed anchors; the other branch point of each cut slides away along a fixed direction
        fam = args.families.split(',')[0]
        m, tr, th = fams[fam]
        base = sample_cuts(mesh, m, rng, 1, 1, tr)
        anchors = [p[0] for p, _ in base]
        dirs = [np.cross(mesh.fcen[a], rng.normal(size=3)) for a in anchors]
        for L in range(1, args.steps + 1):
            ends = []
            for a, u in zip(anchors, dirs):
                ring = [f for f, k in mesh.dual_dist(a).items() if k == L]
                ends.append((a, max(ring, key=lambda f: mesh.fcen[f] @ u)))
            cuts = route(mesh, ends, tr)
            if cuts is None:
                log(f'   L={L}: no placement')
                continue
            record(f'{fam}_degen_L{L:02d}', fam, cuts, th,
                   dict(cut_len=float(np.mean([len(p) for p, _ in cuts])), step=L),
                   keep_npz=(L in (1, args.steps // 2, args.steps)))
    elif args.mode == 'adversary':
        fam = args.families.split(',')[0]
        m, tr, th = fams[fam]
        cuts = sample_cuts(mesh, m, rng, 3, 7, tr)
        cur = record(f'{fam}_adv_000', fam, cuts, th, dict(step=0))
        for step in range(1, args.steps + 1):
            ends = [(c[0][0], c[0][-1]) for c in cur['cuts']]
            j = int(rng.integers(m))
            k = int(rng.integers(2))
            ring = [f for f, dd in mesh.dual_dist(ends[j][k]).items() if 1 <= dd <= 3]
            e = list(ends[j])
            e[k] = int(rng.choice(ring))
            ends[j] = tuple(e)
            newc = route(mesh, ends, tr)
            if newc is None:
                continue
            rec = record(f'{fam}_adv_{step:03d}', fam, newc, th, dict(step=step))
            if rec['genus'] == cur['genus'] and rec['R_ub'] < cur['R_ub']:
                cur = rec
                log(f'   accepted: R -> {cur["R_ub"]:.4f}')
        json.dump(cur, open(f'{args.out}/adversary_best_{fam}_L{args.level}.json', 'w'))
    elif args.mode == 'refine':
        rec = json.loads(args.case)
        cuts_src = rec['cuts']
        # map cut face paths from the coarse level by nearest face centres + re-route
        cm = Mesh(rec['level'])
        tree = cKDTree(mesh.fcen)
        ends = [(int(tree.query(cm.fcen[p[0]])[1]), int(tree.query(cm.fcen[p[-1]])[1]))
                for p, _ in cuts_src]
        m, tr, th = fams[rec['family']]
        newc = route(mesh, ends, tr, sep=0)
        record(rec['tag'] + f'_ref', rec['family'], newc, th, dict(src_level=rec['level']),
               keep_npz=True)


if __name__ == '__main__':
    main()
