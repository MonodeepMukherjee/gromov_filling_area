#!/usr/bin/env python3
"""Sunada-isospectral fillings of the circle: spectra, boundary distances, area ratios.

Construction. ``G = PSL(3,2)`` acts on the 7 points and the 7 lines of the Fano plane; the two
actions are almost conjugate and not conjugate. Take a disk ``D`` with boundary length
``2 pi / 7`` and ``k = genus + 3`` interior branch vertices whose monodromies are involutions
(cycle type ``1^3 2^2``) with product a 7-cycle. The degree-7 covers ``M1`` (points) and ``M2``
(lines) have one boundary circle of length ``2 pi`` and genus ``k - 3``.

Metric model. ``D`` is a triangulation with edge lengths (flat triangles) times an optional
conformal factor ``rho^2`` with ``rho`` linear on each triangle. Midpoint subdivision and Steiner
points leave this metric unchanged, so refinement converges to one fixed surface.

Everything about ``M1`` and ``M2`` (matrices, factorizations, distances) is computed separately
for each cover; no agreement is imposed. Reported distances are lengths of actual paths, so they
are UPPER bounds: ``delta`` is overestimated and ``Area / (2 pi delta^2)`` underestimated.

Stages (each checkpointed under ``--ckpt``):

    M="python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/isospectral_attack.py"
    $M families --workers 2 [--coarse]     # spectra + distances of the Sunada pairs
    $M refs                                # hemisphere, disk, Zoll, Gordon-Webb-Wolpert
    $M heat                                # 250 eigenvalues for two showcase pairs
    $M limit --heights 1 2 3 4 5           # hemisphere limit
    $M adversary --workers 2               # min Area/(2 pi delta^2) over lifted conformal factors
    $M advfine                             # re-evaluate the optimized metrics with m = 16
        (used: --heights 2 [--optm 2]; --heights 3 --rings 16; --heights 2 --sub 1 --optm 2)
    $M families --kinds adversarial --genus 1 2 3     # spectra of the optimized metrics
    $M assemble [--final]                          # writes results/isospectral_*
"""

from __future__ import annotations

import os

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
           "VECLIB_MAXIMUM_THREADS"):
    os.environ.setdefault(_v, "1")

import argparse
import itertools
import json
import pickle
import tempfile
import time
from dataclasses import dataclass, field, replace
from pathlib import Path

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla
from scipy.linalg import eigh
from scipy.sparse.csgraph import connected_components, dijkstra
from scipy.spatial import Delaunay

ROOT = Path(__file__).resolve().parent.parent
RES = ROOT / "results"
SHEETS = 7
ELL = 2 * np.pi / SHEETS
NEIG = 50
HEMI_COLLAR = 1.6          # flat collar height, >= pi/2
SHOWCASE = ("g1_thin", "g2_collar")
NHEAT = 250


# ---------------------------------------------------------------- group theory (exact)

def fano_group():
    """The 168 elements of GL(3, F2) as pairs (action on points, action on lines)."""
    vecs = [v for v in itertools.product((0, 1), repeat=3) if any(v)]
    ix = {v: i for i, v in enumerate(vecs)}
    out = []
    for m in itertools.product(vecs, repeat=3):
        a = np.array(m)
        if round(np.linalg.det(a)) % 2 == 0:
            continue
        inv = np.rint(np.linalg.inv(a) * np.linalg.det(a)).astype(int) % 2
        pts = tuple(ix[tuple(((a @ v) % 2).tolist())] for v in vecs)
        lin = tuple(ix[tuple(((inv.T @ v) % 2).tolist())] for v in vecs)
        out.append((pts, lin))
    assert len(set(out)) == 168
    return out


def cycle_type(p):
    seen, typ = set(), []
    for i in range(len(p)):
        n = 0
        while i not in seen:
            seen.add(i)
            i = p[i]
            n += 1
        if n:
            typ.append(n)
    return tuple(sorted(typ))


def compose(ps):
    """Product as 'apply ps[0] first'."""
    cur = tuple(range(SHEETS))
    for p in ps:
        cur = tuple(p[c] for c in cur)
    return cur


def canon(ps):
    """Canonical form of a transitive tuple under simultaneous conjugation (None if not trans.)."""
    best = None
    for s in range(SHEETS):
        lab, q = {s: 0}, [s]
        for x in q:
            for p in ps:
                if p[x] not in lab:
                    lab[p[x]] = len(lab)
                    q.append(p[x])
        if len(lab) < SHEETS:
            return None
        r = tuple(tuple(lab[p[x]] for x in q) for p in ps)
        best = r if best is None or r < best else best
    return best


def sunada_tuple(k, rng):
    """Random involution k-tuple of PSL(3,2): (points perms, lines perms), inequivalent covers."""
    invs = [g for g in fano_group() if cycle_type(g[0]) == (1, 1, 1, 2, 2)]
    assert len(invs) == 21
    while True:
        t = [invs[i] for i in rng.integers(0, 21, k)]
        a, b = [g[0] for g in t], [g[1] for g in t]
        if cycle_type(compose(a)) != (7,) or canon(a) is None:
            continue
        assert cycle_type(compose(b)) == (7,)
        if canon(a) != canon(b):
            return a, b


def control_tuple(k, a, rng):
    """Same branch data (1^3 2^2, product a 7-cycle) but NOT Gassmann-equivalent to ``a``.

    Certified by a word in the generators whose cycle types differ in the two covers.
    """
    while True:
        c = []
        for _ in range(k):
            q = [int(v) for v in rng.permutation(SHEETS)]
            p = list(range(SHEETS))
            p[q[0]], p[q[1]], p[q[2]], p[q[3]] = q[1], q[0], q[3], q[2]
            c.append(tuple(p))
        if cycle_type(compose(c)) != (7,) or canon(c) is None:
            continue
        for n in range(2, 5):
            for w in itertools.product(range(k), repeat=n):
                ta = cycle_type(compose([a[i] for i in w]))
                tc = cycle_type(compose([c[i] for i in w]))
                if ta != tc:
                    return c, {"word": list(w), "cycle_type_M1": ta, "cycle_type_control": tc}


# ---------------------------------------------------------------- base surfaces

@dataclass
class Base:
    """Triangulated base. ``elen[t, e]`` is the length of the edge opposite corner ``e``;
    ``cross[t, e]`` is the index of the monodromy generator on that side (-1: none)."""
    xy: np.ndarray
    tri: np.ndarray
    elen: np.ndarray
    rho: np.ndarray
    cross: np.ndarray
    bdry: np.ndarray                      # boundary vertices in cyclic order
    branch: list = field(default_factory=list)
    seam: np.ndarray | None = None
    info: dict = field(default_factory=dict)


def tri_area(e):
    a, b, c = np.sort(e, axis=1).T[::-1]
    return 0.25 * np.sqrt((a + (b + c)) * (c - (a - b)) * (c + (a - b)) * (a + (b - c)))


def corner_angles(e):
    out = np.empty_like(e)
    for i in range(3):
        a, b, c = e[:, i], e[:, (i + 1) % 3], e[:, (i + 2) % 3]
        out[:, i] = np.arccos(np.clip((b * b + c * c - a * a) / (2 * b * c), -1, 1))
    return out


def edge_table(tri):
    """Edges (sorted pairs) and the edge id of each side."""
    side = np.stack([tri[:, [1, 2]], tri[:, [2, 0]], tri[:, [0, 1]]], axis=1)
    key = np.sort(side, axis=2).reshape(-1, 2)
    edges, eid = np.unique(key, axis=0, return_inverse=True)
    return edges, eid.reshape(-1, 3)


def make_core(rng, k, nb, amp, scale=1.0):
    """Planar disk with ``nb`` equal boundary edges (perimeter ELL), ``k`` branch vertices and
    disjoint edge-path slits to the boundary; interior edges scaled by random vertex factors."""
    ell = ELL / nb
    rad = ell / (2 * np.sin(np.pi / nb))
    ang = 2 * np.pi * np.arange(nb) / nb
    pts = list(rad * np.c_[np.cos(ang), np.sin(ang)])
    off = rng.uniform(0, 2 * np.pi)
    for i in range(k):
        t = off + 2 * np.pi * (i + rng.uniform(-0.2, 0.2)) / k
        r = rad * rng.uniform(0.42, 0.62)
        pts.append(np.array([r * np.cos(t), r * np.sin(t)]))
    for sep in (0.8, 0.62):
        for _ in range(2000):
            r, t = rad * np.sqrt(rng.uniform(0, 0.9)), rng.uniform(0, 2 * np.pi)
            p = np.array([r * np.cos(t), r * np.sin(t)])
            if np.min(np.linalg.norm(np.array(pts) - p, axis=1)) > sep * ell:
                pts.append(p)
    xy = np.array(pts)
    tri = Delaunay(xy).simplices
    d1, d2 = xy[tri[:, 1]] - xy[tri[:, 0]], xy[tri[:, 2]] - xy[tri[:, 0]]
    det = d1[:, 0] * d2[:, 1] - d1[:, 1] * d2[:, 0]
    tri = np.where((det < 0)[:, None], tri[:, ::-1], tri)
    nv = len(xy)
    edges, eid = edge_table(tri)
    onb = edges[np.bincount(eid.ravel()) == 1]
    if len(onb) != nb or onb.max() >= nb:
        return None
    # disjoint slits: branch vertex -> boundary, shortest edge paths avoiding used vertices
    exy = np.linalg.norm(xy[edges[:, 0]] - xy[edges[:, 1]], axis=1)
    used = np.zeros(nv, bool)
    used[nb:nb + k] = True
    slits = []
    for i in range(k):
        b = nb + i
        ok = ~used
        ok[b] = True
        u, v = np.r_[edges[:, 0], edges[:, 1]], np.r_[edges[:, 1], edges[:, 0]]
        keep = ok[u] & ok[v] & (u >= nb)               # boundary vertices are end points only
        w = sp.csr_matrix((np.r_[exy, exy][keep], (u[keep], v[keep])), shape=(nv, nv))
        d, pred = dijkstra(w, indices=b, return_predecessors=True)
        end = int(np.argmin(d[:nb]))
        if not np.isfinite(d[end]):
            return None
        path = [end]
        while path[-1] != b:
            path.append(int(pred[path[-1]]))
        used[path] = True
        slits.append(path)
    slits.sort(key=lambda s: s[0])
    index = {tuple(e): j for j, e in enumerate(edges.tolist())}
    gen = -np.ones(len(edges), int)
    for g, s in enumerate(slits):
        for u, v in zip(s[:-1], s[1:]):
            gen[index[(min(u, v), max(u, v))]] = g
    f = np.zeros(nv)
    f[nb:] = amp * rng.uniform(-1, 1, nv - nb)
    elen = (exy * np.exp(0.5 * (f[edges[:, 0]] + f[edges[:, 1]])))[eid]
    s = np.sort(elen, axis=1)
    if np.any(s[:, 2] > 0.97 * (s[:, 0] + s[:, 1])):
        return None
    return Base(xy, tri, elen * scale, np.ones(nv), gen[eid], np.arange(nb),
                [s[-1] for s in slits], None, {"slits": slits})


def add_collar(core, height, rings):
    """Attach the flat cylinder S^1(ELL) x [0, height]; the old boundary becomes the seam."""
    nb, nv0 = len(core.bdry), len(core.xy)
    ell, dt = ELL / nb, height / rings
    rad = np.linalg.norm(core.xy[0])
    xy, tri, elen, cross = [core.xy], [core.tri], [core.elen], [core.cross]
    gen_at = {s[0]: g for g, s in enumerate(core.info["slits"])}
    ring = [np.arange(nb)]
    dg = np.hypot(ell, dt)
    ang = np.arctan2(core.xy[:nb, 1], core.xy[:nb, 0])
    for j in range(1, rings + 1):
        r = rad * (1 + 0.9 * j / rings)
        xy.append(r * np.c_[np.cos(ang), np.sin(ang)])
        ring.append(nv0 + (j - 1) * nb + np.arange(nb))
        a, b = ring[-2], ring[-1]
        for i in range(nb):
            i2 = (i + 1) % nb
            gi, gi2 = gen_at.get(i, -1), gen_at.get(i2, -1)
            # vertical edges carry the slit; the diagonal b[i]-a[i2] does not
            tri.append(np.array([[a[i], b[i], a[i2]], [b[i], b[i2], a[i2]]]))
            elen.append(np.array([[dg, ell, dt], [dt, dg, ell]]))
            cross.append(np.array([[-1, -1, gi], [gi2, -1, -1]]))
    xy = np.concatenate(xy)
    depth = np.zeros(len(xy))
    depth[:nv0] = height
    slits = [list(s) for s in core.info["slits"]]
    for j in range(1, rings + 1):
        depth[ring[j]] = height * (1 - j / rings)
        slits = [[int(ring[j][core.info["slits"][g][0]])] + s for g, s in enumerate(slits)]
    info = dict(core.info, depth=depth, height=height, rings=rings, slits=slits)
    return Base(xy, np.concatenate(tri), np.concatenate(elen), np.ones(len(xy)),
                np.concatenate(cross), ring[-1], core.branch, np.arange(nb), info)


def subdivide(b):
    """Midpoint subdivision; child 4t+j contains corner j of t as its corner j."""
    nv = len(b.xy)
    edges, eid = edge_table(b.tri)
    t, m, e, c = b.tri, nv + eid, b.elen / 2, b.cross
    n = -np.ones(len(t), int)
    ch = np.stack([np.c_[t[:, 0], m[:, 2], m[:, 1]], np.c_[m[:, 2], t[:, 1], m[:, 0]],
                   np.c_[m[:, 1], m[:, 0], t[:, 2]], m], axis=1).reshape(-1, 3)
    cc = np.stack([np.c_[n, c[:, 1], c[:, 2]], np.c_[c[:, 0], n, c[:, 2]],
                   np.c_[c[:, 0], c[:, 1], n], np.c_[n, n, n]], axis=1).reshape(-1, 3)
    index = {tuple(x): i for i, x in enumerate(edges.tolist())}
    bd = []
    for u, v in zip(b.bdry.tolist(), np.roll(b.bdry, -1).tolist()):
        bd += [u, nv + index[(min(u, v), max(u, v))]]

    def avg(f):
        return np.concatenate([f, 0.5 * (f[edges[:, 0]] + f[edges[:, 1]])])

    return Base(avg(b.xy), ch, np.repeat(e, 4, axis=0), avg(b.rho), cc, np.array(bd),
                b.branch, None, b.info)


def refine(b, levels):
    for _ in range(levels):
        b = subdivide(b)
    return b


def area_matrix(b):
    """Quadratic form of the area of one sheet in the vertex values of rho."""
    loc = (np.ones((3, 3)) + np.eye(3)) / 12
    i, j = np.repeat(b.tri, 3, axis=1).ravel(), np.tile(b.tri, (1, 3)).ravel()
    return sp.csr_matrix(((tri_area(b.elen)[:, None, None] * loc).ravel(), (i, j)),
                         shape=(len(b.xy),) * 2)


# ---------------------------------------------------------------- covers

@dataclass
class Cover:
    base: Base
    n: int
    cv: np.ndarray            # (T, n, 3) cover vertex of each corner
    ce: np.ndarray            # (T, n, 3) cover edge of each side
    nv: int
    ne: int
    bv: np.ndarray            # boundary vertices in cyclic order
    vbase: np.ndarray         # base vertex under each cover vertex
    check: dict


def lift(b, perms, n=SHEETS):
    """Lift the base triangulation to n sheets and verify that the result is a surface."""
    nt = len(b.tri)
    edges, eid = edge_table(b.tri)
    order = np.argsort(eid.ravel(), kind="stable")
    cnt = np.bincount(eid.ravel())
    assert cnt.max() == 2
    start = np.concatenate([[0], np.cumsum(cnt)[:-1]])
    own = order[start]                                        # owner side of each edge
    two = np.flatnonzero(cnt == 2)
    oth = order[start[two] + 1]
    P = np.array([list(range(n))] + [list(p) for p in perms])
    assert all(np.array_equal(p[p], np.arange(n)) for p in P)  # involutions: no side convention
    sheet = np.arange(n)
    ces = np.empty((nt * 3, n), int)
    ces[own] = np.arange(len(edges))[:, None] * n + sheet
    assert np.array_equal(b.cross.ravel()[own[two]], b.cross.ravel()[oth])
    cross = P[b.cross.ravel()[own[two]] + 1]                  # sheet on the other side
    ces[oth[:, None], cross] = two[:, None] * n + sheet
    ce = ces.reshape(nt, 3, n).transpose(0, 2, 1)
    # vertices: glue corners along interior edges
    I, J = [], []
    t1, e1, t2, e2 = own[two] // 3, own[two] % 3, oth // 3, oth % 3
    for q in (1, 2):
        v = b.tri[t1, (e1 + q) % 3]
        c2 = np.where(b.tri[t2, (e2 + 1) % 3] == v, (e2 + 1) % 3, (e2 + 2) % 3)
        assert np.array_equal(b.tri[t2, c2], v)
        for s in range(n):
            I.append((t1 * n + s) * 3 + (e1 + q) % 3)
            J.append((t2 * n + cross[:, s]) * 3 + c2)
    I, J = np.concatenate(I), np.concatenate(J)
    nv, lab = connected_components(sp.coo_matrix((np.ones(len(I)), (I, J)),
                                                 shape=(nt * n * 3,) * 2), directed=False)
    cv = lab.reshape(nt, n, 3)
    ne = len(edges) * n
    vbase = np.empty(nv, int)
    vbase[cv.ravel()] = np.repeat(b.tri[:, None, :], n, axis=1).ravel()
    # boundary circles
    side_cnt = np.bincount(ce.ravel(), minlength=ne)
    assert side_cnt.min() >= 1 and side_cnt.max() <= 2
    bt, bs, be = np.nonzero(side_cnt[ce] == 1)
    a, z = cv[bt, bs, (be + 1) % 3], cv[bt, bs, (be + 2) % 3]
    bdeg = np.bincount(np.r_[a, z], minlength=nv)
    assert set(np.unique(bdeg).tolist()) <= {0, 2}
    ccw = dict(zip(b.bdry.tolist(), np.roll(b.bdry, -1).tolist()))
    nxt = {}
    for u, v in zip(a.tolist(), z.tolist()):
        if ccw[int(vbase[u])] != int(vbase[v]):
            u, v = v, u
        assert ccw[int(vbase[u])] == int(vbase[v]) and u not in nxt
        nxt[u] = v
    loops, seen = [], set()
    for s in nxt:
        if s in seen:
            continue
        loop, cur = [s], nxt[s]
        while cur != s:
            loop.append(cur)
            cur = nxt[cur]
        seen |= set(loop)
        loops.append(loop)
    loop = np.array(loops[0])
    loop = np.roll(loop, -np.flatnonzero(vbase[loop] == b.bdry[0])[0])
    x = cv.reshape(-1, 3)
    ncomp = connected_components(sp.coo_matrix(
        (np.ones(2 * len(x)), (np.r_[x[:, 0], x[:, 1]], np.r_[x[:, 1], x[:, 2]])),
        shape=(nv, nv)), directed=False)[0]
    # A corner class is connected by construction; its link is a circle (resp. an arc) exactly
    # when #edge-ends - #corners is 0 (resp. 1).
    ncor = np.bincount(cv.ravel(), minlength=nv)
    first = np.unique(ce.ravel(), return_index=True)[1]
    ft, fs, fe = np.unravel_index(first, ce.shape)
    nsid = (np.bincount(cv[ft, fs, (fe + 1) % 3], minlength=nv)
            + np.bincount(cv[ft, fs, (fe + 2) % 3], minlength=nv))
    chi = int(nv - ne + nt * n)
    check = {"euler_char": chi, "boundary_components": len(loops), "connected": ncomp == 1,
             "manifold": bool(np.array_equal(nsid - ncor, (bdeg > 0).astype(int))),
             "genus": (2 - len(loops) - chi) // 2}
    return Cover(b, n, cv, ce, nv, ne, loop, vbase, check)


# ---------------------------------------------------------------- finite elements

_QP = np.array([[0.445948490915965, 0.445948490915965, 0.10810301816807],
                [0.445948490915965, 0.10810301816807, 0.445948490915965],
                [0.10810301816807, 0.445948490915965, 0.445948490915965],
                [0.091576213509771, 0.091576213509771, 0.816847572980459],
                [0.091576213509771, 0.816847572980459, 0.091576213509771],
                [0.816847572980459, 0.091576213509771, 0.091576213509771]])
_QW = np.array([0.223381589678011] * 3 + [0.109951743655322] * 3)


def assemble_matrices(c):
    """Cotangent stiffness (independent of rho) and rho^2-weighted consistent mass."""
    b = c.base
    area, cot = tri_area(b.elen), 1 / np.tan(corner_angles(b.elen))
    K = np.zeros((len(area), 3, 3))
    for i in range(3):
        j, k = (i + 1) % 3, (i + 2) % 3
        K[:, j, k] = K[:, k, j] = -cot[:, i] / 2
        K[:, i, i] = (cot[:, j] + cot[:, k]) / 2
    r2 = (b.rho[b.tri] @ _QP.T) ** 2
    M = np.einsum("t,tq,q,qi,qj->tij", area, r2, _QW, _QP, _QP)
    idx = c.cv.reshape(-1, 3)
    i, j = np.repeat(idx, 3, axis=1).ravel(), np.tile(idx, (1, 3)).ravel()
    return [sp.csc_matrix((np.repeat(E[:, None], c.n, axis=1).ravel(), (i, j)),
                          shape=(c.nv, c.nv)) for E in (K, M)]


def boundary_lengths(c):
    """Metric length of each boundary edge (loop order)."""
    b = c.base
    edges, eid = edge_table(b.tri)
    L = np.zeros(len(edges))
    L[eid.ravel()] = b.elen.ravel()
    index = {tuple(e): i for i, e in enumerate(edges.tolist())}
    u, v = c.vbase[c.bv], c.vbase[np.roll(c.bv, -1)]
    ids = [index[(min(x, y), max(x, y))] for x, y in zip(u.tolist(), v.tolist())]
    return L[ids] * 0.5 * (b.rho[u] + b.rho[v])


def dn_spectrum(c, seed, neig, vectors=0, which=("dirichlet", "neumann")):
    rng = np.random.default_rng(seed)
    K, M = assemble_matrices(c)
    out, vec = {"area_fem": float(M.sum())}, {}
    if "neumann" in which:
        w, v = spla.eigsh(K, k=neig, M=M, sigma=-4.0 / out["area_fem"], tol=0,
                          v0=rng.standard_normal(c.nv))
        o = np.argsort(w)
        out["neumann"], vec["neumann"] = w[o], v[:, o[:vectors]].copy()
    isb = np.zeros(c.nv, bool)
    isb[c.bv] = True
    ii = np.flatnonzero(~isb)
    Kii = K[ii][:, ii]
    w, v = spla.eigsh(Kii, k=neig, M=M[ii][:, ii], sigma=0.0, tol=0,
                      v0=rng.standard_normal(len(ii)))
    o = np.argsort(w)
    full = np.zeros((c.nv, vectors))
    full[ii] = v[:, o[:vectors]]
    out["dirichlet"], vec["dirichlet"] = w[o], full
    return out, vec, K, ii, Kii


def spectra(c, seed, neig=NEIG, vectors=0):
    """First ``neig`` Dirichlet, Neumann and Steklov eigenvalues of one cover."""
    out, vec, K, ii, Kii = dn_spectrum(c, seed, neig, vectors)
    bb = c.bv
    Kib, lu = K[ii][:, bb].tocsc(), spla.splu(Kii.tocsc())
    S = K[bb][:, bb].toarray()
    for a in range(0, len(bb), 64):                    # column blocks: bounded memory
        S[:, a:a + 64] -= Kib.T @ lu.solve(Kib[:, a:a + 64].toarray())
    le, nb = boundary_lengths(c), len(bb)
    B = np.zeros((nb, nb))
    q = np.arange(nb)
    r = (q + 1) % nb
    for i, j, f in ((q, q, 3), (r, r, 3), (q, r, 6), (r, q, 6)):
        np.add.at(B, (i, j), le / f)
    w, v = eigh(0.5 * (S + S.T), B, subset_by_index=[0, neig - 1])
    out["steklov"] = w
    full = np.zeros((c.nv, vectors))
    full[bb] = v[:, :vectors]
    full[ii] = -lu.solve(Kib @ v[:, :max(vectors, 1)])[:, :vectors]
    vec["steklov"] = full
    return out, vec


def rel_gap(a, b, skip):
    a, b = np.asarray(a)[skip:], np.asarray(b)[skip:]
    return float(np.max(np.abs(a - b) / np.maximum(np.abs(a), np.abs(b))))


def spectral_gaps(s1, s2):
    return {"dirichlet": rel_gap(s1["dirichlet"], s2["dirichlet"], 0),
            "neumann": rel_gap(s1["neumann"], s2["neumann"], 1),
            "steklov": rel_gap(s1["steklov"], s2["steklov"], 1)}


def heat_area(dir_, neu, area):
    """Area estimates (a0 coefficient) from finitely many eigenvalues.

    Z_N + Z_D = 2 Area/(4 pi t) + const + O(sqrt t): the boundary-length terms cancel. The constant
    is removed by using two times (c1, c2)/lambda_max. The omitted eigenvalues bias the result by
    about -exp(-c1) c2/(c2 - c1): -1.8% for (5, 8), -0.1% for (8, 12), -0.01% for (10, 15). Later
    times cost more of the O(sqrt t) term, so the spread over windows shows the uncertainty."""
    dir_, neu = np.asarray(dir_), np.asarray(neu)
    lam = min(dir_[-1], neu[-1])

    def f(t):
        return 2 * np.pi * t * (np.exp(-t * dir_).sum() + np.exp(-t * neu).sum())

    win = []
    for c1, c2 in ((5, 8), (8, 12), (10, 15)):
        t1, t2 = c1 / lam, c2 / lam
        est = (f(t1) * t2 - f(t2) * t1) / (t2 - t1)
        win.append({"c": [c1, c2], "t": [t1, t2], "four_pi_t_Z_mean": [f(t1), f(t2)],
                    "area_estimate": est, "rel_error": est / area - 1})
    return {"n_eigenvalues": len(dir_), "windows": win, "area_estimate": win[1]["area_estimate"],
            "rel_error": win[1]["rel_error"]}


# ---------------------------------------------------------------- boundary distances

class SteinerGraph:
    """Graph on a cover: vertices plus m points per edge; all chords inside each triangle.

    A chord is straight in the flat triangle and rho is linear on it, so its metric length is
    exactly flat length * mean of the end values of rho. Shortest paths are true curves."""

    def __init__(self, c, m):
        b = c.base
        self.c, self.m = c, m
        edges, eid = edge_table(b.tri)
        nt, n = len(b.tri), c.n
        lam = [row for row in np.eye(3)]
        for s in range(3):
            for q in range(1, m + 1):
                e = np.zeros(3)
                e[(s + 1) % 3], e[(s + 2) % 3] = 1 - q / (m + 1), q / (m + 1)
                lam.append(e)
        lam = np.array(lam)
        npt = len(lam)
        nid = np.empty((nt, n, npt), np.int64)
        nid[..., :3] = c.cv
        for s in range(3):
            fwd = b.tri[:, (s + 1) % 3] < b.tri[:, (s + 2) % 3]
            q = np.arange(m)
            pos = np.where(fwd[:, None], q, m - 1 - q)
            nid[..., 3 + s * m:3 + (s + 1) * m] = (c.nv + c.ce[..., s][..., None] * m
                                                   + pos[:, None, :])
        self.nn = c.nv + c.ne * m
        on = lam > 0
        pairs = []
        for i in range(npt):
            for j in range(i + 1, npt):
                if (~on[i] & ~on[j]).any() and np.abs(lam[i] - lam[j]).max() > 1.5 / (m + 1):
                    continue                           # same side: consecutive points only
                pairs.append((i, j))
        pi, pj = np.array(pairs).T
        dl = lam[pi] - lam[pj]
        q = -(dl[:, [1, 2, 0]] * dl[:, [2, 0, 1]])     # |sum dl_i p_i|^2 = -sum dl_i dl_j e_ij^2
        flat = np.sqrt(np.maximum(b.elen ** 2 @ q.T, 0))
        I, J = nid[..., pi].ravel(), nid[..., pj].ravel()
        F = np.repeat(flat[:, None], n, axis=1).ravel()
        I, J = np.minimum(I, J), np.maximum(I, J)
        key = I * self.nn + J
        o = np.lexsort((F, key))
        key, I, J, F = key[o], I[o], J[o], F[o]
        first = np.r_[True, key[1:] != key[:-1]]
        self.I, self.J, self.F = I[first], J[first], F[first]
        # each node lies on a base edge: base vertices wa, wb with weights ta, 1 - ta
        be = np.repeat(np.arange(len(edges)), n * m)
        qq = np.tile(np.arange(1, m + 1), len(edges) * n) / (m + 1)
        self.wa = np.r_[c.vbase, edges[be, 0]]
        self.wb = np.r_[c.vbase, edges[be, 1]]
        self.ta = np.r_[np.ones(c.nv), 1 - qq]

    def matrix(self, rho):
        r = self.ta * rho[self.wa] + (1 - self.ta) * rho[self.wb]
        w = self.F * 0.5 * (r[self.I] + r[self.J])
        return sp.coo_matrix((np.r_[w, w], (np.r_[self.I, self.J], np.r_[self.J, self.I])),
                             shape=(self.nn, self.nn)).tocsr()

    def distances(self, rho, src, pred=False):
        g = self.matrix(rho)
        D, P = np.empty((len(src), len(src))), []
        for a in range(0, len(src), 16):               # small blocks: bounded memory
            if pred:
                d, p = dijkstra(g, indices=src[a:a + 16], return_predecessors=True)
                P.append(p.astype(np.int32))
            else:
                d = dijkstra(g, indices=src[a:a + 16])
            D[a:a + 16] = d[:, src]
        return (D, np.concatenate(P)) if pred else D

    def path(self, rho, u, v):
        """Nodes of one shortest path and their positions in the base drawing."""
        _, p = dijkstra(self.matrix(rho), indices=u, return_predecessors=True)
        out = [v]
        while out[-1] != u:
            out.append(int(p[out[-1]]))
        out = np.array(out[::-1])
        xy = self.c.base.xy
        t = self.ta[out][:, None]
        return out, t * xy[self.wa[out]] + (1 - t) * xy[self.wb[out]]


def circle_positions(c):
    le = boundary_lengths(c)
    s = np.r_[0, np.cumsum(le)]
    return s[:-1] * 2 * np.pi / s[-1], s[-1]


def circle_dist(theta):
    d = np.abs(theta[:, None] - theta[None])
    return np.minimum(d, 2 * np.pi - d)


def corner_delta(c):
    """Infinitesimal ratio sin(a/2) at boundary corners of interior angle a < pi."""
    ang = np.repeat(corner_angles(c.base.elen)[:, None], c.n, axis=1)
    tot = np.bincount(c.cv.ravel(), weights=ang.ravel())
    return float(np.min(np.sin(np.minimum(tot[c.bv], np.pi) / 2)))


def delta_of(D, dc, corner=1.0):
    off = dc > 1e-12
    r = np.where(off, D / np.where(off, dc, 1), np.inf)
    i, j = np.unravel_index(np.argmin(r), r.shape)
    return float(min(r[i, j], corner)), [int(i), int(j)], float(r[i, j])


def profile_gap(D1, D2):
    """min over rotations/reflections of the boundary grid of max |D1 - D2|."""
    n = len(D1)
    q = np.arange(n)
    best = (np.inf, None)
    for s in (1, -1):
        for r in range(n):
            p = (s * q + r) % n
            v = float(np.max(np.abs(D1 - D2[np.ix_(p, p)])))
            if v < best[0]:
                best = (v, [s, r])
    return best


def lift_minimum(D, nb):
    """min over the 7 lifts of base boundary point p of D[p, p shifted by j]: (nb, N_b) array.

    Theory: a base path lifts to a path with boundary displacement j starting on some sheet iff
    g c^-j has a fixed sheet, and point/line fixed-point counts agree. So this array, hence
    delta, must be the same for M1 and M2. It is computed separately for each."""
    n = len(D)
    i = np.arange(n)
    shifted = np.stack([D[i, (i + j) % n] for j in range(n)], axis=1)
    return shifted.reshape(-1, nb, n).min(axis=0)


def dihedral_asymmetry(f):
    """min over nontrivial rotations/reflections of max |f - f o s| (0 iff f has a symmetry)."""
    n = len(f)
    q = np.arange(n)
    return min(float(np.max(np.abs(f - f[(s * q + r) % n])))
               for s in (1, -1) for r in range(n) if (s, r) != (1, 0))


def isometry_invariant(b):
    """Cone defects along the seam (collar) or turning angles at the boundary (no collar)."""
    tot = np.bincount(b.tri.ravel(), weights=corner_angles(b.elen).ravel())
    return 2 * np.pi - tot[b.seam] if b.seam is not None else np.pi - tot[b.bdry]


# ---------------------------------------------------------------- the family list

KINDS = ("thin", "collar", "near_extremal")
FEM_LEVELS = {"thin": (1, 2, 3), "collar": (0, 1, 2), "near_extremal": (0, 1, 2)}
STEINER = {"thin": (2, 4, 8, 16), "collar": (1, 2, 4), "near_extremal": (1, 2, 4, 8)}


def base_core(k, seed, nb, amp, scale=1.0):
    for s in range(400):
        c = make_core(np.random.default_rng([seed, k, s]), k, nb, amp, scale)
        if c is not None:
            c.info["seed"] = [seed, k, s]
            return c
    raise RuntimeError("no core found")


def cylinder_base(genus, height, rings, seed=12):
    """Conformal reference: cylinder of length ``height`` + core, rho = sech(depth).

    The cylinder part is then the round hemisphere / Z_7 minus a cap of radius ~ 2 e^-height."""
    b = add_collar(base_core(genus + 3, seed, 16, 0.45), height, rings)
    b.rho = 1 / np.cosh(b.info["depth"])
    return b


def family_base(kind, genus):
    if kind == "thin":
        return base_core(genus + 3, 11, 16, 0.45)
    if kind == "collar":
        return add_collar(base_core(genus + 3, 12, 16, 0.45), HEMI_COLLAR, 10)
    if kind == "near_extremal":
        return cylinder_base(genus, 3.0, 24)
    raise ValueError(kind)


def family_perms(genus, seed=5):
    rng = np.random.default_rng([seed, genus])
    a, l = sunada_tuple(genus + 3, rng)
    c, word = control_tuple(genus + 3, a, rng)
    return a, l, c, word


def showcase_fields(fid, b, covers, dist):
    """Extra arrays for the figures: cover meshes, shortest paths, slits."""
    data = {f"{fid}_branch_xy": b.xy[b.branch]}
    for g, s in enumerate(b.info["slits"]):
        data[f"{fid}_slit{g}_xy"] = b.xy[s[::-1]]           # branch point -> boundary
    for m in ("M1", "M2"):
        c = covers[m]
        data[f"{fid}_{m}_tri"] = c.cv.reshape(-1, 3).astype(np.int32)   # triangle 7t+s
        sheet = np.full(c.nv, SHEETS)
        np.minimum.at(sheet, c.cv.ravel(),
                      np.tile(np.repeat(np.arange(SHEETS), 3), len(b.tri)))
        data[f"{fid}_{m}_vbase"] = c.vbase.astype(np.int32)
        data[f"{fid}_{m}_vsheet"] = sheet.astype(np.int8)   # smallest sheet at the vertex
        i, j = dist[m][2]
        u, v = int(c.bv[i]), int(c.bv[j])
        data[f"{fid}_{m}_path"] = SteinerGraph(c, 0).path(b.rho, u, v)[0].astype(np.int32)
        data[f"{fid}_{m}_path_xy"] = SteinerGraph(c, 8).path(b.rho, u, v)[1]
    return data


def run_heat(job):
    """NHEAT Dirichlet and Neumann eigenvalues of M1, M2, control on the finest family mesh."""
    fid, ckpt = job
    out = Path(ckpt) / f"heat_{fid}.pkl"
    if out.exists():
        return fid, "cached"
    genus, kind = int(fid[1]), fid[3:]
    bl = refine(family_base(kind, genus), FEM_LEVELS[kind][-1])
    data = {}
    for q, (m, p) in enumerate(zip(("M1", "M2", "control"), family_perms(genus)[:3])):
        s = dn_spectrum(lift(bl, p), [99, q], NHEAT)[0]
        for x in ("dirichlet", "neumann"):
            data[f"{fid}_{m}_{x}{NHEAT}"] = s[x]
    with open(out, "wb") as fh:
        pickle.dump(data, fh)
    return fid, "done"


def run_family(job):
    genus, kind, coarse, ckpt = job
    fid = f"g{genus}_{kind}"
    out = Path(ckpt) / f"{fid}{'_coarse' if coarse else ''}.pkl"
    if out.exists():
        return fid, "cached"
    t0 = time.time()
    a, l, ctl, word = family_perms(genus)
    if kind == "adversarial":
        with open(Path(ckpt) / f"advrun_g{genus}_T2_r12_s0_m4.pkl", "rb") as fh:
            b = Base(**pickle.load(fh)["base"])
        levels, steiner = FEM_LEVELS["near_extremal"], STEINER["near_extremal"]
    else:
        b = family_base(kind, genus)
        levels, steiner = FEM_LEVELS[kind], STEINER[kind]
    if coarse:
        levels, steiner = levels[:2], steiner[:2]
    perms = (("M1", a), ("M2", l), ("control", ctl))
    covers = {m: lift(b, p) for m, p in perms}
    for c in covers.values():
        ck = c.check
        assert ck["manifold"] and ck["connected"] and ck["boundary_components"] == 1
        assert ck["genus"] == genus and ck["euler_char"] == 1 - 2 * genus
    area = SHEETS * float(b.rho @ area_matrix(b) @ b.rho)
    inv = isometry_invariant(b)
    eq = canon(a) == canon(l)
    asym = dihedral_asymmetry(inv)
    rec = {"id": fid, "genus": genus, "kind": kind, "area": area,
           "boundary_length": float(boundary_lengths(covers["M1"]).sum()),
           "boundary_length_M2": float(boundary_lengths(covers["M2"]).sum()),
           "euler_char": covers["M1"].check["euler_char"],
           "topology_check": {m: c.check for m, c in covers.items()},
           "monodromy_points": [list(p) for p in a], "monodromy_lines": [list(p) for p in l],
           "monodromy_control": [list(p) for p in ctl], "control_word": word,
           "equivalent_covers": eq,
           "non_isometry": {
               "invariant": "cone defect along the collar seam" if b.seam is not None
               else "turning angle at the boundary vertices",
               "min_abs_value": float(np.min(np.abs(inv))), "dihedral_asymmetry": asym,
               "certified": bool(not eq and asym > 1e-6)},
           "M1": {}, "M2": {}, "control": {}}
    ref, fine = [], {}
    for lv in levels:
        bl = refine(b, lv)
        row = {"type": "fem", "level": lv, "base_triangles": len(bl.tri)}
        res = {}
        for q, (m, p) in enumerate(perms):
            if m == "control" and lv != levels[-1]:
                continue
            c = lift(bl, p)
            res[m] = spectra(c, [genus, lv, q], vectors=4 if lv == levels[-1] else 0) + (c,)
            row["cover_vertices"] = c.nv
        row["max_rel_spectral_gap"] = spectral_gaps(res["M1"][0], res["M2"][0])
        for m in ("M1", "M2"):
            s = res[m][0]
            row[m] = {"lambda1_D": s["dirichlet"][0], "lambda1_N": s["neumann"][1],
                      "sigma1": s["steklov"][1], "lambda50_D": s["dirichlet"][-1],
                      "lambda49_N": s["neumann"][-1], "sigma49": s["steklov"][-1]}
        ref.append(row)
        fine = res
    for m, _ in perms:
        s = fine[m][0]
        rec[m].update({x: s[x].tolist() for x in ("dirichlet", "neumann", "steklov")})
        rec[m]["heat_trace"] = heat_area(s["dirichlet"], s["neumann"], area)
        rec[m]["area_fem"] = s["area_fem"]
    rec["max_rel_spectral_gap"] = spectral_gaps(fine["M1"][0], fine["M2"][0])
    rec["control_gap_vs_M1"] = spectral_gaps(fine["M1"][0], fine["control"][0])
    data, nt = {}, len(b.tri)
    idx = np.arange(nt)[:, None] * np.ones(3, int)
    for _ in range(levels[-1]):
        idx = 4 * idx + np.arange(3)
    for m in ("M1", "M2"):
        cor = fine[m][2].cv[idx, :, np.arange(3)].transpose(0, 2, 1)     # (nt, sheet, corner)
        data[f"{fid}_{m}_cv"] = covers[m].cv.astype(np.int32)
        for x in ("dirichlet", "neumann", "steklov"):
            u = fine[m][1][x]
            vals = np.zeros((covers[m].nv, u.shape[1]), np.float32)
            vals[covers[m].cv.ravel()] = u[cor.ravel()]
            data[f"{fid}_{m}_{x}_vec"] = vals
    del fine, res
    corner = corner_delta(covers["M1"]) if b.seam is None else 1.0
    dist = {}
    for ms in steiner:
        row = {"type": "distance", "steiner_m": ms}
        for m in ("M1", "M2", "control"):
            if m == "control" and ms != steiner[-1]:
                continue
            c = covers[m]
            th, _ = circle_positions(c)
            D = SteinerGraph(c, ms).distances(b.rho, c.bv)
            D = np.minimum(D, D.T)
            d, pair, raw = delta_of(D, circle_dist(th), corner)
            row[f"delta_{m}"], row[f"ratio_{m}"] = d, area / (2 * np.pi * d * d)
            if m in dist:
                row[f"max_change_{m}"] = float(np.max(np.abs(D - dist[m][0])))
            dist[m] = (D, th, pair, d, raw)
        row["distance_profile_gap"] = profile_gap(dist["M1"][0], dist["M2"][0])[0]
        row["delta_difference"] = dist["M1"][3] - dist["M2"][3]
        row["lift_minimum_gap"] = float(np.max(np.abs(
            lift_minimum(dist["M1"][0], len(b.bdry)) - lift_minimum(dist["M2"][0], len(b.bdry)))))
        ref.append(row)
    for m, _ in perms:
        D, th, pair, d, raw = dist[m]
        rec[m].update(delta=d, delta_pair=pair, delta_sampled_pairs=raw, corner_delta=corner,
                      ratio_area_over_2pi_delta2=area / (2 * np.pi * d * d))
        data[f"{fid}_{m}_dist"] = D.astype(np.float32)
    lm = {m: lift_minimum(dist[m][0], len(b.bdry)) for m, _ in perms}
    rec["delta_check"] = {
        "delta_M1_minus_M2": dist["M1"][3] - dist["M2"][3],
        "lift_minimum_gap_M1_M2": float(np.max(np.abs(lm["M1"] - lm["M2"]))),
        "lift_minimum_gap_M1_control": float(np.max(np.abs(lm["M1"] - lm["control"])))}
    gap, sym = profile_gap(dist["M1"][0], dist["M2"][0])
    rec["distance_profile_gap"], rec["distance_profile_best_symmetry"] = gap, sym
    rec["n_boundary_points"] = len(dist["M1"][1])
    rec["refinement"] = ref
    data.update({f"{fid}_theta": dist["M1"][1], f"{fid}_base_xy": b.xy,
                 f"{fid}_base_tri": b.tri.astype(np.int32), f"{fid}_base_elen": b.elen,
                 f"{fid}_base_rho": b.rho, f"{fid}_base_cross": b.cross.astype(np.int8),
                 f"{fid}_base_bdry": b.bdry.astype(np.int32),
                 f"{fid}_base_branch": np.array(b.branch, np.int32)})
    if kind == "collar":
        rec["collar_height"] = HEMI_COLLAR
        rec["no_shortcut_reason"] = (
            "A path between boundary points either stays in the flat collar S^1 x [0,H], where "
            "projection to the boundary is 1-Lipschitz, or crosses it twice and has length "
            ">= 2H = 3.2 > pi >= d_S1. So d_M = d_S1 and delta = 1 exactly.")
    if fid in SHOWCASE and not coarse:
        data.update(showcase_fields(fid, b, covers, dist))
    rec["seconds"] = time.time() - t0
    with open(out, "wb") as fh:
        pickle.dump((rec, data), fh)
    return (fid, round(rec["seconds"], 1), rec["max_rel_spectral_gap"], rec["control_gap_vs_M1"],
            rec["M1"]["delta"], rec["M2"]["delta"], rec["M1"]["ratio_area_over_2pi_delta2"],
            rec["M2"]["ratio_area_over_2pi_delta2"], gap, rec["delta_check"],
            rec["control"]["delta"])


# ---------------------------------------------------------------- reference surfaces

def reference(rid, kind, area, D, dirichlet, neumann, steklov, corner=1.0, theta=None, **extra):
    n = len(D)
    theta = 2 * np.pi * np.arange(n) / n if theta is None else theta
    d, pair, raw = delta_of(D, circle_dist(theta), corner)
    rec = {"id": rid, "genus": 0, "kind": kind, "area": area, "boundary_length": 2 * np.pi,
           "euler_char": 1, "dirichlet": list(map(float, dirichlet)),
           "neumann": list(map(float, neumann)), "steklov": list(map(float, steklov)),
           "delta": d, "delta_pair": pair, "ratio_area_over_2pi_delta2": area / (2 * np.pi * d * d)}
    rec.update(extra)
    return rec, {f"{rid}_dist": D.astype(np.float32), f"{rid}_theta": theta}


def disk_steklov():
    return [0.0] + [float(k) for k in range(1, NEIG) for _ in (0, 1)][:NEIG - 1]


def zoll_spectrum(h, h1, neumann, deg=40, mmax=16):
    """Spectrum of the hemisphere x = cos r in [0,1] of (1+h(x))^2 dr^2 + sin^2 r dtheta^2.

    Galerkin for each angular mode m with u = (1-x^2)^(m(1+h1)/2) p(x), p polynomial; h1 = h(1)
    (h1 != 0 means a cone point at the pole and shifts the exponent)."""
    z, w = np.polynomial.legendre.leggauss(400)
    x, w = 0.5 * (z + 1), 0.5 * w
    f, s2 = 1 + h(x), 1 - x * x
    out = []
    for m in range(mmax + 1):
        a = m * (1 + h1) / 2
        q = np.arange(deg)
        P = np.polynomial.legendre.legvander(2 * x - 1, deg - 1)
        dP = np.stack([2 * np.polynomial.legendre.legval(
            2 * x - 1, np.polynomial.legendre.legder(np.eye(deg)[i])) for i in q], axis=1)
        if not neumann:
            P, dP = P * x[:, None], P + dP * x[:, None]
        u = P * s2[:, None] ** a
        # sqrt(1-x^2) u' : u' = s2^a (p' - 2 a x p / s2)
        du = s2[:, None] ** (a + 0.5) * dP - 2 * a * (x * s2 ** (a - 0.5))[:, None] * P
        A = (du * (w / f)[:, None]).T @ du
        if m:
            v = P * s2[:, None] ** (a - 0.5)
            A += m * m * (v * (w * f)[:, None]).T @ v
        B = (u * (w * f)[:, None]).T @ u
        # orthonormalize first: monomial-like Gram matrices are badly scaled for large m
        e, V = np.linalg.eigh(B)
        keep = e > 1e-12 * e[-1]
        V = V[:, keep] / np.sqrt(e[keep])
        lam = np.linalg.eigvalsh(V.T @ A @ V)[:NEIG]
        out += list(lam) * (1 if m == 0 else 2)
    out = np.sort(out)[:NEIG]
    return np.where(np.abs(out) < 1e-9, 0.0, out)


def zoll_reference(rid, h, dh, eps, note):
    """Exact one-dimensional integrals (Clairaut) for area and boundary distances."""
    z, w = np.polynomial.legendre.leggauss(200)
    x, wx = 0.5 * (z + 1), 0.5 * w
    psi, wp = np.pi * (z + 1) / 4, np.pi * w / 4
    area = 2 * np.pi * float(wx @ (1 + h(x)))
    total = 2 * np.pi * float(w @ (1 + h(z)))
    K = (1 + h(z) - z * dh(z)) / (1 + h(z)) ** 3
    K_repo = (1 + h(z) + (1 - z * z) * dh(z)) / (1 + h(z)) ** 3
    gb = 2 * np.pi * float(w @ (K * (1 + h(z))))
    gb_repo = 2 * np.pi * float(w @ (K_repo * (1 + h(z))))
    c = np.sin(np.linspace(1e-6, np.pi / 2 - 1e-6, 4000))      # cos r0, r0 = turning radius
    X = c[:, None] * np.sin(psi)
    f, g = 1 + h(X), 1 - h(X)
    s0 = np.sqrt(1 - c * c)
    Xu = c[:, None] * np.sin(np.arctan2(np.sin(psi), s0[:, None] * np.cos(psi)))
    ln, ls = 2 * f @ wp, 2 * g @ wp
    # d theta = sin r0 dpsi / (1 - c^2 sin^2 psi) = du with tan u = sin r0 tan psi (no peak in u)
    an, as_ = 2 * (1 + h(Xu)) @ wp, 2 * (1 - h(Xu)) @ wp
    period_err = float(max(np.max(np.abs(ln + ls - 2 * np.pi)),
                           np.max(np.abs(an + as_ - 2 * np.pi))))
    n = 112
    th = 2 * np.pi * np.arange(n) / n
    dc = circle_dist(th)
    # interior geodesics joining boundary points at angle an(r0) <= pi with length ln(r0)
    ang = np.r_[np.where(an <= np.pi, an, 2 * np.pi - an), np.pi]
    leng = np.r_[ln, 2 * float((1 + h(np.sin(psi))) @ wp)]
    o = np.argsort(ang)
    prof = np.interp(dc, ang[o], leng[o], left=np.inf)
    D = np.where(dc > ang[o][0], np.minimum(dc, prof), dc)
    delta = float(min(1.0, np.min(leng / ang)))
    if eps >= 0:
        assert delta == 1.0
    h1 = float(h(np.array(1.0)))
    rec, data = reference(rid, "zoll", area, D, zoll_spectrum(h, h1, False),
                          zoll_spectrum(h, h1, True), disk_steklov(), epsilon=eps, note=note,
                          total_sphere_area=total, zoll_period_error=period_err,
                          cone_angle_at_pole=2 * np.pi / (1 + h1), min_K=float(K.min()),
                          max_K=float(K.max()), gauss_bonnet_correct_K_over_4pi=gb / (4 * np.pi),
                          gauss_bonnet_repo_K_over_4pi=gb_repo / (4 * np.pi))
    rec["delta"], rec["ratio_area_over_2pi_delta2"] = delta, area / (2 * np.pi * delta ** 2)
    return rec, data


DRUM1 = [(0, 0), (0, 1), (2, 3), (2, 2), (3, 2), (2, 1), (1, 1), (1, 0)]
DRUM2 = [(1, 0), (0, 1), (0, 2), (2, 2), (2, 3), (3, 2), (2, 1), (1, 1)]


def drum_base(poly, choice, scale):
    """Seven half-square tiles; ``choice`` picks the diagonal in the cells that are full."""
    from shapely.geometry import Point, Polygon
    P = Polygon(poly)
    tris, full = [], 0
    for x in range(3):
        for y in range(3):
            a, b, c, d = (x, y), (x + 1, y), (x + 1, y + 1), (x, y + 1)
            inn = [P.contains(Point(x + u, y + v)) for u, v in
                   ((0.5, 0.2), (0.8, 0.5), (0.5, 0.8), (0.2, 0.5))]
            if all(inn):
                tris += [(a, b, c), (a, c, d)] if choice[full] else [(a, b, d), (b, c, d)]
                full += 1
            elif any(inn):
                s, e, n, w = inn
                tris.append((a, b, d) if s and w else (b, c, d) if e and n
                            else (a, b, c) if s and e else (a, c, d))
    assert len(tris) == 7
    pts = sorted({p for t in tris for p in t})
    ix = {p: i for i, p in enumerate(pts)}
    xy = np.array(pts, float) * scale
    tri = np.array([[ix[p] for p in t] for t in tris])
    e = np.stack([np.linalg.norm(xy[tri[:, (i + 1) % 3]] - xy[tri[:, (i + 2) % 3]], axis=1)
                  for i in range(3)], axis=1)
    side = np.concatenate([tri[:, [0, 1]], tri[:, [1, 2]], tri[:, [2, 0]]]).tolist()
    nxt = {u: v for u, v in side if [v, u] not in side}
    loop = [min(nxt)]
    while nxt[loop[-1]] != loop[0]:
        loop.append(nxt[loop[-1]])
    return Base(xy, tri, e, np.ones(len(xy)), -np.ones((7, 3), int), np.array(loop))


def drum_distances(poly, scale, n=126):
    """Exact intrinsic distances (visibility graph through the reflex corners)."""
    from shapely import prepare
    from shapely.geometry import LineString, Polygon
    q = np.array(poly, float) * scale
    if np.sum(q[:, 0] * np.roll(q[:, 1], -1) - np.roll(q[:, 0], -1) * q[:, 1]) < 0:
        q = q[::-1]
    e = np.roll(q, -1, axis=0) - q
    L = np.linalg.norm(e, axis=1)
    pe = np.roll(e, 1, axis=0)
    turn = np.arctan2(pe[:, 0] * e[:, 1] - pe[:, 1] * e[:, 0], np.sum(pe * e, axis=1))
    s = np.r_[0, np.cumsum(L)]
    at = s[-1] * np.arange(n) / n
    i = np.clip(np.searchsorted(s, at, side="right") - 1, 0, len(L) - 1)
    pts = np.r_[q[i] + e[i] * ((at - s[i]) / L[i])[:, None], q[turn < -1e-9]]
    P = Polygon(q).buffer(1e-9)
    prepare(P)
    N = len(pts)
    W = np.zeros((N, N))
    for a in range(N):
        for b in range(a + 1, N):
            if P.covers(LineString([pts[a], pts[b]])):
                W[a, b] = W[b, a] = np.linalg.norm(pts[a] - pts[b])
    D = dijkstra(sp.csr_matrix(W))[:n, :n]
    return D, float(np.min(np.sin((np.pi - turn[turn > 0]) / 2)))


def drums():
    per = 6 + 3 * np.sqrt(2)
    scale = 2 * np.pi / per
    ident = [tuple(range(1))]

    def spec(poly, ch, lv, neig):
        c = lift(refine(drum_base(poly, ch, scale), lv), ident, 1)
        assert c.check["manifold"] and c.check["euler_char"] == 1
        return spectra(c, [3, lv], neig)[0]

    # the 7-tile decompositions: the diagonals of the two full cells are not visible in the
    # outline; pick a pair of tilings whose Dirichlet spectra agree on a coarse mesh
    best = (np.inf,)
    ch = list(itertools.product((0, 1), repeat=2))
    first = {c: spec(DRUM1, c, 3, 12) for c in ch}
    second = {c: spec(DRUM2, c, 3, 12) for c in ch}
    for c1 in ch:
        for c2 in ch:
            g = rel_gap(first[c1]["dirichlet"], second[c2]["dirichlet"], 0)
            if g < best[0]:
                best = (g, c1, c2)
    rows, data, recs = [], {}, []
    for lv in (4, 5, 6):
        s1, s2 = spec(DRUM1, best[1], lv, NEIG), spec(DRUM2, best[2], lv, NEIG)
        rows.append({"level": lv, "max_rel_spectral_gap": spectral_gaps(s1, s2),
                     "lambda1_D_unit_tiles": s1["dirichlet"][0] * scale ** 2,
                     "sigma1": [s1["steklov"][1], s2["steklov"][1]]})
    dist = []
    for rid, poly, s in (("gww1", DRUM1, s1), ("gww2", DRUM2, s2)):
        D, corner = drum_distances(poly, scale)
        dist.append(D)
        r, d = reference(rid, "planar_drum", 3.5 * scale ** 2, D, s["dirichlet"], s["neumann"],
                         s["steklov"], corner,
                         note="polygon with corners (corner ratio sin(pi/8) = 0.383 for 45 "
                         "degrees); intrinsic distances exact up to rounding, sampled pairs")
        r["delta_sampled_pairs"] = delta_of(D, circle_dist(d[f"{rid}_theta"]))[0]
        recs.append(r)
        data.update(d)
        data[f"{rid}_polygon"] = np.array(poly, float) * scale
    pair = {"id": "gordon_webb_wolpert", "coarse_tiling_gap": best[0], "refinement": rows,
            "max_rel_spectral_gap": rows[-1]["max_rel_spectral_gap"],
            "distance_profile_gap": profile_gap(*dist)[0]}
    return recs, data, pair


def run_refs(ckpt):
    from scipy.special import jn_zeros, jnp_zeros
    n = 112
    dc = circle_dist(2 * np.pi * np.arange(n) / n)
    recs, data = [], {}

    def add(x):
        recs.append(x[0])
        data.update(x[1])

    lev = [l * (l + 1.0) for l in range(12)]
    add(reference("hemisphere", "round_hemisphere", 2 * np.pi, dc,
                  [v for l, v in enumerate(lev) for _ in range(l)][:NEIG],
                  [v for l, v in enumerate(lev) for _ in range(l + 1)][:NEIG], disk_steklov(),
                  note="exact"))
    dj = sorted(x ** 2 for m in range(25) for x in jn_zeros(m, 12) for _ in range(1 + (m > 0)))
    nj = [0.0] + sorted(x ** 2 for m in range(25) for x in jnp_zeros(m, 12)
                        for _ in range(1 + (m > 0)))
    add(reference("flat_disk", "flat_disk", np.pi, 2 * np.sin(dc / 2), dj[:NEIG], nj[:NEIG],
                  disk_steklov(), note="exact; same Steklov spectrum as the hemisphere, area pi, "
                  "delta = 2/pi"))
    for eps in (-0.4, -0.2, 0.2, 0.4):
        add(zoll_reference(f"zoll_smooth_{eps:+.1f}", lambda x, e=eps: e * (x - x ** 3),
                           lambda x, e=eps: e * (1 - 3 * x ** 2), eps,
                           "h = eps (x - x^3), odd with h(1) = 0: smooth pole"))
    for eps in (0.275, 0.55):
        add(zoll_reference(f"zoll_repo_{eps:+.3f}", lambda x, e=eps: e * (x - 0.35 * x ** 3),
                           lambda x, e=eps: e * (1 - 1.05 * x ** 2), eps,
                           "h = eps (x - 0.35 x^3) formerly in analysis/besse_zoll_berger: h(1) != 0, so "
                           "the poles are cone points, not smooth"))
    r, d, pair = drums()
    recs += r
    data.update(d)
    with open(Path(ckpt) / "refs.pkl", "wb") as fh:
        pickle.dump((recs, data, pair), fh)
    for r in recs:
        print(r["id"], "area", round(r["area"], 6), "delta", round(r["delta"], 6), "ratio",
              round(r["ratio_area_over_2pi_delta2"], 6), "D1", round(r["dirichlet"][0], 6), "N1",
              round(r["neumann"][1], 6), {k: v for k, v in r.items() if "err" in k or "gauss" in k})
    print(pair)


# ---------------------------------------------------------------- adversary

def path_rows(gr, pred, src, pairs):
    """Rows A with A[r] @ rho = length of the shortest path of pairs[r] (linear in rho)."""
    key = gr.I * gr.nn + gr.J                                   # sorted
    A = np.zeros((len(pairs), len(gr.c.base.xy)))
    row = np.arange(len(pairs))
    s, cur = pairs[:, 0], src[pairs[:, 1]].astype(np.int64)
    goal = src[s]
    live = cur != goal
    while live.any():
        r, u = row[live], cur[live]
        v = pred[s[live], u].astype(np.int64)
        e = np.searchsorted(key, np.minimum(u, v) * gr.nn + np.maximum(u, v))
        f = 0.5 * gr.F[e]
        for x in (u, v):
            np.add.at(A, (r, gr.wa[x]), f * gr.ta[x])
            np.add.at(A, (r, gr.wb[x]), f * (1 - gr.ta[x]))
        cur[live] = v
        live = cur != goal
    return A


def solve_qp(Q, A, b):
    import clarabel
    n = Q.shape[0]
    G = sp.vstack([sp.csc_matrix(-A), -sp.identity(n, format="csc")], format="csc")
    st = clarabel.DefaultSettings()
    st.verbose = False
    sol = clarabel.DefaultSolver(sp.triu(2 * Q, format="csc"), np.zeros(n), G,
                                 np.r_[-b, np.zeros(n)],
                                 [clarabel.NonnegativeConeT(len(b) + n)], st).solve()
    return np.maximum(np.array(sol.x), 0), sol.obj_val


def optimize_metric(b, cover, m, iters, tol=1e-3, log=None):
    """min Area over lifted conformal factors with all graph distances >= d_S1.

    Unknown: rho at the base vertices, one common value on the boundary (so the boundary has
    length 2 pi c, c >= 1; rescaling by 1/c gives delta >= 1/c). Convex; cutting planes, queried
    alternately at the QP solution and half way to the best feasible metric.

    The QP value is a lower bound for the ratio over this whole function space, not only on the
    graph: graph distances exceed true ones and only sampled pairs are used, so the constraints
    are weaker than the true ones (floating point, not interval arithmetic)."""
    nv = len(b.xy)
    isb = np.zeros(nv, bool)
    isb[b.bdry] = True
    col = np.where(isb, 0, np.cumsum(~isb))
    E = sp.csr_matrix((np.ones(nv), (np.arange(nv), col)), shape=(nv, int(col.max()) + 1))
    Q = (E.T @ area_matrix(b) @ E) * SHEETS / (2 * np.pi)
    gr = SteinerGraph(cover, m)
    dc = circle_dist(circle_positions(cover)[0])
    rows = [np.eye(1, E.shape[1])]                              # c >= 1
    rhs = [np.ones(1)]
    rho, best, lower = b.rho.copy(), (np.inf, None), 0.0
    hist = []
    for it in range(iters):
        D, pred = gr.distances(rho, cover.bv, pred=True)
        r = np.where(dc > 0, D / np.where(dc > 0, dc, 1), np.inf)
        d = float(r.min())
        val = float(rho @ area_matrix(b) @ rho) * SHEETS / (2 * np.pi * d * d)
        if val < best[0]:
            best = (val, rho / d)
        hist.append([val, lower])
        if log:
            log(it, val, lower, d, sum(map(len, rhs)))
        if best[0] <= lower * (1 + tol):
            break
        i, j = np.nonzero(np.triu(r < 1.005))
        o = np.argsort(r[i, j])
        o = np.unique(np.r_[o[:300], o[::max(1, len(o) // 500)]])
        pairs = np.c_[i[o], j[o]]
        A = path_rows(gr, pred, cover.bv, pairs)
        assert np.allclose(A @ rho, D[pairs[:, 0], pairs[:, 1]], rtol=1e-9)
        rows.append(A @ E)
        rhs.append(dc[pairs[:, 0], pairs[:, 1]])
        A, h = np.concatenate(rows), np.concatenate(rhs)
        x, low = solve_qp(Q, A, h)
        lower = max(lower, float(low))
        slack = A @ x - h
        keep = slack < 0.15 * np.maximum(h, 0.3)
        keep[0] = True
        rows, rhs = [A[keep]], [h[keep]]
        rho = E @ x if it % 2 else 0.5 * (E @ x + best[1])
    return best[1] / best[1][b.bdry[0]], best[0], lower, hist


def evaluate_metric(b, cover, m):
    D = SteinerGraph(cover, m).distances(b.rho, cover.bv)
    th, L = circle_positions(cover)
    d, pair, _ = delta_of(np.minimum(D, D.T), circle_dist(th))
    d *= 2 * np.pi / L
    area = SHEETS * float(b.rho @ area_matrix(b) @ b.rho) * (2 * np.pi / L) ** 2
    return area, d, area / (2 * np.pi * d * d)


def run_adversary(job):
    genus, height, rings, sub, optm, ckpt = job
    tag = f"g{genus}_T{height:g}_r{rings}_s{sub}_m{optm}"
    out = Path(ckpt) / f"advrun_{tag}.pkl"
    if out.exists():
        return tag, "cached"
    t0 = time.time()
    a, l, ctl, _ = family_perms(genus)
    b = refine(cylinder_base(genus, height, rings), sub)
    if sub:
        prev = Path(ckpt) / f"advrun_g{genus}_T{height:g}_r{rings}_s{sub - 1}_m4.pkl"
        if prev.exists():                                       # warm start (nested spaces)
            with open(prev, "rb") as fh:
                b.rho = refine(Base(**pickle.load(fh)["base"]), 1).rho
    c1, c2 = lift(b, a), lift(b, l)
    start = [evaluate_metric(b, c1, 4)[2]]

    def log(*x):
        with open(Path(ckpt) / f"advrun_{tag}.log", "a") as fh:
            print(*x, round(time.time() - t0), file=fh)

    rho, val, low, hist = optimize_metric(b, c1, optm, 30 if not sub else 16, tol=3e-3, log=log)
    b = replace(b, rho=rho)
    rows = []
    for m in sorted({optm, 4, 8} if not sub else {optm, 4}):
        r1, r2 = evaluate_metric(b, c1, m), evaluate_metric(b, c2, m)
        rows.append({"steiner_m": m, "area": r1[0], "delta_M1": r1[1], "delta_M2": r2[1],
                     "ratio_M1": r1[2], "ratio_M2": r2[2]})
    ctl_ratio = evaluate_metric(b, lift(b, ctl), rows[-1]["steiner_m"])
    rec = {"id": f"adv_{tag}", "genus": genus, "cylinder_height": height, "rings": rings,
           "base_subdivisions": sub, "optimized_member": "M1", "optimizer_steiner_m": optm,
           "ratio_round_start": start[0], "ratio_graph_optimum": val, "qp_lower_bound_graph": low,
           "iterations": len(hist), "history": hist, "evaluation": rows,
           "ratio_M1": rows[-1]["ratio_M1"], "ratio_M2": rows[-1]["ratio_M2"],
           "ratio_control_same_metric": ctl_ratio[2], "seconds": time.time() - t0}
    with open(out, "wb") as fh:
        pickle.dump({"rec": rec, "base": dict(vars(b))}, fh)
    ev = [(r["steiner_m"], round(r["ratio_M1"], 6), r["ratio_M1"] - r["ratio_M2"]) for r in rows]
    return (tag, round(start[0], 5), round(val, 5), round(low, 5), ev, len(hist),
            round(rec["seconds"]))


def run_advfine(path):
    """Add an m = 16 evaluation of M1 to a finished adversary run."""
    with open(path, "rb") as fh:
        d = pickle.load(fh)
    rec, b = d["rec"], Base(**d["base"])
    if rec["evaluation"][-1]["steiner_m"] >= 16:
        return rec["id"], "cached"
    r = evaluate_metric(b, lift(b, family_perms(rec["genus"])[0]), 16)
    rec["evaluation"].append({"steiner_m": 16, "area": r[0], "delta_M1": r[1], "ratio_M1": r[2]})
    rec["ratio_M1_finest"] = r[2]
    with open(path, "wb") as fh:
        pickle.dump(d, fh)
    return rec["id"], r[2]


def run_limit(job):
    """Round hemisphere / Z_7 with a tiny branched core: ratio for sech metrics, no optimizer."""
    genus, height, ckpt = job
    out = Path(ckpt) / f"limit_g{genus}_T{height:g}.pkl"
    if out.exists():
        return out.name, "cached"
    a, l, _, _ = family_perms(genus)
    b = cylinder_base(genus, height, int(round(8 * height)))
    rows = []
    for m in (2, 4, 8):
        r1 = evaluate_metric(b, lift(b, a), m)
        rows.append({"steiner_m": m, "area": r1[0], "delta": r1[1], "ratio": r1[2]})
    r2 = evaluate_metric(b, lift(b, l), 8)
    rec = {"id": f"limit_g{genus}_T{height:g}", "genus": genus, "cylinder_height": height,
           "evaluation": rows, "ratio_M1": rows[-1]["ratio"], "ratio_M2": r2[2],
           "delta_M1": rows[-1]["delta"], "area": rows[-1]["area"]}
    with open(out, "wb") as fh:
        pickle.dump(rec, fh)
    return rec["id"], rec["area"], rec["delta_M1"], [r["ratio"] for r in rows], r2[2]


# ---------------------------------------------------------------- pool helper

def run_pool(fn, jobs, workers):
    if workers <= 1:
        for j in jobs:
            print(fn(j), flush=True)
        return
    import multiprocessing as mp
    with mp.get_context("spawn").Pool(min(workers, 2), maxtasksperchild=1) as pool:
        for r in pool.imap_unordered(fn, jobs):
            print(r, flush=True)


# ---------------------------------------------------------------- assembly

def jsonable(x):
    if isinstance(x, dict):
        return {str(k): jsonable(v) for k, v in x.items()}
    if isinstance(x, (list, tuple, np.ndarray)):
        return [jsonable(v) for v in x]
    if isinstance(x, (np.integer, np.bool_)):
        return x.item()
    if isinstance(x, (float, np.floating)):
        return float(x) if np.isfinite(x) else None
    return x


def load(path):
    with open(path, "rb") as fh:
        return pickle.load(fh)


def assemble(ckpt, final):
    ck = Path(ckpt)
    fams, data, missing = [], {}, []
    for kind in KINDS + ("adversarial",):
        for g in range(5):
            full, coarse = ck / f"g{g}_{kind}.pkl", ck / f"g{g}_{kind}_coarse.pkl"
            f = full if full.exists() else coarse
            if not full.exists() and kind != "adversarial":
                missing.append(f"g{g}_{kind}")
            if f.exists():
                rec, d = load(f)
                rec["resolution"] = "full" if full.exists() else "coarse"
                hp = ck / f"heat_{rec['id']}.pkl"
                if hp.exists():
                    d.update(load(hp))
                for m in ("M1", "M2", "control"):
                    rec[m]["heat_trace"] = heat_area(rec[m]["dirichlet"], rec[m]["neumann"],
                                                     rec["area"])
                    if hp.exists():
                        rec[m][f"heat_trace_{NHEAT}"] = heat_area(
                            d[f"{rec['id']}_{m}_dirichlet{NHEAT}"],
                            d[f"{rec['id']}_{m}_neumann{NHEAT}"], rec["area"])
                fams.append(rec)
                data.update(d)
    refs, pair = [], None
    if (ck / "refs.pkl").exists():
        refs, d, pair = load(ck / "refs.pkl")
        data.update(d)
    adv = [load(p)["rec"] for p in sorted(ck.glob("advrun_*.pkl"))]
    lim = [load(p) for p in sorted(ck.glob("limit_*.pkl"))]
    ok = not missing and refs and adv and lim
    if final and not ok:
        raise SystemExit(f"not final: missing {missing}, refs {bool(refs)}, adversary {len(adv)}, "
                         f"limit {len(lim)}")
    meta = {"final": bool(final), "script": "scripts/isospectral_attack.py", "n_eigenvalues": NEIG,
            "group": "PSL(3,2) on points (M1) and lines (M2) of the Fano plane",
            "missing_full_resolution": missing,
            "error_direction": "Distances are lengths of actual paths between sampled boundary "
            "points: upper bounds. delta is overestimated, Area/(2 pi delta^2) underestimated.",
            "distance_profile_gap": "min over the 2 N_b rotations/reflections of the boundary grid "
            "of max |d_M1 - d_M2|",
            "spectral_gap": "max relative difference over the listed eigenvalues, zero modes "
            "skipped; M1 and M2 solved independently",
            "theta": "arc-length positions of the N_b boundary vertices; index i of M1 and M2 lies "
            "over the base boundary vertex i mod (N_b/7)",
            "npz_fields": "<id>_<M>_cv (T,7,3): cover vertex of (base triangle, sheet, corner); "
            "<id>_<M>_{dirichlet,neumann,steklov}_vec (vertices,4): first eigenvectors; "
            "<id>_base_{xy,tri,elen,rho,cross,bdry,branch}: metric = edge lengths elen (side "
            "opposite corner) times rho; cross = generator index on a side (-1: none), the gluing "
            f"being monodromy_*[cross]. Showcase {SHOWCASE}: <id>_branch_xy, <id>_slit<i>_xy, "
            "<id>_<M>_tri (row 7t+s), _vbase, _vsheet (smallest sheet at the vertex), _path "
            "(vertices of the shortest mesh-edge path for delta_pair, a coarse stand-in), _path_xy "
            "(the finer Steiner path in base coordinates), and <id>_<M|control>_"
            f"{{dirichlet,neumann}}{NHEAT}"}
    RES.mkdir(exist_ok=True)
    out = {"meta": meta, "families": fams, "references": refs, "planar_pair": pair,
           "adversary": adv, "hemisphere_limit": lim}
    with open(RES / "isospectral_manifolds.json", "w") as fh:
        json.dump(jsonable(out), fh, indent=1, allow_nan=False)
    np.savez_compressed(RES / "isospectral_data.npz", **data)
    write_summary(fams, refs, pair, adv, lim, meta)
    print("families", len(fams), "missing full", missing, "refs", len(refs), "adversary", len(adv),
          "limit", len(lim), "npz MB",
          round((RES / "isospectral_data.npz").stat().st_size / 1e6, 2))


def table(head, rows):
    return ["| " + " | ".join(head) + " |", "|" + " --- |" * len(head)] + [
        "| " + " | ".join(str(c) for c in r) + " |" for r in rows] + [""]


def write_summary(fams, refs, pair, adv, lim, meta):
    e = "{:.1e}".format
    f6 = "{:.6f}".format
    L = ["# Isospectral fillings: numerical results", "",
         "Generated by `scripts/isospectral_attack.py` (data: `isospectral_manifolds.json`, "
         "`isospectral_data.npz`). " + ("Final data." if meta["final"] else
                                        "PRELIMINARY: some rows are at coarse resolution."), ""]
    L += SUMMARY_TEXT.strip("\n").split("\n") + [""]
    L += ["## 1. Sunada pairs: topology and area", "",
          "Boundary length is `2π` for every cover (error below 1e-12). `asymmetry` is the least "
          "change of the boundary/seam curvature sequence under a nontrivial rotation or "
          "reflection; positive means certified non-isometric (see Exact statements).", ""]
    L += table(["id", "genus", "χ", "∂ circles", "area (both)", "area/2π", "covers equivalent",
                "asymmetry", "data"],
               [[r["id"], r["genus"], r["euler_char"],
                 r["topology_check"]["M1"]["boundary_components"], f6(r["area"]),
                 f6(r["area"] / 2 / np.pi), r["equivalent_covers"],
                 f"{r['non_isometry']['dihedral_asymmetry']:.3f}", r["resolution"]] for r in fams])
    L += ["## 2. Spectra: M1 against M2, and the non-Gassmann control", "",
          "Largest relative difference over the first 50 eigenvalues (zero modes skipped), each "
          "surface solved independently. The control has the same base, area, genus, boundary and "
          "cone angles, but its monodromy is not Gassmann-equivalent.", ""]
    L += table(["id", "Dir M1-M2", "Neu M1-M2", "Stek M1-M2", "Dir M1-ctl", "Neu M1-ctl",
                "Stek M1-ctl"],
               [[r["id"]] + [e(r[k][x]) for k in ("max_rel_spectral_gap", "control_gap_vs_M1")
                             for x in ("dirichlet", "neumann", "steklov")] for r in fams])
    L += ["First eigenvalues (M1; M2 agrees to the digits shown) under mesh refinement:", ""]
    rows = []
    for r in fams:
        for q in (x for x in r["refinement"] if x["type"] == "fem"):
            rows.append([r["id"], q["level"], q["cover_vertices"], f6(q["M1"]["lambda1_D"]),
                         f6(q["M1"]["lambda1_N"]), f6(q["M1"]["sigma1"])])
    L += table(["id", "level", "cover vertices", "λ₁ Dirichlet", "λ₁ Neumann", "σ₁ Steklov"], rows)
    L += ["## 3. Heat trace: area from the spectrum", "",
          "Relative error of the area read off from `4πt·(Z_D+Z_N)/2` at two times "
          "`t = c₁/λ_max, c₂/λ_max`, extrapolated linearly to `t = 0`. Small `c` suffers from the "
          "omitted eigenvalues (bias about -1.8% for (5,8)), large `c` from the `√t` term, and all "
          "from the mesh error of the high eigenvalues. This is a check at the percent level; it "
          "neither proves nor precisely measures the equality of areas, which is exact.", ""]
    rows = []
    for r in fams:
        for k in ("heat_trace", f"heat_trace_{NHEAT}"):
            if k in r["M1"]:
                h, c = r["M1"][k], r["control"][k]
                rows.append([r["id"], h["n_eigenvalues"], f6(r["area"])]
                            + [f"{100 * w['rel_error']:+.2f}%" for w in h["windows"]]
                            + [f"{100 * c['rel_error']:+.2f}%"])
    L += table(["id", "eigenvalues", "true area", "M1 (5,8)", "M1 (8,12)", "M1 (10,15)",
                "control (8,12)"], rows)
    L += ["## 4. Boundary distances and δ", "",
          "`lift gap`: largest difference between M1 and M2 of the minimum over the 7 lifts of "
          "`d_M(p, p+j)`, all base points `p` and shifts `j` (theory: 0). `profile gap`: least "
          "possible `max|d_M1 - d_M2|` over rotations and reflections of the boundary grid.", ""]
    L += table(["id", "δ(M1)", "δ(M1)-δ(M2)", "lift gap", "profile gap", "δ(control)",
                "Area/(2πδ²)"],
               [[r["id"], f6(r["M1"]["delta"]), e(r["delta_check"]["delta_M1_minus_M2"]),
                 e(r["delta_check"]["lift_minimum_gap_M1_M2"]), f"{r['distance_profile_gap']:.4f}",
                 f6(r["control"]["delta"]), f6(r["M1"]["ratio_area_over_2pi_delta2"])]
                for r in fams])
    L += ["Refinement (m Steiner points per edge; the metric does not change):", ""]
    rows = []
    for r in fams:
        for q in (x for x in r["refinement"] if x["type"] == "distance"):
            rows.append([r["id"], q["steiner_m"], f"{q['delta_M1']:.7f}", f"{q['ratio_M1']:.6f}",
                         e(q["max_change_M1"]) if "max_change_M1" in q else "",
                         f"{q['distance_profile_gap']:.5f}"])
    L += table(["id", "m", "δ(M1)", "ratio", "max change of d", "profile gap"], rows)
    L += ["## 5. Reference surfaces (boundary 2π, genus 0)", ""]
    L += table(["id", "area", "δ", "Area/(2πδ²)", "λ₁ Dir", "λ₁ Neu", "σ₁", "σ₃"],
               [[r["id"], f6(r["area"]), f6(r["delta"]), f6(r["ratio_area_over_2pi_delta2"]),
                 f6(r["dirichlet"][0]), f6(r["neumann"][1]), f6(r["steklov"][1]),
                 f6(r["steklov"][3])] for r in refs])
    z = [r for r in refs if r["kind"] == "zoll"]
    if z:
        L += ["Zoll checks (exact 1D integrals): total sphere area over `4π`, largest error of the "
              "geodesic period, cone angle at the pole over `2π`, and `∫K dA/4π` for the correct "
              "curvature and for the formula formerly in `analysis/besse_zoll_berger`:", ""]
        L += table(["id", "sphere area/4π", "period error", "pole angle/2π", "∫K correct",
                    "∫K repo formula"],
                   [[r["id"], f6(r["total_sphere_area"] / 4 / np.pi), e(r["zoll_period_error"]),
                     f6(r["cone_angle_at_pole"] / 2 / np.pi),
                     f6(r["gauss_bonnet_correct_K_over_4pi"]),
                     f6(r["gauss_bonnet_repo_K_over_4pi"])] for r in z])
    if pair:
        L += ["Gordon-Webb-Wolpert drums, relative spectral differences by mesh level:", ""]
        L += table(["level", "Dirichlet", "Neumann", "Steklov", "σ₁ (drum 1, drum 2)"],
                   [[q["level"]] + [e(q["max_rel_spectral_gap"][x]) for x in
                                    ("dirichlet", "neumann", "steklov")]
                    + [", ".join(map(f6, q["sigma1"]))] for q in pair["refinement"]])
        L += [f"Distance profile gap of the two drums: {pair['distance_profile_gap']:.4f}.", ""]
    L += ["## 6. Hemisphere limit (no optimizer)", "",
          "Round hemisphere modulo rotation by `2π/7`, polar cap of height `T` in the conformal "
          "cylinder replaced by a small branched core.", ""]
    L += table(["genus", "T", "area/2π", "δ", "ratio m=2", "ratio m=4", "ratio m=8",
                "ratio M1-M2"],
               [[r["genus"], r["cylinder_height"], f6(r["area"] / 2 / np.pi), f6(r["delta_M1"])]
                + [f6(q["ratio"]) for q in r["evaluation"]] + [e(r["ratio_M1"] - r["ratio_M2"])]
                for r in lim])
    L += ["## 7. Adversary: least Area/(2πδ²) over lifted conformal factors", "",
          "Only M1 is optimized; M2 is evaluated with the same metric as a check. The optimizer "
          "uses the graph with m Steiner points (suffix `_m` of the run); re-evaluation on finer "
          "graphs is larger because the optimizer exploits the errors of its own graph. For the "
          "same boundary samples the QP bound is a lower bound for every lifted conformal factor "
          "of this base mesh and conformal class (floating point), so the least ratio of the "
          "class lies between the QP bound and the true ratio of the metric found, of which the "
          "last column of ratios is an underestimate.", ""]
    L += table(["run", "start (sech)", "graph optimum", "QP lower bound", "finer m: ratio",
                "M1-M2", "control (m=8; s1: m=4)"],
               [[r["id"], f6(r["ratio_round_start"]), f6(r["ratio_graph_optimum"]),
                 f6(r["qp_lower_bound_graph"]),
                 ", ".join(f"m={q['steiner_m']}: {q['ratio_M1']:.6f}" for q in r["evaluation"]),
                 e(r["ratio_M1"] - r["ratio_M2"]), f6(r["ratio_control_same_metric"])]
                for r in adv])
    (RES / "isospectral_summary.md").write_text("\n".join(L).rstrip() + "\n")


SUMMARY_TEXT = """
## Answer

Isospectrality does not constrain `Area ≥ 2π`; it is a **method ceiling**. The two members of a
Sunada pair have the same area, the same `δ` and hence the same `Area/(2πδ²)`, so the conjecture
says the same thing about both and comparing them gives nothing. Fixing the Steklov spectrum
alone allows area `π` (flat disk) as well as `2π` (hemisphere).

## Exact statements (proofs, not numerics)

1. Transplantation makes the Dirichlet, Neumann and Steklov spectra of M1 and M2 equal for every
   base metric, also for the finite element matrices when both covers come from one base mesh.
   The areas are equal: both are 7 times the base area.
2. `δ(M1) = δ(M2)`. A base path lifts to a path with boundary displacement `j` from some sheet iff
   `g c^{-j}` fixes a sheet (`c` = boundary 7-cycle), and points and lines have equal fixed-point
   counts. This also holds for the graph distances used here. Whole distance profiles can differ.
3. M1 and M2 are not isometric when the covers are inequivalent and the curvature sequence on the
   boundary (or on the collar seam) has no rotation or reflection symmetry: an isometry would
   preserve that sequence, so it would cover the identity near the boundary, hence everywhere, and
   would be an equivalence of covers.
4. `collar`: a flat collar of height `H = 1.6 ≥ π/2` forces `δ = 1`. A path that stays in the
   collar projects to the boundary without getting longer; one that leaves it has length
   `≥ 2H > π`. These examples have area `> 2πH > π²`, so they do **not** test the conjecture
   closely.
5. Hemisphere limit: put a branched core of size `ε` at the pole of (hemisphere)/Z₇. The lifted
   pair has area `2π + O(ε²)` and `δ = 1 - O(ε)`. So for every genus there are Sunada pairs with
   ratio arbitrarily close to 1, and no spectral argument that only uses the pair can separate
   them from the extremal value.
6. The flat disk, the round hemisphere and every rotationally symmetric Zoll hemisphere have the
   Steklov spectrum `0,1,1,2,2,…` (Dirichlet energy is conformally invariant).

## Numerics (evidence only)

The surfaces are flat triangles times a piecewise linear conformal factor, with cone points: the
branch points have cone angle `α` at three lifts and `2α` at two, so **no example is smooth**.
Distances are lengths of actual paths between sampled boundary points, hence upper bounds: `δ` is
overestimated and `Area/(2πδ²)` underestimated. A value below 1 would need refinement before it
meant anything. For genus 0 and 1 the conjecture is a theorem, so those rows calibrate the method.

- **Adversary (§7).** One value below 1 appeared: 0.996 for genus 0, `T = 3`, on the graph the
  optimizer itself used (m = 4). It is graph error: the same metric gives 1.028 at m = 8 and 1.047
  at m = 16, still rising, and genus 0 is a proven case. No ratio stayed below 1 under refinement.
- In the classes with `T = 2` the QP lower bound is 1.11 to 1.19, so no lifted factor of that mesh
  gets near 1. With the factor space refined once (`_s1` runs, 16 iterations, not converged) the
  bound found so far is 1.05 for genus 0 and 1.14 for genus 2. For `T = 3` that bound is only
  about 0.98 to 0.99: there the numerics do **not** exclude a ratio slightly below 1, for genus
  `≥ 2` too. Each run covers one conformal class and a
  coarse space of lifted factors; it is not a search over all fillings.
- `δ`, the ratio and the profile gap of the `adversarial` rows (§4) are not converged: these metrics
  are fitted to the m = 4 graph and their ratios still grow at m = 16 (§7).
- The ratio does come close to 1 in the hemisphere limit (§6), as statement 5 predicts.
- The Gordon-Webb-Wolpert drums have equal Dirichlet and Neumann spectra to rounding error but
  different Steklov spectra: their boundary edges are fixed points of the tiling reflections, so
  boundary mass does not transplant. The covers above have unbranched boundary and avoid this.
- Zoll hemispheres `(1+h(cos r))² dr² + sin² r dθ²`, `h` odd: `h ≥ 0` on the northern half gives
  `δ = 1` and area above `2π`; the opposite sign gives area below `2π` and `δ < 1`, ratio above 1.
  Two errors in `analysis/besse_zoll_berger`, fixed on 2027-01-01: its `h = ε(x - 0.35x³)` had
  `h(1) ≠ 0`, so the poles were cone points, and its curvature formula was wrong. The correct one is
  `K = (1 + h - x h'(x))/(1+h)³`; it passes Gauss-Bonnet for `h = ε(x - x³)` and the other fails.

## Conjecture

`Area ≥ 2πδ²` for genus `≥ 2` is Gromov's conjecture. Nothing here proves it, and a numerical
ratio above 1 on these special families is weak evidence.
"""


# ---------------------------------------------------------------- command line

def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("stage", choices=(
        "families", "refs", "adversary", "advfine", "limit", "heat", "assemble"))
    ap.add_argument("--ckpt", default=os.path.join(tempfile.gettempdir(), "isospectral_ckpt"))
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--coarse", action="store_true")
    ap.add_argument("--genus", type=int, nargs="*", default=[0, 1, 2, 3, 4])
    ap.add_argument("--kinds", nargs="*", default=list(KINDS))
    ap.add_argument("--heights", type=float, nargs="*", default=[2.0])
    ap.add_argument("--final", action="store_true")
    ap.add_argument("--rings", type=int, default=12)
    ap.add_argument("--optm", type=int, default=4, help="Steiner points used by the optimizer")
    ap.add_argument("--sub", type=int, default=0)
    a = ap.parse_args()
    Path(a.ckpt).mkdir(parents=True, exist_ok=True)
    if a.stage == "families":
        run_pool(run_family, [(g, k, a.coarse, a.ckpt) for k in a.kinds for g in a.genus],
                 a.workers)
    elif a.stage == "refs":
        run_refs(a.ckpt)
    elif a.stage == "adversary":
        run_pool(run_adversary, [(g, h, a.rings, a.sub, a.optm, a.ckpt) for h in a.heights
                                 for g in a.genus], a.workers)
    elif a.stage == "limit":
        run_pool(run_limit, [(g, h, a.ckpt) for g in a.genus for h in a.heights], a.workers)
    elif a.stage == "advfine":
        run_pool(run_advfine, sorted(map(str, Path(a.ckpt).glob("advrun_*_s0_m4.pkl"))),
                 a.workers)
    elif a.stage == "heat":
        run_pool(run_heat, [(f, a.ckpt) for f in SHOWCASE], a.workers)
    else:
        assemble(a.ckpt, a.final)


if __name__ == "__main__":
    main()
