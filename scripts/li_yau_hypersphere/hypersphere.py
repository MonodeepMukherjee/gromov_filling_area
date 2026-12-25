"""Surfaces in round hyperspheres S^n: areas, Moebius maps, Lawson surfaces, spherical fillings.

Every triangle is a *geodesic* triangle of S^n (it lies in a great 2-sphere), so a mesh is an
honest surface in S^n and its area is computed exactly, not approximated by flat chords.
"""
from __future__ import annotations

import math

import numpy as np
from scipy.optimize import minimize
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh

PI = math.pi


def unit(x):
    return x / np.linalg.norm(x, axis=-1, keepdims=True)


# ---------------------------------------------------------------- exact areas and gradients

def _det_sq(x, y, z):
    """Gram determinant of three unit vectors with pairwise products x, y, z."""
    return np.maximum(1 + 2 * x * y * z - x * x - y * y - z * z, 0.0)


def triangle_areas(X, F):
    """Areas of the geodesic triangles: tan(A/2) = sqrt(Gram) / (1 + ab + bc + ca)."""
    a, b, c = X[F[:, 0]], X[F[:, 1]], X[F[:, 2]]
    x, y, z = (a * b).sum(1), (b * c).sum(1), (c * a).sum(1)
    return 2 * np.arctan2(np.sqrt(_det_sq(x, y, z)), 1 + x + y + z)


def area_and_grad(X, F, eps=0.0):
    """Total spherical area and its Euclidean gradient at X (unit rows).

    eps > 0 replaces sqrt(Gram) by sqrt(Gram + eps^2), which is smooth at degenerate triangles;
    it is only used inside the descent. Reported areas always use eps = 0.
    """
    a, b, c = X[F[:, 0]], X[F[:, 1]], X[F[:, 2]]
    x, y, z = (a * b).sum(1), (b * c).sum(1), (c * a).sum(1)
    n = np.sqrt(_det_sq(x, y, z) + eps * eps)
    d = 1 + x + y + z
    q = n * n + d * d
    area = 2 * np.arctan2(n, d).sum()
    m = np.maximum(n, 1e-14)
    # dA = 2 (d dn - n dd) / q,  with dn/dx = (yz - x) / n
    gx = 2 * (d * (y * z - x) / m - n) / q
    gy = 2 * (d * (z * x - y) / m - n) / q
    gz = 2 * (d * (x * y - z) / m - n) / q
    ga = gx[:, None] * b + gz[:, None] * c
    gb = gx[:, None] * a + gy[:, None] * c
    gc = gy[:, None] * b + gz[:, None] * a
    G = np.empty_like(X)
    idx = F.T.ravel()
    for k in range(X.shape[1]):
        G[:, k] = np.bincount(idx, np.concatenate([ga[:, k], gb[:, k], gc[:, k]]), len(X))
    return area, G


def euler_genus(F, nv):
    """(Euler characteristic, boundary edges, number of boundary loops) of a triangulation."""
    e = np.sort(np.concatenate([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]]), axis=1)
    u, cnt = np.unique(e, axis=0, return_counts=True)
    assert cnt.max() <= 2, "edge with more than two faces"
    be = u[cnt == 1]
    loops = 0
    if len(be):
        from scipy.sparse.csgraph import connected_components
        ids, inv = np.unique(be, return_inverse=True)
        inv = inv.reshape(be.shape)
        g = coo_matrix((np.ones(len(be)), (inv[:, 0], inv[:, 1])), shape=(len(ids),) * 2)
        loops = connected_components(g, directed=False)[0]
    return len(np.unique(F)) - len(u) + len(F), be, loops


# ---------------------------------------------------------------- Lawson surfaces xi_{g,1}

def _patch(g, N, sweeps=5, verbose=False):
    """Least-area disc in the geodesic quadrilateral P1 Q1 P2 Q2 (Lawson 1970).

    P1, P2 are pi/2 apart on one great circle, Q1, Q2 are pi/(g+1) apart on the polar circle.
    The surface is a normal graph over the previous surface, so each vertex has one unknown.
    """
    B = PI / (g + 1)
    P1, P2 = np.array([1.0, 0, 0, 0]), np.array([0, 1.0, 0, 0])
    Q1, Q2 = np.array([0, 0, 1.0, 0]), np.array([0, 0, math.cos(B), math.sin(B)])
    t = np.linspace(0, 1, N + 1)

    def arc(p, q):
        w = t * PI / 2
        return np.cos(w)[:, None] * p + np.sin(w)[:, None] * q

    south, east, north, west = arc(P1, Q1), arc(Q1, P2), arc(Q2, P2), arc(P1, Q2)
    u, v = t[:, None, None], t[None, :, None]
    X = ((1 - v) * south[:, None] + v * north[:, None] + (1 - u) * west[None] + u * east[None]
         - (1 - u) * (1 - v) * P1 - u * (1 - v) * Q1 - (1 - u) * v * Q2 - u * v * P2)
    X = unit(X).reshape(-1, 4)
    I = np.arange((N + 1) ** 2).reshape(N + 1, N + 1)
    p, q, r, s = (I[:-1, :-1], I[1:, :-1], I[1:, 1:], I[:-1, 1:])
    # alternate diagonals so the mesh has the symmetry of the patch
    alt = (np.add.outer(np.arange(N), np.arange(N)) % 2).astype(bool)
    F = np.concatenate([
        np.stack([p[~alt], q[~alt], r[~alt]], 1), np.stack([p[~alt], r[~alt], s[~alt]], 1),
        np.stack([p[alt], q[alt], s[alt]], 1), np.stack([q[alt], r[alt], s[alt]], 1)])
    inner = np.zeros((N + 1, N + 1), bool)
    inner[1:-1, 1:-1] = True
    inner = inner.ravel()

    X = _relax(X, F, inner)
    for k in range(sweeps):
        nu = normals4(X, F)[inner]
        base = X[inner]
        scale = np.sqrt(np.bincount(F.ravel(), np.repeat(triangle_areas(X, F) / 3, 3),
                                    len(X))[inner])

        def fun(h):
            Y = X.copy()
            raw = base + (h / scale)[:, None] * nu
            nr = np.linalg.norm(raw, axis=1, keepdims=True)
            Y[inner] = raw / nr
            A, G = area_and_grad(Y, F)
            gi = G[inner]
            gi = (gi - (gi * Y[inner]).sum(1, keepdims=True) * Y[inner]) / nr
            return A, (gi * nu).sum(1) / scale

        res = minimize(fun, np.zeros(inner.sum()), jac=True, method="L-BFGS-B",
                       options=dict(maxiter=4000, maxfun=6000, maxcor=30, ftol=1e-15, gtol=1e-9))
        X[inner] = unit(base + (res.x / scale)[:, None] * nu)
        if verbose:
            print(f"  g={g} N={N} sweep {k}: patch area {res.fun:.10f} "
                  f"|grad|={np.abs(res.jac).max():.1e} it={res.nit}")
        if res.nit < 5:
            break
    return X, F, (P1, P2, Q1, Q2)


def _stiffness(X, F):
    """Cotangent stiffness matrix and lumped vertex masses of the chordal triangles."""
    I, J, V = [], [], []
    p = X[F]
    for i in range(3):
        a, b, c = p[:, i], p[:, (i + 1) % 3], p[:, (i + 2) % 3]
        u, v = b - a, c - a
        dot = (u * v).sum(1)
        cr = np.sqrt(np.maximum((u * u).sum(1) * (v * v).sum(1) - dot ** 2, 1e-300))
        cot = dot / cr / 2
        j, k = F[:, (i + 1) % 3], F[:, (i + 2) % 3]
        I += [j, k, j, k]
        J += [k, j, j, k]
        V += [-cot, -cot, cot, cot]
    n = len(X)
    L = coo_matrix((np.concatenate(V), (np.concatenate(I), np.concatenate(J))), shape=(n, n))
    return L.tocsc(), np.bincount(F.ravel(), np.repeat(cr / 6, 3), n)


def _relax(X, F, inner, iters=60):
    """Fixed-point iteration for minimal surfaces in S^3, where Laplace X = -2 X."""
    from scipy.sparse.linalg import spsolve
    X = X.copy()
    for _ in range(iters):
        L, m = _stiffness(X, F)
        rhs = 2 * m[:, None] * X - L[:, ~inner] @ X[~inner]
        Y = spsolve(L[inner][:, inner], rhs[inner])
        Y = unit(Y)
        step = np.abs(Y - X[inner]).max()
        X[inner] = Y
        if step < 1e-9:
            break
    return X


def cross4(a, b, c):
    """Vector orthogonal to a, b, c in R^4 (rows)."""
    M = np.stack([a, b, c], 1)
    out = np.empty_like(a)
    for k in range(4):
        out[:, k] = (-1) ** k * np.linalg.det(np.delete(M, k, axis=2))
    return out


def normals4(X, F):
    """Vertex normals of a surface in S^3 (tangent to S^3, normal to the surface)."""
    fn = cross4(X[F[:, 0]], X[F[:, 1]], X[F[:, 2]])
    N = np.stack([np.bincount(F.T.ravel(), np.tile(fn[:, k], 3), len(X)) for k in range(4)], 1)
    N -= (N * X).sum(1, keepdims=True) * X
    return N / np.maximum(np.linalg.norm(N, axis=1, keepdims=True), 1e-300)


def weld(X, F, tol=1e-7):
    """Merge coincident vertices."""
    from scipy.sparse.csgraph import connected_components
    from scipy.spatial import cKDTree
    pr = cKDTree(X).query_pairs(tol, output_type="ndarray")
    g = coo_matrix((np.ones(len(pr)), (pr[:, 0], pr[:, 1])), shape=(len(X),) * 2)
    n, lab = connected_components(g, directed=False)
    Y = np.zeros((n, X.shape[1]))
    Y[lab] = X
    return Y, lab[F]


def orient(F):
    """Coherently oriented copy of F, or None when the surface is not orientable."""
    from collections import defaultdict, deque
    nb = defaultdict(list)
    for i, f in enumerate(F.tolist()):
        for k in range(3):
            a, b = f[k], f[(k + 1) % 3]
            nb[min(a, b), max(a, b)].append((i, a < b))
    adj = [[] for _ in F]
    for e in nb.values():
        if len(e) == 2:
            (i, s), (j, t) = e
            adj[i].append((j, s == t))
            adj[j].append((i, s == t))
    flip = [None] * len(F)
    for s0 in range(len(F)):
        if flip[s0] is not None:
            continue
        flip[s0] = False
        dq = deque([s0])
        while dq:
            i = dq.popleft()
            for j, same in adj[i]:
                want = flip[i] ^ same
                if flip[j] is None:
                    flip[j] = want
                    dq.append(j)
                elif flip[j] != want:
                    return None
    G = F.copy()
    m = np.array(flip)
    G[m] = G[m][:, ::-1]
    return G


def lawson(g, N=48, verbose=False):
    """Closed Lawson surface xi_{g,1} of genus g; returns X, F, face patch index, corners."""
    X, F, cor = _patch(g, N, verbose=verbose)
    P1, P2, Q1, Q2 = cor
    copies = [np.eye(4)]
    seen = [unit(P1 + P2 + Q1 + Q2)]            # exact, so solver error cannot split copies
    todo = [0]
    while todo:
        i = todo.pop()
        M = copies[i]
        for p, q in ((P1, Q1), (Q1, P2), (P2, Q2), (Q2, P1)):
            # half-turn about the edge, conjugated by M; this keeps rounding errors linear
            Mn = M @ (2 * (np.outer(p, p) + np.outer(q, q)) - np.eye(4))
            c = Mn @ seen[0]
            if min(np.linalg.norm(c - s) for s in seen) > 1e-6:
                copies.append(Mn)
                seen.append(c)
                todo.append(len(copies) - 1)
                assert len(copies) <= 4 * (g + 1)
    assert len(copies) == 4 * (g + 1), (g, len(copies))
    XX = np.concatenate([X @ M.T for M in copies])
    FF = np.concatenate([F + k * len(X) for k in range(len(copies))])
    XX, FF = weld(XX, FF)
    FF = orient(FF)
    assert FF is not None
    lab = np.repeat(np.arange(len(copies)), len(F))
    return unit(XX), FF, lab, cor


# ---------------------------------------------------------------- Moebius maps and Li-Yau energy

def mobius(X, a):
    """Conformal map of the sphere that fixes +-a/|a| and moves points towards a, |a| < 1."""
    s = (X @ a)[..., None]
    a2 = float(a @ a)
    return ((1 - a2) * X + 2 * (1 + s) * a) / (1 + 2 * s + a2)


def mobius_area(a, X, w):
    """Area of the Moebius image of a conformal surface with points X and area weights w.

    The conformal factor of mobius(., a) at x is (1 - |a|^2) / |x + a|^2.
    """
    a2 = a @ a
    q = 1 + 2 * (X @ a) + a2
    lam2 = ((1 - a2) / q) ** 2
    A = (w * lam2).sum()
    # gradient in a
    g = (-4 * a / (1 - a2)) * A - ((2 * w * lam2 / q)[:, None] * (2 * X + 2 * a)).sum(0)
    return A, g


def conformal_volume(X, w, starts=12, rmax=0.95, seed=0):
    """max over |a| <= rmax of the Moebius area. Returns value, maximiser, all local results."""
    rng = np.random.default_rng(seed)
    d = X.shape[1]

    def fun(y):                                   # a = rmax * y / sqrt(1 + |y|^2)
        s = math.sqrt(1 + y @ y)
        a = rmax * y / s
        A, g = mobius_area(a, X, w)
        return -A, -rmax * (g / s - y * (g @ y) / s ** 3)

    runs = []
    for k in range(starts):
        y0 = np.zeros(d) if k == 0 else rng.normal(size=d) * rng.uniform(0.1, 1.2) / math.sqrt(d) * 2
        r = minimize(fun, y0, jac=True, method="L-BFGS-B", options=dict(gtol=1e-9, ftol=1e-14))
        a = rmax * r.x / math.sqrt(1 + r.x @ r.x)
        runs.append((-r.fun, a))
    best = max(runs, key=lambda t: t[0])
    return best[0], best[1], runs


def vertex_weights(X, F):
    return np.bincount(F.ravel(), np.repeat(triangle_areas(X, F) / 3, 3), len(X))


def laplace_eigs(X, F, k=8):
    """Smallest Laplace eigenvalues (linear finite elements on the chordal triangles)."""
    L, m = _stiffness(X, F)
    M = diags(m).tocsc()
    return np.sort(eigsh(L, k=k, M=M, sigma=-0.05, which="LM", return_eigenvectors=False))


# ---------------------------------------------------------------- fillings of a great circle

def stereo_inv(p):
    """R^3 -> S^3. The unit circle of z = 0 goes to a great circle, the unit disc to a hemisphere."""
    r2 = (p ** 2).sum(-1, keepdims=True)
    return np.concatenate([2 * p, 1 - r2], -1) / (1 + r2)      # order: x, y, z, w


def stereo(X):
    return X[..., :3] / (1 + X[..., 3:4])


def handle_filling(h, n=26, ring=2, rad=0.62, height=0.45, seg=22):
    """Hemisphere of S^3 with h arched tubes: genus h, boundary one great circle.

    The disc is a hexagonal grid with n rings. Each tube joins the rims of two removed hexagons.
    Returns points in S^3, faces and the mask of boundary vertices.
    """
    ax = [(q, r) for q in range(-n, n + 1) for r in range(-n, n + 1) if abs(q + r) <= n]
    idx = {k: i for i, k in enumerate(ax)}
    q, r = np.array(ax).T
    x, y = q + r / 2, r * math.sqrt(3) / 2
    nh = np.maximum(np.maximum(abs(q), abs(r)), abs(q + r))
    ang = np.arctan2(y, x)
    sec = PI / 3
    fr = (ang / sec) % 1.0                               # position along the side of the hexagon
    lin = np.where(nh > 0, _side(q, r, nh), 0.0)
    ang = (np.floor(ang / sec + 1e-9) + np.where(fr > 1 - 1e-9, 0, lin)) * sec
    P = np.stack([nh / n * np.cos(ang), nh / n * np.sin(ang), 0 * ang], 1)
    F = []
    for (a, b), i in idx.items():
        if (a + 1, b) in idx and (a, b + 1) in idx:
            F.append((i, idx[a + 1, b], idx[a, b + 1]))
        if (a + 1, b) in idx and (a + 1, b - 1) in idx:
            F.append((i, idx[a + 1, b - 1], idx[a + 1, b]))
    F = np.array(F)
    rim = nh == n
    dirs = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    drop = np.zeros(len(P), bool)
    pts, faces, base = [P], [F], len(P)
    qr = np.stack([q, r], 1)

    def nearest(pt):
        return qr[np.argmin(((P[:, :2] - pt) ** 2).sum(1))]

    def loop(c):
        out, (a, b) = [], (c[0] + ring * dirs[4][0], c[1] + ring * dirs[4][1])
        for d in dirs:
            for _ in range(ring):
                out.append(idx[a, b])
                a, b = a + d[0], b + d[1]
        return np.array(out)
    dead = np.zeros(len(F), bool)
    for k in range(h):
        t = 2 * PI * k / h
        w = min(PI / 2, PI / (2 * h))
        feet = [nearest(rad * np.array([math.cos(t + s * w), math.sin(t + s * w)]))
                for s in (-1, 1)]
        loops = []
        for c in feet:
            d = qr - c
            inside = np.maximum(np.maximum(abs(d[:, 0]), abs(d[:, 1])), abs(d.sum(1)))
            assert not (dead[(inside[F] <= ring).all(1)]).any(), "handles overlap"
            dead |= (inside[F] <= ring).all(1)
            drop |= inside < ring
            loops.append(loop(c))
        c0, c1 = P[idx[tuple(feet[0])]], P[idx[tuple(feet[1])]]
        e = unit(c1 - c0)
        up = np.array([0, 0, 1.0])
        L0 = P[loops[0]] - c0
        # the tube turns over by pi along the arch, so match the second loop by reflection in e
        L1 = P[loops[1]] - c1
        a0 = np.arctan2(L0 @ np.cross(up, e), L0 @ e)
        a1 = np.arctan2(L1 @ np.cross(up, e), -(L1 @ e))
        sh = min(((np.cos(a0 - np.roll(o, s)).sum(), f, s)
                  for f, o in ((0, a1), (1, a1[::-1])) for s in range(len(a1))),
                 key=lambda v: -v[0])
        L1i = np.roll(loops[1][::-1] if sh[1] else loops[1], sh[2])
        L1 = P[L1i] - c1
        m = len(a0)
        rows = [loops[0]]
        half = np.linalg.norm(c1 - c0) / 2
        for s in range(1, seg):
            u = s / seg
            th = PI * u
            cen = (c0 + c1) / 2 - half * math.cos(th) * e + height * math.sin(th) * up
            cu, su = math.cos(th), math.sin(th)
            f0 = (L0 @ e)[:, None] * (cu * e - su * up) + (L0 @ np.cross(up, e))[:, None] * \
                np.cross(up, e)
            f1 = -(L1 @ e)[:, None] * (cu * e - su * up) + (L1 @ np.cross(up, e))[:, None] * \
                np.cross(up, e)
            pts.append(cen + (1 - u) * f0 + u * f1)
            rows.append(base + np.arange(m))
            base += m
        rows.append(L1i)
        for A, B in zip(rows[:-1], rows[1:]):
            A2, B2 = np.roll(A, -1), np.roll(B, -1)
            faces += [np.stack([A, A2, B], 1), np.stack([A2, B2, B], 1)]
    faces[0] = F[~dead]
    P, F = np.concatenate(pts), np.concatenate(faces)
    used, inv = np.unique(F, return_inverse=True)
    F = orient(inv.reshape(F.shape))
    assert F is not None, "not orientable"
    bd = np.concatenate([rim, np.zeros(len(P) - len(rim), bool)])[used]
    X = stereo_inv(P[used])
    X[bd, 2:] = 0
    return unit(X), F, bd


def _side(q, r, n):
    """Fraction travelled along the side of the hexagonal ring, counted within each sector."""
    s = -q - r
    k = np.select([(q > 0) & (r >= 0), (s < 0) & (q <= 0), (r > 0) & (s >= 0),
                   (q < 0) & (r <= 0), (s > 0) & (q >= 0), (r < 0) & (s <= 0)], range(6), 0)
    num = np.choose(k, [r, -q, s, -r, q, -s])
    return num / np.maximum(n, 1)


def crossings(X, F, codim2, chunk=64):
    """Number of points where great (n-2)-spheres {<x,u> = <x,v> = 0} hit the mesh."""
    out = []
    for i in range(0, len(codim2), chunk):
        U = codim2[i:i + chunk]                        # (k, 2, d)
        s = np.einsum("kid,vd->kvi", U, X)             # planar images of the vertices
        a, b, c = s[:, F[:, 0]], s[:, F[:, 1]], s[:, F[:, 2]]

        def cr(p, q):
            return p[..., 0] * q[..., 1] - p[..., 1] * q[..., 0]
        x, y, z = cr(a, b), cr(b, c), cr(c, a)
        # origin inside the planar triangle; a geodesic triangle is the radial image of the flat one
        out.append((((x > 0) & (y > 0) & (z > 0)) | ((x < 0) & (y < 0) & (z < 0))).sum(1))
    return np.concatenate(out)


def random_codim2(m, d, rng):
    return rng.normal(size=(m, 2, d))


def descend(X, F, fixed, eps0=1e-2, stages=6, iters=150, record=None):
    """Minimise the spherical area with the boundary circle fixed. Returns X and area history."""
    X = X.copy()
    free = ~fixed
    d = X.shape[1]
    hist = [triangle_areas(X, F).sum()]
    if record is not None:
        record.append(X.copy())
    for s in range(stages):
        eps = eps0 * 4.0 ** (-s)

        def fun(z):
            raw = z.reshape(-1, d)
            nr = np.linalg.norm(raw, axis=1, keepdims=True)
            Y = X.copy()
            Y[free] = raw / nr
            A, G = area_and_grad(Y, F, eps * h2)
            g = G[free]
            g = (g - (g * Y[free]).sum(1, keepdims=True) * Y[free]) / nr
            return A, g.ravel()

        h2 = 4 * PI / len(F)

        def cb(z):
            Y = X.copy()
            Y[free] = unit(z.reshape(-1, d))
            hist.append(triangle_areas(Y, F).sum())
            if record is not None:
                record.append(Y)
        r = minimize(fun, X[free].ravel(), jac=True, method="L-BFGS-B", callback=cb,
                     options=dict(maxiter=iters, maxfun=2 * iters, maxcor=20, ftol=1e-13))
        X[free] = unit(r.x.reshape(-1, d))
    return X, np.array(hist)


# ---------------------------------------------------------------- Homogeneous flat tori

def torus_modes(tau):
    """Obtuse superbase of the dual lattice of Z + tau Z: k1, k2 reduced and k3 = -(k1 + k2)."""
    D = np.linalg.inv(np.array([[1.0, 0.0], [tau.real, tau.imag]])).T      # rows: dual basis
    k1, k2 = np.array([1, 0]), np.array([0, 1])
    while True:
        if np.linalg.norm(k1 @ D) > np.linalg.norm(k2 @ D):
            k1, k2 = k2, k1
        m = round(float((k1 @ D) @ (k2 @ D) / ((k1 @ D) @ (k1 @ D))))
        if m == 0:
            break
        k2 = k2 - m * k1
    if (k1 @ D) @ (k2 @ D) > 0:
        k2 = -k2
    K = np.array([k1, k2, -k1 - k2])
    return K, K @ D


def torus_map(tau):
    """Conformal homogeneous map of the flat torus C/(Z + tau Z) into S^5 from three modes.

    Returns integer modes, squared amplitudes and area. Conformality is linear in the squares;
    the obtuse superbase makes all three squares nonnegative.
    """
    K, V = torus_modes(tau)
    A = np.array([V[:, 0] ** 2 - V[:, 1] ** 2, V[:, 0] * V[:, 1], np.ones(3)])
    c2 = np.linalg.solve(A, [0, 0, 1.0])
    assert c2.min() > -1e-9, (tau, c2)
    c2 = np.maximum(c2, 0)
    return K, c2, 2 * PI ** 2 * (c2 * (V ** 2).sum(1)).sum() * tau.imag


def torus_points(K, c2, N):
    s = np.arange(N) / N * 2 * PI
    u, v = np.meshgrid(s, s, indexing="ij")
    ph = u.ravel()[:, None] * K[:, 0] + v.ravel()[:, None] * K[:, 1]
    return np.concatenate([np.cos(ph), np.sin(ph)], 1) * np.sqrt(np.tile(c2, 2))


def montiel_ros(tau):
    """Conformal volume 4 pi^2 y / (1 + y^2 + x^2 - x) for (x - 1/2)^2 + (y - 1)^2 <= 1/4."""
    x, y = tau.real, tau.imag
    return 4 * PI ** 2 * y / (1 + y * y + x * x - x)
