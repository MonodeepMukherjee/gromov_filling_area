"""Embedded minimal surfaces in S^3 as saddle points of area: meshes, Newton solver, spectra.

A surface is a triangle mesh with vertices on the unit sphere of R^4. Its area is the sum of the
flat triangle areas, whose first and second variations are known in closed form, so a minimal
surface of *any* Morse index is found by Newton's method on the normal displacement. Rotations of
S^3 are factored out by a bordered system.
"""
from __future__ import annotations

import math

import numpy as np
from scipy.sparse import bmat, coo_matrix, csc_matrix, diags
from scipy.sparse.linalg import LinearOperator, eigsh, splu

try:
    from sksparse.cholmod import ldl_factor
except ImportError:
    ldl_factor = None

PI = math.pi
KILLING = [(i, j) for i in range(4) for j in range(i + 1, 4)]


def unit(x):
    return x / np.linalg.norm(x, axis=-1, keepdims=True)


def cross4(a, b, c):
    """The vector orthogonal to a, b, c with det(a, b, c, result) = |result|^2."""
    m = np.stack([a, b, c], -2)
    out = np.empty(m.shape[:-2] + (4,))
    for k in range(4):
        q = m[..., [i for i in range(4) if i != k]]
        d = (q[..., 0, 0] * (q[..., 1, 1] * q[..., 2, 2] - q[..., 1, 2] * q[..., 2, 1])
             - q[..., 0, 1] * (q[..., 1, 0] * q[..., 2, 2] - q[..., 1, 2] * q[..., 2, 0])
             + q[..., 0, 2] * (q[..., 1, 0] * q[..., 2, 1] - q[..., 1, 1] * q[..., 2, 0]))
        out[..., k] = d if k % 2 else -d
    return out


# ---------------------------------------------------------------- first and second variation

def _edges(X, F):
    a = X[F[:, 0]]
    u, v = X[F[:, 1]] - a, X[F[:, 2]] - a
    uu, vv, uv = (u * u).sum(1), (v * v).sum(1), (u * v).sum(1)
    return u, v, uu, vv, uv, .5 * np.sqrt(np.maximum(uu * vv - uv * uv, 1e-60))


def flat_areas(X, F):
    return _edges(X, F)[-1]


def area_gradient(X, F):
    """Total flat area and its gradient in R^4."""
    u, v, uu, vv, uv, A = _edges(X, F)
    gu = (vv[:, None] * u - uv[:, None] * v) / (4 * A)[:, None]
    gv = (uu[:, None] * v - uv[:, None] * u) / (4 * A)[:, None]
    G = np.empty_like(X)
    idx = F.T.ravel()
    for k in range(4):
        G[:, k] = np.bincount(idx, np.concatenate([-gu[:, k] - gv[:, k], gu[:, k], gv[:, k]]),
                              len(X))
    return A.sum(), G


def normals(X, F):
    a, b, c = X[F[:, 0]], X[F[:, 1]], X[F[:, 2]]
    w = cross4(a, b - a, c - a)
    N = np.zeros_like(X)
    for k in range(4):
        N[:, k] = np.bincount(F.ravel(), np.repeat(w[:, k], 3), len(X))
    N -= (N * X).sum(1, keepdims=True) * X
    return unit(N)


def second_variation(X, F, D, G=None):
    """Hessian of area for the displacements x_i -> unit(x_i + f_i D_i), D_i tangent to S^3."""
    n = len(X)
    u, v, uu, vv, uv, A = _edges(X, F)
    if G is None:
        G = area_gradient(X, F)[1]
    d = D[F]
    du = np.stack([-d[:, 0], d[:, 1], np.zeros_like(u)], 1)
    dv = np.stack([-d[:, 0], np.zeros_like(u), d[:, 2]], 1)
    au, av = np.einsum('mpk,mk->mp', du, u), np.einsum('mpk,mk->mp', du, v)
    bu, bv = np.einsum('mpk,mk->mp', dv, u), np.einsum('mpk,mk->mp', dv, v)
    UU, VV = np.einsum('mpk,mqk->mpq', du, du), np.einsum('mpk,mqk->mpq', dv, dv)
    UV = np.einsum('mpk,mqk->mpq', du, dv)
    out = lambda p, q: p[:, :, None] * q[:, None, :]
    e = lambda s: s[:, None, None]
    M = (e(vv) * UU - out(av, av) + e(uu) * VV - out(bu, bu)
         + 2 * out(au, bv) - e(uv) * UV - out(av, bu)
         + 2 * out(bv, au) - e(uv) * UV.transpose(0, 2, 1) - out(bu, av)) / e(4 * A)
    s = ((vv[:, None] * au - uv[:, None] * av) + (uu[:, None] * bv - uv[:, None] * bu)) \
        / (4 * A)[:, None]
    M -= out(s, s) / e(A)
    i, j = np.repeat(F, 3, 1).ravel(), np.tile(F, (1, 3)).ravel()
    K = coo_matrix((M.ravel(), (i, j)), shape=(n, n)).tocsc()
    return K - diags((G * X).sum(1) * (D * D).sum(1), format='csc')


def stiffness(X, F):
    """Cotangent stiffness matrix (depends only on the conformal class of the mesh)."""
    n = len(X)
    u, v, uu, vv, uv, A = _edges(X, F)
    ca, cb, cc = uv / (4 * A), (uu - uv) / (4 * A), (vv - uv) / (4 * A)
    a, b, c = F.T
    i = np.concatenate([b, c, a, c, a, b])
    j = np.concatenate([c, b, c, a, b, a])
    w = np.concatenate([ca, ca, cb, cb, cc, cc])
    W = coo_matrix((w, (i, j)), shape=(n, n)).tocsc()
    return diags(np.asarray(W.sum(1)).ravel(), format='csc') - W


def mass(X, F, areas=None, lump=.5):
    """Average of consistent and lumped mass: fourth order on regular triangulations."""
    n = len(X)
    A = flat_areas(X, F) if areas is None else areas
    M = np.repeat(A[:, None], 9, 1) / 12 * np.array([2, 1, 1, 1, 2, 1, 1, 1, 2.])
    i, j = np.repeat(F, 3, 1).ravel(), np.tile(F, (1, 3)).ravel()
    C = coo_matrix((M.ravel(), (i, j)), shape=(n, n)).tocsc()
    d = np.bincount(F.ravel(), np.repeat(A / 3, 3), n)
    return (1 - lump) * C + lump * diags(d, format='csc')


def lumped(X, F):
    return np.bincount(F.ravel(), np.repeat(flat_areas(X, F) / 3, 3), len(X))


# ---------------------------------------------------------------- Newton's method for saddles

def killing(X, D):
    """Normal parts of the six rotation fields, as columns."""
    return np.stack([X[:, j] * D[:, i] - X[:, i] * D[:, j] for i, j in KILLING], 1)


def rotations(X, D, m):
    """Mass-orthonormal basis (as columns, multiplied by the mass) of the normal Killing fields."""
    U, s, _ = np.linalg.svd(np.sqrt(m)[:, None] * killing(X, D), full_matrices=False)
    return np.sqrt(m)[:, None] * U[:, s > 1e-3 * s[0]]


def residual(X, F, D=None, soft=None):
    """L2 norm of 2H on the complement of the rotations and along them; gradient; mass; basis.

    The rotational part vanishes for a smooth surface. On a mesh it is a discretization error,
    because rotations also move the vertices tangentially. `soft` (columns) are further normal
    fields to be treated like rotations.
    """
    D = normals(X, F) if D is None else D
    r = (area_gradient(X, F)[1] * D).sum(1)
    m = lumped(X, F)
    Z = rotations(X, D, m)
    if soft is not None and soft.shape[1]:
        Z = np.sqrt(m)[:, None] * np.linalg.qr(np.c_[Z, m[:, None] * soft]
                                               / np.sqrt(m)[:, None])[0]
    c = Z.T @ (r / m)
    q = r - Z @ c
    return math.sqrt((q * q / m).sum()), math.sqrt(c @ c), r, m, Z


def soft_modes(X, F, width):
    """Normal fields with Jacobi eigenvalue |sigma - 2| < width."""
    D = normals(X, F)
    M = mass(X, F) + mass(X, F, flat_areas(D, F))
    lam, U = near(stiffness(X, F), M, 24, 2.0)
    return U[:, abs(lam - 2) < width]


def bordered(K, Z, r):
    """The d with K d + Z mu = r and Z^T d = 0, for a symmetric K of any signature."""
    try:
        f = Factor(K)
    except ArithmeticError:                                # a pivot is almost zero
        B = bmat([[K, csc_matrix(Z)], [csc_matrix(Z.T), None]], format='csc')
        return splu(B).solve(np.concatenate([r, np.zeros(Z.shape[1])]))[:len(r)]
    A = f.solve(Z)
    d, mu, S = np.zeros(len(r)), np.zeros(Z.shape[1]), Z.T @ A
    for _ in range(2):                                     # the second round removes rounding errors
        y = f.solve(r - K @ d - Z @ mu)
        nu = np.linalg.solve(S, Z.T @ (y + d))
        d, mu = d + y - A @ nu, mu + nu
    return d


def newton(X, F, iters=40, tol=1e-11, step=.3, soft=0.0, verbose=False):
    """Newton's method for a minimal surface of any index. Returns (X, history of |2H|).

    With soft > 0 the displacement is kept orthogonal to the Jacobi modes with |sigma - 2| < soft.
    This is only legitimate when the start is symmetric and those modes are not, since the exact
    surface then has no component along them."""
    hist = []
    for _ in range(iters):
        D = normals(X, F)
        S = soft_modes(X, F, soft) if soft else None
        res, rot, r, m, Z = residual(X, F, D, S)
        hist.append(res)
        if verbose:
            print(f'   |2H| = {res:.3e}   rotational part {rot:.1e}')
        if res < tol or (len(hist) > 2 and res < 1e-8 and res > .3 * hist[-2]):
            break
        d = bordered(second_variation(X, F, D), Z, -r)
        t = min(1.0, step / max(abs(d).max(), 1e-300))
        while True:
            Y = unit(X + t * d[:, None] * D)
            new = residual(Y, F, None, S)[0]
            if new < res * 1.05 or t < 1e-3:
                break
            t /= 2
        if not np.isfinite(new) or t < 1e-3:
            raise FloatingPointError('Newton iteration did not converge')
        X = Y
    if hist[-1] > 1e-7:
        raise FloatingPointError('Newton iteration did not converge')
    return X, hist


def volume_flow(X, F, steps, tau):
    """Mean curvature flow at constant enclosed volume, by implicit steps of length tau.

    A mountain pass between two collapsing surfaces is unstable essentially in the direction that
    changes the volume, so blocking that direction turns the saddle search into a descent."""
    for _ in range(steps):
        D = normals(X, F)
        r = (area_gradient(X, F)[1] * D).sum(1)
        m = lumped(X, F)
        f = r - r.sum() / m.sum() * m
        h = math.sqrt(m.mean())
        d = -splu(diags(m / tau, format='csc') + stiffness(X, F)).solve(f)
        d -= (m @ d) / m.sum()
        X = unit(X + d[:, None] * D * min(1.0, 1.5 * h / max(abs(d).max(), 1e-300)))
    return X


def squared_gradient(X, F, iters=12, target=.25, damp=.02):
    """Levenberg-Marquardt descent of |H|^2: slower than Newton, but it approaches saddles of any
    index from further away. Used only to improve a starting surface."""
    mu = damp
    res = residual(X, F)[0]
    for _ in range(iters):
        D = normals(X, F)
        res, _, r, m, Z = residual(X, F, D)
        if res < target:
            break
        K = second_variation(X, F, D)
        W = diags(1 / m, format='csc')
        P = (K @ W @ K).tocsc()
        g = K @ ((r - Z @ (Z.T @ (r / m))) / m)
        for _ in range(8):
            d = -splu((P + mu * diags(m * P.diagonal().mean() / m.mean(), format='csc'))).solve(g)
            d *= min(1.0, .25 / max(abs(d).max(), 1e-300))
            Y = unit(X + d[:, None] * D)
            new = residual(Y, F)[0]
            if new < res:
                X, mu = Y, mu / 4
                break
            mu *= 4
        else:
            break
    return X, res


# ---------------------------------------------------------------- spectra

class Factor:
    """LDL^T factorization of a symmetric sparse matrix without pivoting: by CHOLMOD when
    scikit-sparse is installed, otherwise by SuperLU. `negative` counts the negative pivots, which
    by Sylvester's law is the number of negative eigenvalues."""

    def __init__(self, S, definite=False):
        S = S.tocsc()
        if ldl_factor is not None:
            f = ldl_factor(S, order='metis', supernodal_mode='auto' if definite else 'simplicial')
            self.solve, d = f.solve, None if definite else f.D.diagonal()
        else:
            f = splu(S, permc_spec='MMD_AT_PLUS_A', diag_pivot_thresh=0.0,
                     options=dict(SymmetricMode=True))
            if not np.array_equal(f.perm_r, f.perm_c):
                raise ArithmeticError('row pivoting occurred: the inertia count is not valid')
            self.solve, d = f.solve, f.U.diagonal()
        self.negative = None if d is None else int((d < 0).sum())
        b = np.random.default_rng(0).normal(size=S.shape[0])
        if abs(S @ self.solve(b) - b).max() > 1e-6:
            raise ArithmeticError('the factorization is inaccurate')


def spectrum(L, M, k, sigma=-.3):
    f, n = Factor(L - sigma * M, definite=True), L.shape[0]
    op = LinearOperator((n, n), matvec=f.solve, dtype=L.dtype)
    lam, U = eigsh(L, k, M, sigma=sigma, OPinv=op, which='LM', tol=1e-11)
    o = np.argsort(lam)
    return lam[o], U[:, o]


def inertia_perp(S, C, f=None):
    """Number of negative directions of S on the subspace {u : C^T u = 0} (C has full rank).
    `f` is the factorization of S if there is one already.

    The bordered matrix [[S, C], [C^T, 0]] has exactly rank(C) more negative eigenvalues than that,
    and its inertia is the inertia of S plus that of the Schur complement -C^T S^-1 C."""
    f = f or Factor(S)
    schur = -C.T @ f.solve(C)
    return int(f.negative + (np.linalg.eigvalsh(schur + schur.T) < 0).sum() - C.shape[1])


def laplace(X, F, k=12):
    """Low Laplace spectrum of the surface, separated from constants and coordinate functions.

    lam        lowest k eigenvalues
    coord      Rayleigh quotients of the coordinate functions (exactly 2 on a minimal surface)
    perp       lowest eigenvalue on the complement of 1, x1..x4, rescaled so that coord = 2
    violations number of directions orthogonal to 1, x1..x4 with Rayleigh quotient below 2. Yau's
               conjecture says 0. This is an exact inertia count for the mesh, with no tolerance.
               It means this only on minimal surfaces, where x1..x4 are eigenfunctions. If they
               make L - 2 M singular, the threshold is raised a little, which can only add some.
    """
    L, M = stiffness(X, F), mass(X, F)
    lam, U = spectrum(L, M, k)
    C = np.c_[np.ones(len(X)), X]
    C = C @ np.linalg.inv(np.linalg.cholesky(C.T @ (M @ C))).T
    q, _ = np.linalg.qr(U.T @ (M @ C))
    w, V = np.linalg.eigh(np.eye(k) - q @ q.T)
    V = V[:, w > .5]
    e, W = np.linalg.eigh(V.T @ (lam[:, None] * V))
    coord = np.linalg.eigvalsh(C[:, 1:].T @ (L @ C[:, 1:]))
    for below in (2, 2.0002, 2.0005, None):
        try:
            count = inertia_perp(L - below * M, M @ C)
            break
        except ArithmeticError:
            continue
    return dict(lam=lam, coord=coord, perp=e[0] * 2 / coord.mean(), fun=U @ (V @ W[:, 0]),
                violations=count)


def jacobi(X, F, k=0, wide=8):
    """Morse index and nullity of the area functional.

    With the unit normal N, |A|^2 is twice the area ratio of N to X, so the second variation is
    L - 2 (M_X + M_N). The rotations span six (or fewer) null directions; they are projected out,
    so `index` is an exact inertia count on their complement. `near` lists sigma - 2 for the
    remaining eigenvalues of L f = sigma (M_X + M_N) f closest to the threshold, about `wide` many,
    and `soft` is the smallest of them: the count is trustworthy when it is well above the mesh
    error."""
    D = normals(X, F)
    L, M = stiffness(X, F), mass(X, F) + mass(X, F, flat_areas(D, F))
    Z = killing(X, D)
    G = Z.T @ (M @ Z)
    w, V = np.linalg.eigh(G)
    Z = Z @ (V[:, w > 1e-4 * w[-1]] / np.sqrt(w[w > 1e-4 * w[-1]]))
    sig = np.linalg.eigvalsh(Z.T @ (L @ Z))
    s = sig.mean()
    f = Factor(L - s * M)
    out = dict(index=inertia_perp(L - s * M, M @ Z, f), killing=Z.shape[1])
    m = Z.shape[1] + wide
    lam, U = near(L, M, m, s, f)
    q, _ = np.linalg.qr(U.T @ (M @ Z))
    w, V = np.linalg.eigh(np.eye(m) - q @ q.T)
    e = np.linalg.eigvalsh(V[:, w > .5].T @ (lam[:, None] * V[:, w > .5])) * 2 / s
    out['near'] = e - 2
    out['soft'] = float(out['near'][np.argmin(abs(e - 2))])
    if k:
        out['sigma'], out['modes'] = spectrum(L, M, k)
    return out


def index_limit(a, b, ratio=2.0):
    """The index extrapolated to infinitely fine meshes. a and b are results of `jacobi` on two
    meshes, b being `ratio` times finer; the eigenvalues near the threshold converge like h^2.
    Returns (index, extrapolated sigma - 2 near the threshold)."""
    p, q = (o['index'] - int((o['near'] < 0).sum()) for o in (a, b))
    lo, hi = max(p, q), min(p + len(a['near']), q + len(b['near']))
    x, y = a['near'][lo - p:hi - p], b['near'][lo - q:hi - q]
    z = (ratio ** 2 * y - x) / (ratio ** 2 - 1)
    return lo + int((z < 0).sum()), z


def near(L, M, k, s, f=None):
    """The k eigenpairs of L u = lam M u closest to s. `f` is a factorization of L - s M."""
    f, n = f or Factor(L - s * M), L.shape[0]
    return eigsh(L, k, M, sigma=s, which='LM', tol=1e-10,
                 OPinv=LinearOperator((n, n), matvec=f.solve, dtype=float))


# ---------------------------------------------------------------- topology

def subdivide(X, F):
    """Every triangle is cut into four; the new vertices are midpoints on the sphere."""
    E = np.sort(np.concatenate([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]]), 1)
    E, i = np.unique(E, axis=0, return_inverse=True)
    a, b, c = i.reshape(3, -1) + len(X)
    f, g, h = F.T
    return unit(np.concatenate([X, X[E[:, 0]] + X[E[:, 1]]])), np.concatenate(
        [np.c_[f, a, c], np.c_[g, b, a], np.c_[h, c, b], np.c_[a, b, c]])


def folded(X, F):
    """Number of triangles whose normal points against the normal at one of their vertices."""
    a, b, c = X[F[:, 0]], X[F[:, 1]], X[F[:, 2]]
    w = cross4(a, b - a, c - a)
    return int((np.einsum('fk,fvk->fv', w, normals(X, F)[F]) < 0).any(1).sum())


def finer(X, F, soft=0.0):
    """The same minimal surface on the subdivided mesh. With soft > 0 the first Newton iteration
    leaves the soft modes alone (see `newton`), and only the second one is free."""
    X, F = subdivide(X, F)
    if soft:
        X = newton(X, F, soft=soft)[0]
    X = newton(X, F)[0]
    if folded(X, F):
        raise FloatingPointError('the refined mesh is folded')
    return X, F


def genus(F):
    e = np.unique(np.sort(np.concatenate([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]]), 1), axis=0,
                  return_counts=True)
    assert (e[1] == 2).all(), 'the mesh is not a closed surface'
    chi = len(np.unique(F)) - len(e[0]) + len(F)
    return (2 - chi) // 2


def crossings(X, F):
    """Number of (edge, triangle) crossings of the surface with itself; 0 means embedded.

    An edge pq meets a triangle abc in S^3 when a positive combination of p and q is a positive
    combination of a, b, c. Pairs that share a vertex are skipped."""
    from scipy.spatial import cKDTree
    E = np.unique(np.sort(np.concatenate([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]]), 1), axis=0)
    p, q = X[E[:, 0]], X[E[:, 1]]
    mid, half = (p + q) / 2, np.linalg.norm(p - q, axis=1) / 2
    cen = X[F].mean(1)
    rad = np.linalg.norm(X[F] - cen[:, None], axis=2).max(1)
    total = 0
    level = np.floor(np.log2(rad)).astype(int)
    for c in np.unique(level):                             # triangles of similar size together
        T = np.flatnonzero(level == c)
        tree, r = cKDTree(cen[T]), rad[T].max()
        for block in np.array_split(np.arange(len(E)), max(1, len(E) // 40000)):
            near_ = tree.query_ball_point(mid[block], half[block] + r)
            k = np.fromiter(map(len, near_), int, len(block))
            if not k.sum():
                continue
            e, t = np.repeat(block, k), T[np.concatenate([x for x in near_ if x]).astype(int)]
            f = F[t]
            ok = ((f != E[e, 0][:, None]) & (f != E[e, 1][:, None])).all(1)
            e, f = e[ok], f[ok]
            a, b, d = X[f[:, 0]], X[f[:, 1]], X[f[:, 2]]
            nu = cross4(a, b, d)
            s, u = (p[e] * nu).sum(1), (q[e] * nu).sum(1)
            ok = s * u < 0
            e, a, b, d, nu, s, u = (z[ok] for z in (e, a, b, d, nu, s, u))
            x = p[e] * abs(u)[:, None] + q[e] * abs(s)[:, None]
            w = [(cross4(x, b, d) * nu).sum(1), (cross4(a, x, d) * nu).sum(1),
                 (cross4(a, b, x) * nu).sum(1)]
            total += int(((w[0] > 0) & (w[1] > 0) & (w[2] > 0)).sum())
    return total
