"""Geometry of the equivariant distance map Phi = (d(p_k, .) - d(p_k', .))_k, k < n.

We use g = (Phi + pi) / 2, whose entries are 1-Lipschitz and equal d(p_k, .) on the rim, and
w_i = (n / pi)(g_i - g_{i+1}) with g_n = pi - g_0.  Every filling lands in the cube |w_i| <= 1.
A 2-form is a skew matrix B: omega = sum_{i<j} B_ij dg_i dg_j.  (d Phi_i d Phi_j = 4 dg_i dg_j.)
The admissible Jacobians are the pairs with |dg_i| <= 1, for every i.
"""
import numpy as np

PI = np.pi


def pairs(n):
    return np.triu_indices(n, 1)


def w_to_g(w):
    """Cube coordinates -> g.  2 u_0 = sum w and u_j = u_0 - sum_{i<j} w_i."""
    w = np.asarray(w, float)
    n = w.shape[-1]
    c = np.cumsum(w, -1)
    u = c[..., -1:] / 2 - np.concatenate([np.zeros_like(c[..., :1]), c[..., :-1]], -1)
    return PI / 2 + PI / n * u


def rim(n, s):
    """g on the rim point s (array)."""
    p = PI * np.arange(n) / n
    return np.abs((np.asarray(s)[..., None] - p + PI) % (2 * PI) - PI)


def rim_w(n, s):
    g = rim(n, s)
    return n / PI * (g - np.concatenate([g[..., 1:], PI - g[..., :1]], -1))


def skew(b, n):
    i, j = pairs(n)
    B = np.zeros(b.shape[:-1] + (n, n))
    B[..., i, j] = b
    B[..., j, i] = -b
    return B


def comass(b, n, starts=24, sweeps=60, seed=0):
    """max over unit vectors e^{i t_k} of sum b_ij sin(t_j - t_i): (value, angles, upper bound).

    The value comes from coordinate ascent.  The upper bound is a certificate: with the
    Hermitian matrix H = -i B and any diagonal D, x* H x / 2 <= (tr D + n max(0, -l)) / 2, where
    l is the least eigenvalue of D - H.
    """
    b = np.atleast_2d(b)
    rng = np.random.default_rng(seed)
    B = skew(b, n)
    m = len(b)
    x = np.exp(1j * rng.uniform(0, 2 * PI, (m, starts, n)))
    # the top eigenvector is a good start
    x[:, 0] = np.linalg.eigh(-1j * B)[1][..., -1]
    x[:, 0] /= np.maximum(np.abs(x[:, 0]), 1e-12)
    x[:, 0][np.abs(x[:, 0]) < .5] = 1
    for _ in range(sweeps):
        for k in range(n):
            y = -1j * np.einsum("mj,msj->ms", B[:, k], x)
            a = np.abs(y)
            x[:, :, k] = np.where(a > 1e-14, y / np.maximum(a, 1e-14), x[:, :, k])
    y = -1j * np.einsum("mij,msj->msi", B, x)
    v = np.einsum("msi,msi->ms", x.conj(), y).real / 2
    k = v.argmax(1)
    r = np.arange(m)
    X, D = x[r, k], np.abs(y[r, k])
    S = np.einsum("mi,ij->mij", D, np.eye(n)) + 1j * B
    low = np.linalg.eigvalsh(S)[:, 0]
    return v[r, k], np.angle(X), (D.sum(1) + n * np.maximum(0, -low)) / 2


def sdp_comass(b, n):
    """Semidefinite bound min tr(D)/2 with D + i B >= 0, for one 2-form b.

    Returns a certified upper bound on the comass and a vector c with c.b' <= bound(b') for every
    b' and equality (up to solver error) at b, i.e. a cutting plane.
    """
    import clarabel
    from scipy.sparse import csc_matrix
    N = 2 * n
    col = [(i, j) for j in range(N) for i in range(j + 1)]          # upper triangle by columns
    num = {p: k for k, p in enumerate(col)}
    I, J = pairs(n)
    A = csc_matrix((-np.ones(N), ([num[i, i] for i in range(N)], np.r_[:n, :n])), (len(col), n))
    # upper right block of [[D, -B], [B, D]]
    Q = np.zeros((len(col), len(I)))
    for k, (i, j) in enumerate(zip(I, J)):
        Q[num[i, n + j], k] = -2**.5
        Q[num[j, n + i], k] = 2**.5
    o = clarabel.DefaultSettings()
    o.verbose = False
    o.max_threads = 1
    r = clarabel.DefaultSolver(csc_matrix((n, n)), np.full(n, .5), A, Q @ b,
                               [clarabel.PSDTriangleConeT(N)], o).solve()
    D = np.array(r.x)
    low = np.linalg.eigvalsh(np.diag(D) + 1j * skew(b, n))[0]
    return (D.sum() + n * max(0, -low)) / 2, -np.array(r.z) @ Q


def triples(n):
    return np.array([(i, j, k) for i in range(n) for j in range(i + 1, n)
                     for k in range(j + 1, n)]).T


def gauge(A, n, grad=False):
    """Least Riemannian area with all |dg_k| <= 1 of a flat piece with bivector A (m, n(n-1)/2).

    By John's theorem it is sup_l 2 sqrt(sum_{i<j} l_i l_j A_ij^2) over the simplex: a supremum of
    Euclidean norms, hence convex in A.  At most 3 weights are needed.  For one triple the
    value is the diameter of the smallest disc round a triangle with sides |A_ij|, |A_jk|, |A_ik|.
    """
    block = max(1, 4_000_000 // n**3)
    if not grad and len(A) > block:
        return np.concatenate([gauge(A[k:k + block], n) for k in range(0, len(A), block)])
    P = A * A
    if n == 2:
        return (np.abs(A[:, 0]), np.sign(A)) if grad else np.abs(A[:, 0])
    num = np.zeros((n, n), int)
    num[pairs(n)] = np.arange(n * (n - 1) // 2)
    i, j, k = triples(n)
    e = np.stack([num[i, j], num[j, k], num[i, k]])
    p, q, r = P[:, e[0]], P[:, e[1]], P[:, e[2]]
    top = np.maximum(np.maximum(p, q), r)
    acute = p + q + r > 2 * top * (1 + 1e-13)
    S = 2 * (p * q + q * r + r * p) - p * p - q * q - r * r
    S1 = np.where(acute, S, 1)
    D2 = np.where(acute, 4 * p * q * r / S1, top)
    c = D2.argmax(1)
    m = np.arange(len(A))
    val = np.sqrt(D2[m, c])
    if not grad:
        return val
    g = np.zeros_like(A)
    p, q, r, S, on = p[m, c], q[m, c], r[m, c], S1[m, c], acute[m, c]
    big = np.stack([p, q, r]).argmax(0)
    for t, (x, y, z) in enumerate(((p, q, r), (q, r, p), (r, p, q))):
        d = np.where(on, 4 * y * z / S - 4 * x * y * z / S**2 * 2 * (y + z - x), big == t)
        ix = e[t, c]
        g[m, ix] += d * A[m, ix] / np.maximum(val, 1e-300)
    return val, g


def bivector(E):
    i, j = pairs(E.shape[1])
    return E[:, i, 0] * E[:, j, 1] - E[:, j, 0] * E[:, i, 1]


def hemisphere_density(n, r, t):
    """Density (<= 1) of the image of the round hemisphere at polar angle r, longitude t."""
    d = PI * np.arange(n) / n - t[..., None]
    a = np.arctan2(np.sin(d), np.cos(r)[..., None] * np.cos(d))
    E = np.stack([np.cos(a), np.sin(a)], -1).reshape(-1, n, 2)
    return gauge(bivector(E), n).reshape(r.shape)


def hemisphere_ceiling(n, kr=160, kt=24):
    g, wg = np.polynomial.legendre.leggauss(kr)
    s, ws = (g + 1) / 2, wg / 2
    r, wr = PI / 2 * (1 - s**3), PI / 2 * 3 * s**2 * ws
    h, wh = np.polynomial.legendre.leggauss(kt)
    t, wt = (h + 1) * PI / (4 * n), wh * PI / (4 * n)
    R, T = np.meshgrid(r, t, indexing="ij")
    return 4 * n * (hemisphere_density(n, R, T) * np.sin(R) * wr[:, None] * wt).sum()
