"""3D models of the cheapest constant-curvature fillings: meshes with the true edge lengths, relaxed
in space. Hyperbolic surfaces of this size have no smooth isometric embedding we could write down,
so the models are approximate; the remaining stretch is reported."""
import json
import sys

import numpy as np
from scipy.optimize import minimize
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra
from scipy.sparse.linalg import eigsh

from cover import best, frames
from hexagons import go, positions

PI = np.pi


def lor(a, b):
    return -a[..., 0] * b[..., 0] + (a[..., 1:] * b[..., 1:]).sum(-1)


def build(g, n=14):
    """Triangulated surface: vertex ids welded along seams, target edge lengths, rim coordinate."""
    r, mate, d = best(g); a, A, Sm, _ = frames(mate, d); s, L = positions(mate, a); k = L / 2 / PI
    H = len(mate) // 3; key = {}; parent = []; P = []; col = []; plan = []; hexid = []
    up = np.array([[0, 0], [1, 0], [.5, np.sqrt(3) / 2]])

    def find(i):
        while parent[i] != i:
            i = parent[i]
        return i

    def vert(name, p, h, q):
        if name not in key:
            key[name] = len(parent); parent.append(key[name]); P.append(p); hexid.append(h)
            plan.append(q)
        return key[name]

    tris = []
    for h in range(H):
        sg = 1 if h == 0 else -1
        c = sum(A[3 * h + j][:, 0] + Sm[3 * h + j][:, 0] for j in range(3)); c /= np.sqrt(-lor(c, c))
        cp = up.mean(0) * sg
        for side in range(6):
            q = 3 * h + side // 2; F = (Sm if side % 2 else A)[q]; ln = (d if side % 2 else a)[q]
            i, j = side // 2, (side // 2 + 1) % 3; o = (side // 2 + 2) % 3; t = .22
            e0 = up[i] + t * (up[o] - up[i]) if side % 2 == 0 else up[i] + t * (up[j] - up[i])
            e1 = up[i] + t * (up[j] - up[i]) if side % 2 == 0 else up[j] + t * (up[i] - up[j])
            ids = {}
            for lv in range(n + 1):
                for m in range(lv + 1):
                    f = m / lv if lv else 0
                    G = F.copy(); go(G, f * ln); e = G[:, 0]; D = np.arccosh(max(-lor(c, e), 1))
                    p = (np.sinh((1 - lv / n) * D) * c + np.sinh(lv / n * D) * e) / np.sinh(D)
                    w = cp + lv / n * (sg * (e0 + f * (e1 - e0)) - cp)
                    if lv == 0:
                        nm = (h, "c")
                    elif m in (0, lv):
                        nm = (h, "ray", (side + (m > 0)) % 6, lv)
                    else:
                        nm = (h, side, lv, m)
                    ids[lv, m] = vert(nm, p, h, w)
            for lv in range(n):
                for m in range(lv + 1):
                    tris.append((ids[lv, m], ids[lv + 1, m], ids[lv + 1, m + 1]))
                    if m < lv:
                        tris.append((ids[lv, m], ids[lv + 1, m + 1], ids[lv, m + 1]))
    T = np.array(tris); P = np.array(P); hexid = np.array(hexid)
    E = np.concatenate([T[:, [0, 1]], T[:, [1, 2]], T[:, [2, 0]]])
    ln = np.arccosh(np.maximum(-lor(P[E[:, 0]], P[E[:, 1]]), 1)) / k

    def seam_pt(c, m):
        h, side = c // 3, 2 * (c % 3) + 1
        return key[(h, "ray", (side + (m > 0)) % 6, n)] if m in (0, n) else key[(h, side, n, m)]

    for c in range(len(mate)):
        for m in range(n + 1):
            i, j = find(seam_pt(c, m)), find(seam_pt(mate[c], n - m))
            parent[max(i, j)] = min(i, j)
    root = np.array([find(i) for i in range(len(parent))]); _, new = np.unique(root, return_inverse=True)
    nv = new.max() + 1; first = np.zeros(nv, int); first[new[::-1]] = np.arange(len(new))[::-1]
    tw = new[T]; ew = np.sort(new[E], 1); u, idx = np.unique(ew, axis=0, return_index=True)
    cnt = np.unique(ew, axis=0, return_counts=True)[1]
    assert nv - len(u) + len(T) == 1 - 2 * g and set(cnt) == {1, 2}
    return dict(T=tw, Traw=T, E=u, L=ln[idx], rim=u[cnt == 1], P=P, plan=np.array(plan)[first],
                nv=nv, area=r["area"], K=r["K"], hexid=hexid)


def relax(M, X, bend=(3., .3, .03), it=1500):
    """Minimise the membrane energy sum_t A_t |F^T F - I|^2 (F: flat target triangle -> space) plus
    a small, decreasing bending term. Returns the shape and the strain of its triangles."""
    T, n = M["T"], M["nv"]; L = {tuple(e): l for e, l in zip(M["E"], M["L"])}
    side = np.array([[L[tuple(sorted((t[a], t[b])))] for a, b in ((0, 1), (0, 2), (1, 2))] for t in T])
    x = (side[:, 0] ** 2 + side[:, 1] ** 2 - side[:, 2] ** 2) / 2 / side[:, 0]
    y = np.sqrt(np.maximum(side[:, 1] ** 2 - x ** 2, 1e-12)); A = side[:, 0] * y / 2
    inv = np.zeros((len(T), 2, 2))          # inverse of [[side, x], [0, y]]
    inv[:, 0, 0] = 1 / side[:, 0]; inv[:, 0, 1] = -x / side[:, 0] / y; inv[:, 1, 1] = 1 / y
    lap = np.concatenate([M["E"], M["E"][:, ::-1]])
    W = coo_matrix((np.ones(len(lap)), lap.T), (n, n)).tocsr()
    inner = np.ones(n, bool); inner[M["rim"].ravel()] = False
    deg = np.asarray(W.sum(1)).ravel()[:, None]; cell = A.sum() / n

    def strain(Y):
        F = np.stack([Y[T[:, 1]] - Y[T[:, 0]], Y[T[:, 2]] - Y[T[:, 0]]], -1) @ inv
        return F, F.transpose(0, 2, 1) @ F - np.eye(2)

    def f(z, b):
        Y = z.reshape(-1, 3); F, E = strain(Y); G = np.zeros_like(Y)
        g = 4 * A[:, None, None] * (F @ E) @ inv.transpose(0, 2, 1)
        np.add.at(G, T[:, 1], g[:, :, 0]); np.add.at(G, T[:, 2], g[:, :, 1])
        np.add.at(G, T[:, 0], -g.sum(-1))
        R = (Y - W @ Y / deg) * inner[:, None]; w = b / cell
        G += 2 * w * (R - W.T @ (R / deg))
        return (A * (E ** 2).sum((1, 2))).sum() + w * (R ** 2).sum(), G.ravel()

    for b in bend:
        X = minimize(f, X.ravel(), (b,), jac=True, method="L-BFGS-B",
                     options=dict(maxiter=it, maxcor=20, maxfun=3 * it)).x.reshape(-1, 3)
    sv = np.linalg.svd(strain(X)[0], compute_uv=False) - 1
    return X, float(np.sqrt((A[:, None] * sv ** 2).sum() / 2 / A.sum())), float(np.abs(sv).max())


def start(g, M):
    if g == 1:                              # torus of revolution with a hole, from the flat plan
        uv = M["plan"] @ np.linalg.inv(np.array([[1, 0], [.5, np.sqrt(3) / 2]])) * 2 * PI
        R, r = 1.5, .8; u, v = uv.T
        return np.c_[(R + r * np.cos(v)) * np.cos(u), (R + r * np.cos(v)) * np.sin(u), r * np.sin(v)]
    E = M["E"]; W = coo_matrix((M["L"], E.T), (M["nv"],) * 2)
    D = dijkstra(W, directed=False); J = np.eye(len(D)) - 1 / len(D)
    w, V = eigsh(-.5 * J @ D ** 2 @ J, 3, which="LA", v0=np.random.default_rng(0).normal(size=len(D)))
    return V * np.sqrt(w)


if __name__ == "__main__":
    g = int(sys.argv[1]); M = build(g, 20 if g == 1 else 18)
    X, rms, mx = relax(M, start(g, M), (3., .3, .03) if g == 1 else (3., .3, .03, .005), 1000)
    np.savez_compressed(f"results/spin_scalar/model_g{g}.npz", X=X, T=M["T"], Traw=M["Traw"],
                        P=M["P"], rim=M["rim"], hexid=M["hexid"], rms=rms, max=mx)
    P = X[M["T"]]; ar = .5 * np.linalg.norm(np.cross(P[:, 1] - P[:, 0], P[:, 2] - P[:, 0]), axis=1)
    json.dump(dict(genus=g, strain_rms=rms, strain_max=mx, model_area=float(ar.sum()),
                   true_area=M["area"]), open(f"results/spin_scalar/model_g{g}.json", "w"), indent=1)
    print(g, "vertices", M["nv"], "strain rms", rms, "max", mx, "area", ar.sum(), M["area"])
