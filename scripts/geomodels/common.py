"""Shared engine for the geometric-model attacks on Gromov's filling area conjecture.

Reduction.  Gluing antipodal boundary points of a genus-g filling M of the 2*pi circle gives
a closed non-orientable N = M/~ with chi(N) = 1 - 2g (ODD), Area(N) = Area(M), in which every
orientation-reversing loop has length >= pi.  So the conjecture follows from

    (*)   rho(N) := Area(N) / ((2/pi) * sys_rev(N)^2) >= 1   for closed N with chi(N) odd,

with equality for the round RP^2.  Upstairs, on the orientation cover (X, tau),
sys_rev(N) = min_x d(x, tau x) and Area(X) = 2 Area(N).

Direction of the numerical error.  Graph distances over-estimate polyhedral distances, and
minimising over finitely many x over-estimates the minimum, so sys_rev is over-estimated and
the printed rho is a LOWER estimate for the triangulated surface.  rho >= 1 in floating point
is therefore evidence for (*), not a proof; it is not interval arithmetic.
"""
import json
import math
import os

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra

PI = math.pi
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
RES = os.path.join(ROOT, "results", "geomodels")
VIS = os.path.join(ROOT, "visualizations", "geomodels")


def rho(area_N, sys_rev):
    return area_N / ((2 / PI) * sys_rev ** 2)


def heron(l):
    a, b, c = np.sort(l, axis=1).T[::-1]
    q = (a + (b + c)) * (c - (a - b)) * (c + (a - b)) * (a + (b - c))
    return 0.25 * np.sqrt(np.maximum(q, 0))


def graph(n, i, j, w):
    """Symmetric csr graph keeping the SHORTEST of parallel edges."""
    a, b = np.minimum(i, j), np.maximum(i, j)
    o = np.lexsort((w, b, a))
    a, b, w = a[o], b[o], np.maximum(w[o], 1e-12)
    keep = np.r_[True, (a[1:] != a[:-1]) | (b[1:] != b[:-1])] & (a != b)
    a, b, w = a[keep], b[keep], w[keep]
    return coo_matrix((np.r_[w, w], (np.r_[a, b], np.r_[b, a])), shape=(n, n)).tocsr()


def edges_of(F):
    """Unique edges E (m x 2) and, per face, the index of edges 01, 12, 20."""
    e = np.sort(np.stack([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]], 1).reshape(-1, 2), axis=1)
    E, inv = np.unique(e, axis=0, return_inverse=True)
    return E, inv.reshape(-1, 3)


def euler(nv, F):
    return nv - len(edges_of(F)[0]) + len(F)


def steiner(nv, F, L, k):
    """Graph with k Steiner points per edge; L[f] = lengths of edges 01, 12, 20 of face f."""
    E, fe = edges_of(F)
    t = np.arange(1, k + 1) / (k + 1)
    x = (L[:, 0] ** 2 + L[:, 2] ** 2 - L[:, 1] ** 2) / (2 * L[:, 0])
    y = np.sqrt(np.maximum(L[:, 2] ** 2 - x ** 2, 0))
    z = np.zeros_like(x)
    P = np.stack([np.stack([z, z], 1), np.stack([L[:, 0], z], 1), np.stack([x, y], 1)], 1)
    ids, pos, side = [], [], []
    for s in range(3):
        a, b = s, (s + 1) % 3
        ids.append(F[:, a]); pos.append(P[:, a]); side.append({s, (s + 2) % 3})
        flip = F[:, a] > F[:, b]
        for m in range(k):
            mm = np.where(flip, k - 1 - m, m)
            ids.append(nv + fe[:, s] * k + mm)
            pos.append(P[:, a] + t[m] * (P[:, b] - P[:, a])); side.append({s})
    I, J, W = [], [], []
    for p in range(len(ids)):
        for q in range(p):
            common = side[p] & side[q]
            if common and abs(p - q) not in (1, len(ids) - 1):
                continue
            I.append(ids[p]); J.append(ids[q])
            W.append(np.linalg.norm(pos[p] - pos[q], axis=1))
    n = nv + k * len(E)
    return graph(n, np.concatenate(I), np.concatenate(J), np.concatenate(W)), E


def displacement(G, tau, src, batch=16, net=160, refine=4):
    """Approximate min over x in src of d(x, tau x); returns (value, argmin).

    A random net of sources is searched first, skipping y whenever 2-Lipschitz continuity of
    x -> d(x, tau x) excludes it, then `refine` rounds search the neighbours of the best point.
    Skipped sources can only make the result too LARGE, i.e. rho too small (conservative).
    """
    src = np.array(src)
    ins = np.zeros(G.shape[0], bool)
    ins[src] = True
    todo = src if len(src) <= net else np.random.default_rng(0).choice(src, net, replace=False)
    lb = np.zeros(len(todo))
    best, arg = np.inf, -1
    alive = np.arange(len(todo))
    while len(alive):
        pick = alive[np.argsort(lb[alive], kind="stable")[:batch]]
        b = todo[pick]
        D = dijkstra(G, indices=b)
        d = D[np.arange(len(b)), tau[b]]
        m = int(np.argmin(d))
        if d[m] < best:
            best, arg = float(d[m]), int(b[m])
        lb = np.maximum(lb, (d[:, None] - 2 * D[:, todo]).max(0))
        lb[pick] = np.inf
        alive = np.flatnonzero(lb < best * (1 - 1e-9))
    for _ in range(refine if len(src) > net else 0):
        near = dijkstra(G, indices=arg, limit=best / 4)
        c = np.flatnonzero(np.isfinite(near) & ins)
        c = c[np.argsort(near[c])][1:]
        c = np.unique(np.r_[c[:batch // 2], c[::max(1, len(c) // (batch // 2))]])
        if not len(c):
            break
        d = dijkstra(G, indices=c, limit=best)[np.arange(len(c)), tau[c]]
        m = int(np.argmin(d))
        if d[m] >= best:
            break
        best, arg = float(d[m]), int(c[m])
    return best, arg


def path(G, a, b):
    _, pr = dijkstra(G, indices=a, return_predecessors=True)
    p = [b]
    while p[-1] != a:
        p.append(int(pr[p[-1]]))
    return p[::-1]


def antipodal_perm(P):
    """Vertex permutation induced by P -> -P (exact up to rounding)."""
    from scipy.spatial import cKDTree
    d, t = cKDTree(P).query(-P)
    assert d.max() < 1e-6, d.max()
    assert (t[t] == np.arange(len(P))).all()
    return t


def marching(P, T, f, project=None):
    """Zero set of values f on tetrahedra T with vertices P.  Returns vertices, triangles."""
    s = f[T] > 0
    c = s.sum(1)
    keys, tri = [], []

    def ek(t, a, b):
        i, j = t[np.arange(len(t)), a], t[np.arange(len(t)), b]
        return np.minimum(i, j).astype(np.int64) * len(P) + np.maximum(i, j)
    for one, sel in ((True, c == 1), (False, c == 3)):
        t = T[sel]
        a = np.argmax(s[sel] == one, axis=1)
        o = np.array([[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]])[a]
        tri.append(np.stack([ek(t, a, o[:, m]) for m in range(3)], 1))
    t = T[c == 2]
    o = np.argsort(~s[c == 2], axis=1, kind="stable")
    q = [ek(t, o[:, 0], o[:, 2]), ek(t, o[:, 0], o[:, 3]), ek(t, o[:, 1], o[:, 3]),
         ek(t, o[:, 1], o[:, 2])]
    # centrally symmetric choice of diagonal is irrelevant for the antipode of vertices
    tri += [np.stack([q[0], q[1], q[2]], 1), np.stack([q[0], q[2], q[3]], 1)]
    keys = np.concatenate(tri)
    u, F = np.unique(keys, return_inverse=True)
    F = F.reshape(-1, 3)
    i, j = u // len(P), u % len(P)
    w = (f[i] / (f[i] - f[j]))[:, None]
    V = (1 - w) * P[i] + w * P[j]
    return (project(V) if project else V), F


def components(nv, F):
    from scipy.sparse.csgraph import connected_components
    E = edges_of(F)[0]
    return connected_components(coo_matrix((np.ones(len(E)), E.T), shape=(nv, nv)))[0]


def save_json(name, obj):
    os.makedirs(RES, exist_ok=True)
    with open(os.path.join(RES, name + ".json"), "w") as h:
        json.dump(obj, h, indent=1, default=float)


# ---------------------------------------------------------------- plotting
BLUE, ORANGE, AQUA = "#257de0", "#f47230", "#00b894"
INK, INK2, GRID, SURF = "#191919", "#666666", "#e7e7e7", "#ffffff"


def plt_setup():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({
        "figure.facecolor": SURF, "axes.facecolor": SURF, "savefig.facecolor": SURF,
        "axes.spines.top": False, "axes.spines.right": False, "axes.edgecolor": "#c2c2c2",
        "axes.labelcolor": INK2, "xtick.color": INK2, "ytick.color": INK2,
        "text.color": INK, "axes.titlesize": 11, "axes.titlelocation": "left",
        "font.size": 9.5, "axes.grid": True, "grid.color": GRID, "grid.linewidth": 0.6,
        "axes.axisbelow": True, "lines.linewidth": 2, "legend.frameon": False})
    return plt


def bound_line(ax, text="conjectured bound ρ = 1", x=0.99, ha="right"):
    ax.axhline(1, color=INK, lw=1.2, ls=(0, (5, 3)))
    ax.text(x, 1, text, transform=ax.get_yaxis_transform(), ha=ha, va="bottom",
            fontsize=8.5, color=INK2)


def surf3d(ax, V, F, c=None, cmap=None, color=BLUE, alpha=1.0, lim=None):
    from mpl_toolkits.mplot3d.art3d import Poly3DCollection
    import matplotlib.pyplot as plt
    T = V[F]
    n = np.cross(T[:, 1] - T[:, 0], T[:, 2] - T[:, 0])
    n /= np.linalg.norm(n, axis=1, keepdims=True) + 1e-15
    sh = 0.45 + 0.55 * np.abs(n @ np.array([0.35, -0.5, 0.79]))
    if c is None:
        base = np.tile(matplotlib_rgb(color), (len(F), 1))
    else:
        lo, hi = np.percentile(c, [1, 99])
        base = plt.get_cmap(cmap or "Blues")(0.15 + 0.8 * np.clip((c - lo) / (hi - lo + 1e-12),
                                                                0, 1))[:, :3]
    col = np.c_[base * sh[:, None], np.full(len(F), alpha)]
    ax.add_collection3d(Poly3DCollection(T, facecolors=col, edgecolors="none"))
    m = lim or np.abs(V).max()
    ax.set_xlim(-m, m); ax.set_ylim(-m, m); ax.set_zlim(-m, m)
    ax.set_box_aspect((1, 1, 1)); ax.set_axis_off()


def matplotlib_rgb(c):
    import matplotlib.colors as mc
    return np.array(mc.to_rgb(c))


def save_fig(fig, name):
    import matplotlib.pyplot as plt
    os.makedirs(VIS, exist_ok=True)
    fig.savefig(os.path.join(VIS, name + ".png"), dpi=200, bbox_inches="tight")
    plt.close(fig)
