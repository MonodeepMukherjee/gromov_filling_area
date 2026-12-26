"""The hemisphere spanned by a horizontal great circle in S^3 with the Hopf fibres stretched by lam.

As lam -> infinity the metrics converge to the Carnot-Caratheodory metric. The metric on the
hemisphere is round + (lam^2 - 1) tau^2, tau(p, w) = z w_x - x w_z in the coordinates (x, y, z).
Intrinsic distances come from Dijkstra on a sphere graph with long edges. eps is the profile error.
"""
import json

import numpy as np
from scipy.integrate import quad
from scipy.optimize import minimize
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra
from scipy.spatial import cKDTree

PI = np.pi


def area(lam):
    return quad(lambda y: PI * np.sqrt(1 + (lam ** 2 - 1) * (1 - y * y)), -1, 1)[0]


def points(n=3600, rim=180):
    i = np.arange(n) + .5
    z, ph = i / n, i * PI * (3 - 5 ** .5)
    r = np.sqrt(1 - z * z)
    a = 2 * PI * np.arange(rim) / rim
    return np.r_[np.c_[np.cos(a), np.sin(a), 0 * a], np.c_[r * np.cos(ph), r * np.sin(ph), z]]


def edges(P, rad):
    ij = cKDTree(P).query_pairs(rad, output_type="ndarray")
    A, B = P[ij[:, 0]], P[ij[:, 1]]
    om = np.arccos(np.clip((A * B).sum(1), -1, 1))[:, None]
    t = (np.polynomial.legendre.leggauss(4)[0] + 1) / 2
    w = np.polynomial.legendre.leggauss(4)[1] / 2
    tau2 = []
    for s in t:
        X = (np.sin((1 - s) * om) * A + np.sin(s * om) * B) / np.sin(om)
        V = (-np.cos((1 - s) * om) * A + np.cos(s * om) * B) * om / np.sin(om)
        tau2.append((X[:, 2] * V[:, 0] - X[:, 0] * V[:, 2]) ** 2)
    return ij, om[:, 0], np.array(tau2), w


P = points()
RIM, STEP = 180, 5
ij, om, tau2, w = edges(P, .26)
src = np.arange(0, RIM, STEP)


def dist(lam):
    L = (w[:, None] * np.sqrt(om ** 2 + (lam ** 2 - 1) * tau2)).sum(0)
    G = coo_matrix((L, (ij[:, 0], ij[:, 1])), shape=(len(P),) * 2).tocsr()
    return dijkstra(G, directed=False, indices=src)


round_d = np.arccos(np.clip(P[src] @ P.T, -1, 1))
D1 = dist(1.)
graph_err = float((D1 - round_d).max())
print("graph error on the round hemisphere", graph_err)


def profile_error(D, k):
    """min over points a of the closed hemisphere of max_x |D(x, k) - d(x, a)|."""
    def f(q):
        r = np.hypot(*q)
        a = np.array([*(np.sin(r) * q / r), np.cos(r)]) if r else np.array([0, 0, 1.])
        pen = max(0, r - PI / 2) * 10
        return np.abs(D[:, k] - np.arccos(np.clip(P[src] @ a, -1, 1))).max() + pen
    th = np.arccos(np.clip(P[k, 2], -1, 1)); ph = np.arctan2(P[k, 1], P[k, 0])
    q0 = th * np.array([np.cos(ph), np.sin(ph)])
    return min(f(q0), minimize(f, q0, method="Nelder-Mead", options={"xatol": 1e-6, "fatol": 1e-7}).fun)


rng = np.random.default_rng(0)
sample = np.r_[rng.choice(np.arange(RIM, len(P)), 250, replace=False), [len(P) - 1]]
rows = []
for lam in (1., 1.02, 1.05, 1.1, 1.2, 1.5, 2, 3, 5, 10):
    D = dist(lam)
    e = max(profile_error(D, k) for k in sample)
    rim_gap = float((D[:, :RIM] - round_d[:, :RIM]).min())
    rows.append({"lam": lam, "area": area(lam), "eps": float(e), "rim_gap": rim_gap})
    print(rows[-1], flush=True)
curve = [[float(l), area(l)] for l in np.geomspace(1, 30, 60)]
json.dump({"graph_error": graph_err, "rows": rows, "curve": curve},
          open("results/metric_structures/berger.json", "w"), indent=1)
