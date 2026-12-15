import os, json, numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve
from concurrent.futures import ProcessPoolExecutor

def cot_laplacian(V, F):
    v0, v1, v2 = V[F[:, 0]], V[F[:, 1]], V[F[:, 2]]
    e0, e1, e2 = v2 - v1, v0 - v2, v1 - v0
    cot = lambda a, b: np.sum(a * b, 1) / np.maximum(np.abs(a[:, 0]*b[:, 1] - a[:, 1]*b[:, 0]), 1e-14)
    w = 0.5 * np.vstack([cot(-e2, e1), cot(-e0, e2), cot(-e1, e0)])
    I, J = np.vstack([F[:, 0], F[:, 1], F[:, 2]]), np.vstack([F[:, 1], F[:, 2], F[:, 0]])
    rows = np.concatenate([I.ravel(), J.ravel(), I.ravel(), J.ravel()])
    cols = np.concatenate([I.ravel(), J.ravel(), J.ravel(), I.ravel()])
    vals = np.concatenate([w.ravel(), w.ravel(), -w.ravel(), -w.ravel()])
    return coo_matrix((vals, (rows, cols)), shape=(len(V), len(V))).tocsr()

def build_mesh(g, nr=24, na=128):
    t = np.linspace(0, 1, nr + 1)[:, None]
    th = np.linspace(0, 2*np.pi, na, endpoint=False)[None, :]
    c, s = np.cos(th), np.sin(th)
    if g == 0:
        r = t * np.ones_like(th)
    elif g == 1:
        r = (1 - t)*0.28 + t*(1.0 / np.maximum(np.abs(c), np.abs(s)))
    else:
        rv = np.sqrt(np.sqrt(2.0) - 1.0)
        sec = ((th + np.pi/8) % (np.pi/4)) - np.pi/8
        r = (1 - t)*0.22 + t*(rv * np.cos(np.pi/8) / np.cos(sec))

    V = np.column_stack([(r*c).ravel(), (r*s).ravel()])
    idx = np.arange((nr + 1) * na).reshape(nr + 1, na)
    i0, i1 = idx[:-1], np.roll(idx[:-1], -1, axis=1)
    j0, j1 = idx[1:], np.roll(idx[1:], -1, axis=1)
    F = np.vstack([np.column_stack([i0.ravel(), j0.ravel(), j1.ravel()]),
                   np.column_stack([i0.ravel(), j1.ravel(), i1.ravel()])])

    parent = np.arange(len(V))
    def union(a, b):
        while parent[a] != a: parent[a] = parent[parent[a]]; a = parent[a]
        while parent[b] != b: parent[b] = parent[parent[b]]; b = parent[b]
        if a != b: parent[b] = a

    if g == 0:
        for k in idx[0, 1:]: union(idx[0, 0], k)
        bnd = idx[-1]
    elif g == 1:
        outer = idx[-1]
        for a in range(na):
            for b in range(a + 1, na):
                xa, ya = V[outer[a]]; xb, yb = V[outer[b]]
                if (abs(xa+xb)<1e-6 and abs(abs(xa)-1)<1e-6 and abs(ya-yb)<1e-6) or \
                   (abs(ya+yb)<1e-6 and abs(abs(ya)-1)<1e-6 and abs(xa-xb)<1e-6) or \
                   (abs(abs(xa)-1)<1e-6 and abs(abs(ya)-1)<1e-6 and abs(abs(xb)-1)<1e-6 and abs(abs(yb)-1)<1e-6):
                    union(outer[a], outer[b])
        bnd = idx[0]
    else:
        outer, step = idx[-1], na // 8
        corners = [outer[(k*step - step//2) % na] for k in range(8)]
        for k in corners[1:]: union(corners[0], k)
        for k in range(4):
            sa, sb = (k*step - step//2) % na, ((k+4)*step - step//2) % na
            for p in range(1, step): union(outer[(sa+p)%na], outer[(sb+step-p)%na])
        bnd = idx[0]

    for k in range(len(parent)):
        r_k = k
        while parent[r_k] != r_k: r_k = parent[r_k]
        parent[k] = r_k
    return V, parent[F], bnd, th.ravel()

def run_case(task):
    g, n = task
    V, F, bnd, b_ang = build_mesh(g)
    L = cot_laplacian(V, F)
    probes = np.linspace(0, 2*np.pi, n, endpoint=False)
    diff = np.abs(b_ang[:, None] - probes[None, :])
    g_bnd = np.minimum(diff, 2*np.pi - diff)

    is_bnd = np.zeros(len(V), dtype=bool); is_bnd[bnd] = True
    free = np.where((~is_bnd) & (np.array(L.diagonal()) > 1e-12))[0]
    u = np.zeros((len(V), n))
    u[bnd], u[free] = g_bnd, spsolve(L[free][:, free], -L[free][:, bnd] @ g_bnd)

    e_mean = float(np.mean(np.sum(u * (L @ u), axis=0)))
    du1, du2 = u[F[:, 1]] - u[F[:, 0]], u[F[:, 2]] - u[F[:, 0]]
    best_a = max(0.5 * float(np.sum(np.abs(du1[:, a]*du2[:, b] - du2[:, a]*du1[:, b])))
                 for a in range(n) for b in range(a + 1, n))
    ref = 7.0 * 1.2020569031595942 / np.pi
    return {"genus": g, "probes": n, "E_dirichlet": round(e_mean, 5),
            "ref_g0": round(ref, 5), "area_2plane": round(best_a, 5),
            "ratio_2pi": round(best_a / (2*np.pi), 5)}

if __name__ == "__main__":
    tasks = [(g, n) for g in (0, 1, 2) for n in (4, 6, 8, 12, 16, 24)]
    with ProcessPoolExecutor(max_workers=4) as ex:
        res = list(ex.map(run_case, tasks))
    with open("results/dirichlet_energy_summary.json", "w") as f: json.dump(res, f, indent=2)
    lines = ["# Multi-Genus Dirichlet Energy Summary (g = 0, 1, 2)\n",
             "| Genus | Probes | Discrete E(u_i) | G0 Ref 7ζ(3)/π | 2-Plane Area | Area / 2π |",
             "|---:|---:|---:|---:|---:|---:|"] + [
             f"| {r['genus']} | {r['probes']} | {r['E_dirichlet']} | {r['ref_g0']} | {r['area_2plane']} | {r['ratio_2pi']} |"
             for r in res]
    with open("results/dirichlet_energy_summary.md", "w") as f: f.write("\n".join(lines) + "\n")
    print("\n".join(lines))
