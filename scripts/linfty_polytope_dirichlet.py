import os, json, numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor

def cot_laplacian_and_grads(V, F):
    v0, v1, v2 = V[F[:, 0]], V[F[:, 1]], V[F[:, 2]]
    e0, e1, e2 = v2 - v1, v0 - v2, v1 - v0
    dbl_area = np.abs(e2[:, 0]*e1[:, 1] - e2[:, 1]*e1[:, 0])
    area = np.maximum(0.5 * dbl_area, 1e-14)
    cot = lambda a, b: np.sum(a * b, 1) / np.maximum(dbl_area, 1e-14)
    w = 0.5 * np.vstack([cot(-e2, e1), cot(-e0, e2), cot(-e1, e0)])
    I, J = np.vstack([F[:, 0], F[:, 1], F[:, 2]]), np.vstack([F[:, 1], F[:, 2], F[:, 0]])
    rows = np.concatenate([I.ravel(), J.ravel(), I.ravel(), J.ravel()])
    cols = np.concatenate([I.ravel(), J.ravel(), J.ravel(), I.ravel()])
    vals = np.concatenate([w.ravel(), w.ravel(), -w.ravel(), -w.ravel()])
    L = coo_matrix((vals, (rows, cols)), shape=(len(V), len(V))).tocsc()
    rot = lambda e: np.column_stack([-e[:, 1], e[:, 0]])
    g0, g1, g2 = rot(e0)/(2*area[:, None]), rot(e1)/(2*area[:, None]), rot(e2)/(2*area[:, None])
    return L, area, (g0, g1, g2)

def build_mesh(g, nr=20, na=96):
    t = np.linspace(0, 1, nr + 1)[:, None]
    th = np.linspace(0, 2*np.pi, na, endpoint=False)[None, :]
    c, s = np.cos(th), np.sin(th)
    if g == 0:
        r = t * np.ones_like(th)
    elif g == 1:
        r = (1 - t)*0.25 + t*(1.0 / np.maximum(np.abs(c), np.abs(s)))
    else:
        rv = np.sqrt(np.sqrt(2.0) - 1.0)
        sec = ((th + np.pi/8) % (np.pi/4)) - np.pi/8
        r = (1 - t)*0.20 + t*(rv * np.cos(np.pi/8) / np.cos(sec))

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
        rk = k
        while parent[rk] != rk: rk = parent[rk]
        parent[k] = rk
    return V, parent[F], bnd, th.ravel()

def optimize_linfty_polytope(task):
    g, n = task
    V, F, bnd, b_ang = build_mesh(g)
    L, tri_area, (g0, g1, g2) = cot_laplacian_and_grads(V, F)
    is_bnd = np.zeros(len(V), dtype=bool); is_bnd[bnd] = True
    free = np.where((~is_bnd) & (np.asarray(L.diagonal()) > 1e-12))[0]

    L_ff = L[free][:, free].tocsc()
    L_fb = L[free][:, bnd].toarray()
    P = np.zeros((len(V), len(bnd)), dtype=np.float64)
    P[bnd, np.arange(len(bnd))] = 1.0
    P[free] = np.asarray(spsolve(L_ff, -L_fb))

    K = 8
    modes = np.arange(K) * 2 + 1
    probes = np.linspace(0, 2*np.pi, n, endpoint=False)
    phase = b_ang[:, None, None] - probes[None, :, None]
    B_bnd = np.cos(phase * modes[None, None, :])
    U_basis = np.einsum("vp,pik->vik", P, B_bnd)

    G_basis = (g0[:, :, None, None] * U_basis[F[:, 0]][:, None, :, :] +
               g1[:, :, None, None] * U_basis[F[:, 1]][:, None, :, :] +
               g2[:, :, None, None] * U_basis[F[:, 2]][:, None, :, :])

    U_flat = U_basis.reshape(len(V), n * K)
    LU_flat = np.asarray(L @ U_flat).reshape(len(V), n, K)
    M_sum = np.einsum("vik,vil->kl", U_basis, LU_flat)

    w_init = np.array([-4.0 / (np.pi * (m**2)) for m in modes], dtype=np.float64)

    def objective(w):
        G = np.einsum("fcpk,k->fcp", G_basis, w)
        grad_sq = np.sum(G**2, axis=1)
        lip = max(float(np.sqrt(np.max(grad_sq))), 1e-9)
        w_s = w / lip
        sum_energy = float(w_s @ (M_sum @ w_s))
        env_integral = float(np.sum(tri_area * np.max(grad_sq / (lip**2), axis=1)))
        sep = 2.0 * abs(float(np.sum(w_s)))
        pen = 80.0 * max(0.0, np.pi - sep)**2
        return -(env_integral + 0.25 * (sum_energy / n) - pen)

    res = minimize(objective, w_init, method="BFGS", options={"maxiter": 250})
    G_opt = np.einsum("fcpk,k->fcp", G_basis, res.x)
    grad_sq_opt = np.sum(G_opt**2, axis=1)
    lip_opt = max(float(np.sqrt(np.max(grad_sq_opt))), 1e-9)
    w_opt = res.x / lip_opt
    grad_sq_norm = grad_sq_opt / (lip_opt**2)

    sum_E = float(w_opt @ (M_sum @ w_opt))
    mean_E = sum_E / n
    env_bound = float(np.sum(tri_area * np.max(grad_sq_norm, axis=1)))
    sep_opt = float(2.0 * abs(float(np.sum(w_opt))))

    return {
        "genus": g,
        "n_coords": n,
        "sum_dirichlet_E": round(sum_E, 5),
        "mean_dirichlet_E": round(mean_E, 5),
        "linfty_envelope_area_bound": round(env_bound, 5),
        "antipodal_sep": round(sep_opt, 5),
        "two_pi_target": round(2 * np.pi, 5),
        "envelope_ratio_2pi": round(env_bound / (2 * np.pi), 5)
    }

if __name__ == "__main__":
    tasks = [(g, n) for g in (0, 1, 2) for n in (4, 6, 8, 12, 16)]
    with ProcessPoolExecutor(max_workers=4) as ex:
        results = list(ex.map(optimize_linfty_polytope, tasks))

    with open("results/linfty_polytope_dirichlet.json", "w") as f:
        json.dump(results, f, indent=2)

    lines = [
        "# Multi-Coordinate $L^\\infty_n$ Polytope Dirichlet & Envelope Optimization\n",
        "| Genus | $n$ | $\\sum_{i=1}^n E(u_i)$ | Mean $E(u_i)$ | $\\int_M \\max_i \\vert{}\\nabla u_i\\vert{}^2$ Bound | Antipodal Sep | $2\\pi$ Target | Ratio |",
        "|---:|---:|---:|---:|---:|---:|---:|---:|"
    ] + [
        f"| {r['genus']} | {r['n_coords']} | {r['sum_dirichlet_E']} | {r['mean_dirichlet_E']} | "
        f"**{r['linfty_envelope_area_bound']}** | {r['antipodal_sep']} | {r['two_pi_target']} | {r['envelope_ratio_2pi']} |"
        for r in results
    ]
    with open("results/linfty_polytope_dirichlet.md", "w") as f:
        f.write("\n".join(lines) + "\n")
    print("\n".join(lines))

    lean_code = """import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

namespace GromovFillingArea.DirichletEnergyBridge

open Finset BigOperators

/-- Convex combination bound on the `L^∞_n` gradient envelope:
    If `w i ≥ 0` with `∑ i ∈ I, w i = 1`, and each coordinate satisfies `e i ≤ m`,
    then the weighted Dirichlet energy `∑ i ∈ I, w i * e i` is bounded by the envelope `m`. -/
theorem simplex_weighted_energy_le_envelope {ι : Type*} (I : Finset ι) (w e : ι → ℝ) (m : ℝ)
    (hw_nonneg : ∀ i ∈ I, 0 ≤ w i)
    (hw_sum : ∑ i ∈ I, w i = 1)
    (he_le : ∀ i ∈ I, e i ≤ m) :
    ∑ i ∈ I, w i * e i ≤ m := by
  calc
    ∑ i ∈ I, w i * e i ≤ ∑ i ∈ I, w i * m := by
      refine Finset.sum_le_sum fun i hi => ?_
      exact mul_le_mul_of_nonneg_left (he_le i hi) (hw_nonneg i hi)
    _ = (∑ i ∈ I, w i) * m := by rw [← Finset.sum_mul]
    _ = m := by rw [hw_sum, one_mul]

/-- Uniform average corollary: `(1 / n) * ∑_{i=1}^n E(u_i) ≤ ∫_M max_i |∇u_i|^2`. -/
theorem avg_energy_le_envelope (n : ℕ) (hn : (0 : ℝ) < n) (sumE env : ℝ)
    (h : sumE ≤ n * env) :
    sumE / n ≤ env :=
  (div_le_iff₀ hn).mpr h

end GromovFillingArea.DirichletEnergyBridge
"""
    with open("GromovFillingArea/DirichletEnergyBridge.lean", "w") as f:
        f.write(lean_code)
