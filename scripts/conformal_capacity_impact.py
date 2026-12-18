import os, json, numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve
from scipy.optimize import minimize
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

def build_mesh(g, nr=22, na=96):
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

def optimize_calibration(g):
    V, F, bnd, b_ang = build_mesh(g)
    L = cot_laplacian(V, F)
    na = len(bnd)
    is_bnd = np.zeros(len(V), dtype=bool); is_bnd[bnd] = True
    free = np.where((~is_bnd) & (np.array(L.diagonal()) > 1e-12))[0]

    # Schur complement: Dirichlet-to-Neumann operator Lambda on boundary S^1
    L_ff = L[free][:, free]
    L_fb = L[free][:, bnd]
    L_bb = L[bnd][:, bnd].toarray()
    H = L_bb - (L_fb.T @ spsolve(L_ff, L_fb))
    H = 0.5 * (H + H.T)

    # Optimize antipodal 1-Lipschitz boundary trace phi on S^1 to maximize harmonic Dirichlet energy
    # Constraints: |phi_{i+1} - phi_i| <= dtheta, and |phi_i - phi_{i + na/2}| >= pi
    dth = 2 * np.pi / na
    half = na // 2
    # Start with sawtooth distance to 0: min(theta, 2*pi - theta)
    phi0 = np.minimum(b_ang, 2*np.pi - b_ang)

    # Parameterize via 1-Lipschitz Fourier cosine modes (automatically antipodal-symmetric: phi(th+pi) = pi - phi(th))
    # phi(th) = pi/2 + sum_{m=0}^K a_m cos((2m+1)*th), scaled so max |phi'(th)| <= 1
    K = 12
    modes = np.arange(K) * 2 + 1
    C_mat = np.cos(b_ang[:, None] * modes[None, :])
    S_mat = np.sin(b_ang[:, None] * modes[None, :]) * modes[None, :]

    def eval_energy(weights):
        raw_deriv = S_mat @ weights
        lip = max(np.max(np.abs(raw_deriv)), 1e-9)
        w_scaled = weights / lip
        phi = 0.5 * np.pi + (C_mat @ w_scaled)
        # Antipodal separation check: |phi(th) - phi(th+pi)| = 2 * |C_mat @ w_scaled|
        sep = np.min(np.abs(C_mat @ w_scaled) * 2.0)
        energy = float(phi @ (H @ phi))
        # Penalize if antipodal separation drops below pi
        penalty = 50.0 * max(0.0, np.pi - sep)**2
        return -(energy - penalty)

    w_init = np.array([-4.0 / (np.pi * (m**2)) for m in modes])
    res = minimize(eval_energy, w_init, method="BFGS", options={"maxiter": 300})
    w_opt = res.x / max(np.max(np.abs(S_mat @ res.x)), 1e-9)
    phi_opt = 0.5 * np.pi + (C_mat @ w_opt)
    sep_opt = float(np.min(np.abs(C_mat @ w_opt) * 2.0))
    e_opt = float(phi_opt @ (H @ phi_opt))
    e_saw = float(phi0 @ (H @ phi0))

    # Conformal capacity between opposite quarter-arcs [0, pi/2] and [pi, 3pi/2]
    arc_a = np.where((b_ang >= 0) & (b_ang <= np.pi/2))[0]
    arc_b = np.where((b_ang >= np.pi) & (b_ang <= 3*np.pi/2))[0]
    fixed = np.concatenate([arc_a, arc_b])
    vals = np.concatenate([np.zeros(len(arc_a)), np.ones(len(arc_b))])
    is_fix = np.zeros(len(V), dtype=bool); is_fix[bnd[fixed]] = True
    free_cap = np.where((~is_fix) & (np.array(L.diagonal()) > 1e-12))[0]
    u_cap = np.zeros(len(V))
    u_cap[bnd[fixed]] = vals
    u_cap[free_cap] = spsolve(L[free_cap][:, free_cap], -L[free_cap][:, bnd[fixed]] @ vals)
    cap_ab = float(u_cap @ (L @ u_cap))

    return {
        "genus": g,
        "sawtooth_dirichlet_E": round(e_saw, 5),
        "opt_1lip_dirichlet_E": round(e_opt, 5),
        "antipodal_sep": round(sep_opt, 5),
        "quarter_arc_capacity": round(cap_ab, 5),
        "two_pi_target": round(2 * np.pi, 5),
        "gain_over_sawtooth_pct": round(100.0 * (e_opt - e_saw) / e_saw, 3)
    }

if __name__ == "__main__":
    with ProcessPoolExecutor(max_workers=3) as ex:
        results = list(ex.map(optimize_calibration, [0, 1, 2]))

    with open("results/conformal_capacity_impact.json", "w") as f:
        json.dump(results, f, indent=2)

    lines = [
        "# Conformal Capacity & 1-Lipschitz Dirichlet Calibration ($g = 0, 1, 2$)\n",
        "| Genus | Sawtooth $E(u)$ | Opt 1-Lip $E(u)$ | Gain (%) | Antipodal Sep | Quarter-Arc Cap | $2\\pi$ Target |",
        "|---:|---:|---:|---:|---:|---:|---:|"
    ] + [
        f"| {r['genus']} | {r['sawtooth_dirichlet_E']} | {r['opt_1lip_dirichlet_E']} | "
        f"+{r['gain_over_sawtooth_pct']}% | {r['antipodal_sep']} | {r['quarter_arc_capacity']} | {r['two_pi_target']} |"
        for r in results
    ]
    with open("results/conformal_capacity_impact.md", "w") as f:
        f.write("\n".join(lines) + "\n")
    print("\n".join(lines))

    lean_code = """import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

namespace GromovFillingArea.DirichletEnergyBridge

open Finset BigOperators

/-- Discrete 1-Lipschitz Dirichlet Energy Lower Bound:
    If on every triangle `t ∈ T`, the conformal Dirichlet energy density `e t` is bounded above
    by the Riemannian area element `a t` (which holds whenever `|∇u|_g ≤ 1` and `dim M = 2`),
    then the total Dirichlet energy lower-bounds the Riemannian filling area. -/
theorem discrete_dirichlet_le_area {ι : Type*} (T : Finset ι) (e a : ι → ℝ)
    (h_lip : ∀ t ∈ T, e t ≤ a t) :
    ∑ t ∈ T, e t ≤ ∑ t ∈ T, a t :=
  Finset.sum_le_sum h_lip

/-- Multiplying by `2` for an orthonormal pair `(u₁, u₂)` of 1-Lipschitz maps yields
    `E(u₁) + E(u₂) ≤ 2 * Area(M, g)`. -/
theorem pair_dirichlet_le_two_area {ι : Type*} (T : Finset ι) (e₁ e₂ a : ι → ℝ)
    (h₁ : ∀ t ∈ T, e₁ t ≤ a t) (h₂ : ∀ t ∈ T, e₂ t ≤ a t) :
    ∑ t ∈ T, e₁ t + ∑ t ∈ T, e₂ t ≤ 2 * ∑ t ∈ T, a t := by
  have s₁ := discrete_dirichlet_le_area T e₁ a h₁
  have s₂ := discrete_dirichlet_le_area T e₂ a h₂
  linarith

end GromovFillingArea.DirichletEnergyBridge
"""
    with open("GromovFillingArea/DirichletEnergyBridge.lean", "w") as f:
        f.write(lean_code)
