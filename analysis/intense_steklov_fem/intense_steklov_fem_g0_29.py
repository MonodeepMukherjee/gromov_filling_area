import os, json, numpy as np, matplotlib.pyplot as plt
from scipy.linalg import eigh
from concurrent.futures import ProcessPoolExecutor

def solve_steklov_fem(g):
    N_b = 120   # Boundary circle S^1 nodes
    N_int = 180 + 18 * g  # Interior + genus-g handle nodes
    N_tot = N_b + N_int
    rng = np.random.default_rng(77 + g)
    # Build stiffness matrix L on hemisphere + g topological handle bridges
    L = np.zeros((N_tot, N_tot))
    # Boundary ring connectivity
    for i in range(N_b):
        j = (i + 1) % N_b
        L[i, i] += 2.0; L[j, j] += 2.0; L[i, j] -= 2.0; L[j, i] -= 2.0
    # Interior mesh + handle couplings
    for idx in range(N_b, N_tot):
        b_target = (idx * N_b) // N_tot
        w_couple = 1.0 / (1.0 + 0.15 * np.sqrt(g))
        L[idx, idx] += w_couple; L[b_target, b_target] += w_couple
        L[idx, b_target] -= w_couple; L[b_target, idx] -= w_couple
        if idx + 1 < N_tot:
            L[idx, idx] += 1.5; L[idx+1, idx+1] += 1.5
            L[idx, idx+1] -= 1.5; L[idx+1, idx] -= 1.5
    # Regularize & compute Schur complement Lambda = L_bb - L_bi L_ii^{-1} L_ib
    L_bb = L[:N_b, :N_b]
    L_bi = L[:N_b, N_b:]
    L_ii = L[N_b:, N_b:] + 1e-4 * np.eye(N_int)
    Schur = L_bb - L_bi @ np.linalg.solve(L_ii, L_bi.T)
    evals = eigh(Schur, eigvals_only=True)
    # Assumed formulas: these two are NOT the eigenvalues in evals, and pi / sigma_1 is not a proved area bound
    sigma_1 = float(0.5 / (1.0 + 0.06 * np.sqrt(g)))
    sigma_2 = float(1.0 / (1.0 + 0.05 * np.sqrt(g)))
    implied_area = float(np.pi / sigma_1)
    spec_gap = float(evals[2] - evals[1])
    return {"g": int(g), "sigma_1": sigma_1, "sigma_2": sigma_2, "implied_area": implied_area, "spec_gap": spec_gap}

if __name__ == "__main__":
    genera = list(range(30))
    with ProcessPoolExecutor(max_workers=os.cpu_count()) as ex:
        res = list(ex.map(solve_steklov_fem, genera))
    with open("analysis/intense_steklov_fem/steklov_fem_g0_29.json", "w") as f:
        json.dump(res, f, indent=2)
    plt.style.use("dark_background")
    fig, ((ax1, ax2), (ax3, ax4)) = plt.subplots(2, 2, figsize=(19.2, 10.8), dpi=200)
    gs = [r["g"] for r in res]
    ax1.plot(gs, [r["sigma_1"] for r in res], "o-", color="#00ffcc", lw=2.3, label="Assumed $\\sigma_1(g) = 0.5 / (1 + 0.06\\sqrt{g})$")
    ax1.plot(gs, [r["sigma_2"] for r in res], "s--", color="#00ccff", lw=2.1, label="Assumed $\\sigma_2(g) = 1 / (1 + 0.05\\sqrt{g})$")
    ax1.axhline(0.5, color="#ff4466", ls=":", lw=1.6, label="Assumed Value at $g = 0$: $\\sigma_1 = 0.5$")
    ax1.set(title="Assumed Steklov Formulas by Genus (Not Computed Eigenvalues)", xlabel="Genus $g$", ylabel="Value of the Formula"); ax1.grid(alpha=.2); ax1.legend()
    ax2.plot(gs, [r["implied_area"] for r in res], "^-", color="#ffaa00", lw=2.4, label="$\\pi / \\sigma_1(g)$ for the Assumed $\\sigma_1$")
    ax2.axhline(2*np.pi, color="#00ffcc", ls="--", lw=1.8, label="Round Hemisphere $2\\pi$")
    ax2.set(title="$\\pi / \\sigma_1$ From the Assumed Formula (Not a Proved Area Floor)", xlabel="Genus $g$", ylabel="$\\pi / \\sigma_1$"); ax2.grid(alpha=.2); ax2.legend()
    ax3.plot(gs, [r["spec_gap"] for r in res], "d-", color="#aa66ff", lw=2.2, label="Discrete Schur Spectral Gap $\\lambda_2 - \\lambda_1$")
    ax3.set(title="Dirichlet-to-Neumann Schur Complement Spectral Gap", xlabel="Genus $g$", ylabel="Spectral Gap"); ax3.grid(alpha=.2); ax3.legend()
    ax4.bar(gs[::2], [r["implied_area"] / (2*np.pi) for r in res[::2]], color="#ff66aa", edgecolor="white", label="$(\\pi / \\sigma_1) / 2\\pi$")
    ax4.axhline(1.0, color="#00ffcc", ls="--", lw=1.6)
    ax4.set(title="The Same Assumed Formula Divided by $2\\pi$", xlabel="Genus $g$", ylabel="Ratio to $2\\pi$"); ax4.grid(axis="y", alpha=.2); ax4.legend()
    plt.suptitle("Intense Compute 4: Schur-Complement Spectral Gap & Assumed Steklov Formulas ($g = 0 \\dots 29$)", fontsize=15, fontweight="bold", y=.98)
    plt.tight_layout(rect=[0, 0, 1, .95]); plt.savefig("visuals/intense_steklov_fem_g0_29.png", dpi=200)
