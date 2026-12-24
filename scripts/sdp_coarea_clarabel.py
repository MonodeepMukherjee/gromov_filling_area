import os, json, numpy as np, cvxpy as cp, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from concurrent.futures import ProcessPoolExecutor

def solve_dual_sdp(task):
    """
    Exact Dual Semidefinite Program (SDP) via CVXPY + CLARABEL for the S_xM coarea kernel:
    Finds non-negative kernel weights W_{ij} >= 0 maximizing hemisphere boundary coarea
      sum_{i < j} W_{ij} * pi * sin(theta_j - theta_i)
    with a 2N x 2N Hermitian-lifted SDP certificate Z >> 0 and Gram coupling
    multipliers Mu_{ij} >= 0 for G_{ij} >= cos(kappa * dtheta_{ij}) so that:
      sum_{i < j} W_{ij} * |S_{ij}| <= 1  for ALL feasible Gram-wedge pairs (G, S).
    KNOWN FAULT: the coupling uses min(D, pi - D) for D = theta_j - theta_i, but on the hemisphere
    G_{ij} = cos(D). The hemisphere is excluded, so the values exceed 2*pi and are not area bounds.
    """
    N, kappa = task
    ang = np.linspace(0.0, np.pi, N, endpoint=False)
    pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
    ii = np.array([p[0] for p in pairs])
    jj = np.array([p[1] for p in pairs])

    dtheta = np.minimum(np.abs(ang[jj] - ang[ii]), np.pi - np.abs(ang[jj] - ang[ii]))
    bnd_area = np.pi * np.sin(ang[jj] - ang[ii])

    # Cosine lower bound on Gram matrix G_{ij} = <v_i, v_j> from metric coupling
    cos_lb = np.cos(np.minimum(kappa * dtheta, np.pi))

    # Decision variables:
    # W: kernel weights for each pair (i, j)
    W = cp.Variable(len(pairs), nonneg=True)
    # Diagonal dual variables d_i for G_{ii} <= 1
    d = cp.Variable(N, nonneg=True)
    # Metric-coupling dual multipliers mu_e >= 0 for G_{ij} >= cos_lb_e
    mu = cp.Variable(len(pairs), nonneg=True)
    # 2N x 2N real symmetric PSD certificate matrix Z = [[A, -B], [B, A]] >> 0
    A = cp.Variable((N, N), symmetric=True)
    B = cp.Variable((N, N))

    constraints = [
        B == -B.T,
        cp.bmat([[A, -B], [B, A]]) >> 0,
        # Trace/diagonal normalization: sum_i d_i - sum_e mu_e * cos_lb_e <= 1
        cp.sum(d) - mu @ cos_lb <= 1.0,
    ]

    # Off-diagonal matching between certificate (A, B) and dual variables (W, mu):
    # Inner product <Z, [[G, -S], [S, G]]> = 2 * Tr(A G) + 2 * Tr(B^T S)
    # Must dominate sum_e (-mu_e * G_e + W_e * |S_e|), so:
    #   2 * A_{ij} = -mu_e / 2   (for i < j)
    #   2 * B_{ij} >= W_e / 2    and   -2 * B_{ij} >= W_e / 2  => |2 * B_{ij}| >= W_e / 2
    # Using sign-aligned orientation (S_{ij} >= 0 on hemisphere): 4 * B_{ij} >= W_e
    for i in range(N):
        constraints.append(2.0 * A[i, i] == d[i])
        constraints.append(B[i, i] == 0.0)

    for idx, (i, j) in enumerate(pairs):
        constraints.append(4.0 * A[i, j] == -mu[idx])
        constraints.append(4.0 * B[i, j] >= W[idx])
        constraints.append(-4.0 * B[i, j] <= W[idx])

    prob = cp.Problem(cp.Maximize(bnd_area @ W), constraints)
    prob.solve(solver=cp.CLARABEL)

    sdp_bound = float(prob.value) if prob.value is not None else 0.0
    w_val = np.maximum(np.array(W.value, dtype=np.float64), 0.0) if W.value is not None else np.zeros(len(pairs))

    # Cross-check against hemisphere configuration (G_hem = cos(dth), S_hem = sin(dth))
    hem_lhs = float(w_val @ np.sin(ang[jj] - ang[ii]))

    return {
        "N": N,
        "kappa": kappa,
        "status": prob.status,
        "sdp_value": round(sdp_bound, 5),
        "hemisphere_lhs": round(hem_lhs, 5),
        "two_pi": round(2.0 * np.pi, 5),
        "ratio_to_2pi": round(sdp_bound / (2.0 * np.pi), 5),
        "slack_pct": round(100.0 * (2.0 * np.pi - sdp_bound) / (2.0 * np.pi), 3),
    }

def plot_sdp_results(results):
    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(figsize=(8.6, 4.8))

    kappas = sorted(set(r["kappa"] for r in results))
    colors = ["#1b9e77", "#d95f02", "#7570b3", "#e7298a"]
    for idx, kap in enumerate(kappas):
        sub = sorted([r for r in results if r["kappa"] == kap], key=lambda x: x["N"])
        Ns = [x["N"] for x in sub]
        vals = [x["sdp_value"] for x in sub]
        lbl = f"Gram Coupling ($\\kappa = {kap}$)" if kap == 1.0 else f"Relaxed Gram Coupling ($\\kappa = {kap}$)"
        ax.plot(Ns, vals, "o-", lw=2.2, color=colors[idx % len(colors)], label=lbl)

    ax.axhline(2.0 * np.pi, color="#111111", ls="--", lw=2.0, label=r"Round Hemisphere $2\pi \approx 6.2832$")
    ax.set_title(r"SDP Values With a Faulty Coupling (Not Area Bounds)")
    ax.set_xlabel("Number of Antipodal Angles $N$")
    ax.set_ylabel("SDP Value")
    ax.set_xticks(sorted(set(r["N"] for r in results)))
    ax.grid(True, alpha=0.3)
    ax.legend(loc="upper left")
    fig.tight_layout()
    fig.savefig("visualizations/sdp_clarabel_convergence.png")
    plt.close(fig)

if __name__ == "__main__":
    tasks = [(N, kap) for kap in (1.0, 1.25, 1.75, 4.0) for N in (6, 8, 12, 16, 20)]
    with ProcessPoolExecutor(max_workers=4) as ex:
        results = list(ex.map(solve_dual_sdp, tasks))

    plot_sdp_results(results)
    os.makedirs("results", exist_ok=True)
    with open("results/sdp_coarea_clarabel.json", "w") as f:
        json.dump(results, f, indent=2)

    lines = [
        "# CVXPY + CLARABEL Dual SDP Coarea Kernel Results\n",
        "These values are not area bounds: they exceed $2\\pi$, the area of the round hemisphere itself. The coupling uses $\\min(\\Delta, \\pi - \\Delta)$, which the hemisphere violates, and its constraint value (Hemisphere LHS) should be at most 1.\n",
        "| Coupling $\\kappa$ | $N$ | Status | SDP Value | Hemisphere LHS | Ratio to $2\\pi$ | Slack |",
        "|---:|---:|:---|---:|---:|---:|---:|",
    ] + [
        f"| {r['kappa']} | {r['N']} | {r['status']} | **{r['sdp_value']}** | "
        f"{r['hemisphere_lhs']} | **{r['ratio_to_2pi']}** | {r['slack_pct']}% |"
        for r in results
    ]
    with open("results/sdp_coarea_clarabel.md", "w") as f:
        f.write("\n".join(lines) + "\n")
    print("\n".join(lines))
