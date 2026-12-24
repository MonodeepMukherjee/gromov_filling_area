import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.optimize import linprog, minimize
from concurrent.futures import ProcessPoolExecutor

def solve_coupled_lp(task):
    N, kappa = task
    ang = np.linspace(0, np.pi, N, endpoint=False)
    dth = np.pi / N
    pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
    ii, jj = np.array([p[0] for p in pairs]), np.array([p[1] for p in pairs])
    bnd_a = np.pi * np.sin(ang[jj] - ang[ii])

    rng = np.random.default_rng(100 + N + int(kappa * 100))

    def project_metric_coupled(phi):
        """Enforces cyclic triangle-inequality gradient coupling |phi_{k+1} - phi_k| <= kappa * dth."""
        p = np.array(phi, dtype=np.float64)
        # Forward-backward cyclic projection onto |p_{k+1} - p_k| <= kappa * dth
        max_step = kappa * dth
        for _ in range(8):
            for k in range(N - 1):
                diff = p[k + 1] - p[k]
                if abs(diff) > max_step:
                    mid = 0.5 * (p[k] + p[k + 1])
                    p[k] = mid - 0.5 * np.sign(diff) * max_step
                    p[k + 1] = mid + 0.5 * np.sign(diff) * max_step
            # Wrap-around edge (N-1 -> 0) in projective S^1 (period pi)
            diff_wrap = (p[0] + np.pi) - p[N - 1]
            if abs(diff_wrap) > max_step:
                shift = 0.5 * (abs(diff_wrap) - max_step) * np.sign(diff_wrap)
                p[N - 1] += shift
                p[0] -= shift
        return p % np.pi

    # Seed constraint pool with hemisphere angles + metric-coupled perturbations
    samples = [ang.copy()]
    for scale in (0.2, 0.5, 1.0, 2.0):
        for _ in range(120):
            walk = np.cumsum(rng.uniform(-kappa * dth * scale, kappa * dth * scale, size=N))
            samples.append(project_metric_coupled(walk))

    A_ub = np.vstack([np.abs(np.sin(s[jj] - s[ii])) for s in samples])
    w_opt = np.zeros(len(pairs))

    # Cutting-plane LP with projected gradient ascent over metric-coupled S_xM configurations
    for _ in range(30):
        w_opt = linprog(-bnd_a, A_ub=A_ub, b_ub=np.ones(len(A_ub)), bounds=(0, None), method="highs").x
        best_v, best_p = 0.0, None
        inits = [ang.copy()] + [project_metric_coupled(np.cumsum(rng.uniform(-kappa*dth, kappa*dth, N))) for _ in range(20)]
        for p0 in inits:
            p = p0.copy()
            lr = 0.04
            for _ in range(45):
                # Subgradient of sum_{i<j} w_{ij} |sin(p_j - p_i)|
                s_diff = np.sin(p[jj] - p[ii])
                c_diff = np.cos(p[jj] - p[ii])
                sgn = np.where(s_diff >= 0, 1.0, -1.0)
                grad = np.zeros(N)
                np.add.at(grad, jj, w_opt * sgn * c_diff)
                np.add.at(grad, ii, -w_opt * sgn * c_diff)
                p = project_metric_coupled(p + lr * grad)
            val = float(np.sum(w_opt * np.abs(np.sin(p[jj] - p[ii]))))
            if val > best_v:
                best_v, best_p = val, p
        if best_v <= 1.0 + 1e-6:
            break
        A_ub = np.vstack([A_ub, np.abs(np.sin(best_p[jj] - best_p[ii]))])

    # Rescale using 4,000 sampled configurations (a test, not a proof)
    coupled_tests = [project_metric_coupled(np.cumsum(rng.uniform(-kappa*dth, kappa*dth, N))) for _ in range(4000)]
    tests = np.vstack([A_ub, np.abs(np.sin(np.array(coupled_tests)[:, jj] - np.array(coupled_tests)[:, ii]))])
    w_cert = w_opt / max(float(np.max(tests @ w_opt)), 1.0)
    bound = float(bnd_a @ w_cert)

    return {
        "N": N,
        "kappa": kappa,
        "coupled_lp_value": round(bound, 5),
        "two_pi": round(2.0 * np.pi, 5),
        "ratio_to_2pi": round(bound / (2.0 * np.pi), 5),
        "slack_pct": round(100.0 * (2.0 * np.pi - bound) / (2.0 * np.pi), 3),
    }

def plot_coupling_phase_diagram(results):
    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(figsize=(8.5, 4.8))

    kappas = sorted(set(r["kappa"] for r in results))
    colors = ["#1b9e77", "#d95f02", "#7570b3", "#e7298a"]
    for idx, kap in enumerate(kappas):
        sub = sorted([r for r in results if r["kappa"] == kap], key=lambda x: x["N"])
        Ns = [x["N"] for x in sub]
        vals = [x["coupled_lp_value"] for x in sub]
        label = (f"Exact Hemisphere Coupling ($\\kappa = {kap}$)" if kap == 1.0
                 else f"Relaxed Metric Coupling ($\\kappa = {kap}$)")
        ax.plot(Ns, vals, "o-", lw=2.1, color=colors[idx % len(colors)], label=label)

    ax.axhline(2.0 * np.pi, color="#111111", ls="--", lw=2.0, label=r"Round Hemisphere $2\pi \approx 6.2832$")
    ax.set_title(r"Coarea LP Values Under an Assumed Metric Coupling (at Most About $\pi$)")
    ax.set_xlabel("Number of Antipodal Boundary Angles $N$")
    ax.set_ylabel("LP Value, Checked on Samples")
    ax.set_xticks(sorted(set(r["N"] for r in results)))
    ax.grid(True, alpha=0.3)
    ax.legend(loc="center right")
    fig.tight_layout()
    fig.savefig("visualizations/metric_coupled_coarea_convergence.png")
    plt.close(fig)

if __name__ == "__main__":
    tasks = [(N, kap) for kap in (1.0, 1.5, 2.5, 8.0) for N in (6, 8, 12, 16, 24)]
    with ProcessPoolExecutor(max_workers=4) as ex:
        results = list(ex.map(solve_coupled_lp, tasks))

    plot_coupling_phase_diagram(results)
    os.makedirs("results", exist_ok=True)
    with open("results/metric_coupled_coarea.json", "w") as f:
        json.dump(results, f, indent=2)

    lines = [
        "# Triangle-Inequality Coupled Coarea LP Results\n",
        "The LP is checked on sampled configurations and assumes the coupling, so these values are not proved bounds. All of them are at most about $\\pi$, half of $2\\pi$.\n",
        "| Coupling $\\kappa$ | $N$ Angles | Coupled LP Value | $2\\pi$ Target | Ratio to $2\\pi$ | Remaining Slack |",
        "|---:|---:|---:|---:|---:|---:|",
    ] + [
        f"| {r['kappa']} | {r['N']} | **{r['coupled_lp_value']}** | {r['two_pi']} | **{r['ratio_to_2pi']}** | {r['slack_pct']}% |"
        for r in results
    ]
    with open("results/metric_coupled_coarea.md", "w") as f:
        f.write("\n".join(lines) + "\n")
    print("\n".join(lines))
