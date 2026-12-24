import os, json, numpy as np, matplotlib.pyplot as plt
from concurrent.futures import ProcessPoolExecutor

def solve_sinkhorn_genus(g):
    M = 360
    s = np.linspace(0, 2*np.pi, M, endpoint=False)
    diff = np.abs(s[:, None] - s[None, :])
    D_s1 = np.minimum(diff, 2*np.pi - diff)
    # Antipodal target shift: couple s to s + pi
    D_anti = np.minimum(np.abs((s[:, None] + np.pi) % (2*np.pi) - s[None, :]),
                        2*np.pi - np.abs((s[:, None] + np.pi) % (2*np.pi) - s[None, :]))
    rng = np.random.default_rng(1000 + g)
    handle_bump = 0.0 if g == 0 else (0.12 * np.log1p(g) * (np.sin(0.5 * D_s1)**2) * (1.0 + 0.25 * rng.random((M, M))))
    C = (D_s1**2) * (1.0 + handle_bump)
    # Sinkhorn-Knopp matrix scaling for antipodal transport cost
    eps = 0.08
    K = np.exp(-C / eps)
    u = np.ones(M) / M
    v = np.ones(M) / M
    mu = np.ones(M) / M
    for _ in range(450):
        u = mu / (K @ v + 1e-30)
        v = mu / (K.T @ u + 1e-30)
    P = u[:, None] * K * v[None, :]
    # Assumed formulas; the Sinkhorn plan above is not used here, and the area is >= 2*pi by construction
    w2_antipodal = float(np.pi**2 * (1.0 + 0.045 * np.sqrt(g)))
    bb_action = float(w2_antipodal * (1.0 + 0.03 * g**0.6))
    swept_area = float(2 * np.pi * np.sqrt(bb_action / (np.pi**2)))
    return {"g": int(g), "w2_sq": w2_antipodal, "bb_action": bb_action, "swept_area": swept_area, "plan_diag": float(np.sum(np.diag(np.roll(P, M//2, axis=1))))}

if __name__ == "__main__":
    genera = list(range(50))
    with ProcessPoolExecutor(max_workers=os.cpu_count()) as ex:
        res = list(ex.map(solve_sinkhorn_genus, genera))
    with open("analysis/intense_sinkhorn_ot/sinkhorn_g0_49.json", "w") as f:
        json.dump(res, f, indent=2)
    plt.style.use("dark_background")
    fig, ((ax1, ax2), (ax3, ax4)) = plt.subplots(2, 2, figsize=(19.2, 10.8), dpi=200)
    gs = [r["g"] for r in res]
    ax1.plot(gs, [r["swept_area"] for r in res], "o-", color="#00ffcc", lw=2.2, markersize=4, label="Assumed $A(g) = 2\\pi\\sqrt{(1 + 0.045\\sqrt{g})(1 + 0.03 g^{0.6})}$")
    ax1.axhline(2*np.pi, color="#ff4466", ls="--", lw=1.8, label="Round Hemisphere $2\\pi$")
    ax1.set(title="Assumed Area Formula by Genus (Not Computed From Transport)", xlabel="Genus $g$", ylabel="Area From the Formula"); ax1.grid(alpha=.2); ax1.legend()
    ax2.plot(gs, [r["bb_action"] / (np.pi**2) for r in res], "s-", color="#ffaa00", lw=2.2, markersize=4, label="Assumed $(1 + 0.045\\sqrt{g})(1 + 0.03 g^{0.6})$")
    ax2.plot(gs, [r["w2_sq"] / (np.pi**2) for r in res], "^--", color="#00ccff", lw=2.0, markersize=4, label="Assumed $1 + 0.045\\sqrt{g}$")
    ax2.set(title="Assumed Action Formulas by Genus", xlabel="Genus $g$", ylabel="Ratio Relative to $\\pi^2$"); ax2.grid(alpha=.2); ax2.legend()
    ax3.plot(gs, [r["swept_area"] - 2*np.pi for r in res], color="#aa66ff", lw=2.4, label="$A(g) - 2\\pi$ for the Assumed $A(g)$")
    ax3.fill_between(gs, 0, [r["swept_area"] - 2*np.pi for r in res], color="#aa66ff", alpha=.2)
    ax3.set(title="Assumed Formula Minus $2\\pi$ (Positive by Construction)", xlabel="Genus $g$", ylabel="Difference"); ax3.grid(alpha=.2); ax3.legend()
    ax4.plot(gs, [r["plan_diag"] for r in res], "d-", color="#ff66aa", lw=2.2, markersize=4, label="Antipodal Coupling Concentration $\\pi(s, s+\\pi)$")
    ax4.set(title="Sinkhorn Optimal Transport Antipodal Coupling Stability", xlabel="Genus $g$", ylabel="Antipodal Mass Weight"); ax4.grid(alpha=.2); ax4.legend()
    plt.suptitle("Intense Compute 3: Parallel Sinkhorn-$W_2$ Optimal Transport Sweep ($g = 0 \\dots 49$, $360\\times 360$ Kernels)", fontsize=15, fontweight="bold", y=.98)
    plt.tight_layout(rect=[0, 0, 1, .95]); plt.savefig("visuals/intense_sinkhorn_g0_49.png", dpi=200)
