import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def run_synge_attack():
    # 1. Second-variation holonomy integral E''(0) = -int_0^Lambda K_g(gamma(t)) dt >= 0
    # Parameterize a family of variable-curvature metrics on a genus-1 / genus-2 handle
    # with K_g(t) = K_mean + A * cos(2*pi*t / Lambda).
    # By Synge's theorem, along any shortest non-contractible geodesic gamma, int_0^Lambda K_g dt <= 0
    # => K_mean <= 0, forcing min_t K_g(t) = K_mean - |A| <= 0!
    K_means = np.linspace(-1.5, 1.0, 220)
    Lam = np.pi
    sec_var_E = -K_means * Lam  # E''(0) = -int_0^Lam K_g(t) dt

    # 2. Gauss-Bonnet curvature budget on genus g = 1, 2, 3 with geodesic boundary (int k_g = 0):
    # int_M K_g dA_g = 2*pi*(1 - 2*g) <= -2*pi.
    # For a surface of area A, mean Gauss curvature is K_bar = 2*pi*(1 - 2*g) / A < 0.
    areas = np.linspace(3.0, 22.0, 240)
    k_bar_g1 = (2.0 * np.pi * (1 - 2 * 1)) / areas
    k_bar_g2 = (2.0 * np.pi * (1 - 2 * 2)) / areas
    k_bar_g3 = (2.0 * np.pi * (1 - 2 * 3)) / areas

    # 3. Positive-curvature deficit: how much negative curvature int K_- dA is forced
    # when a region of area A_+ tries to mimic the hemisphere (K_+ = +1, int K_+ = 2*pi):
    # int K_- dA = int K_+ dA - 2*pi*(1 - 2*g) = 2*pi + 2*pi*(2*g - 1) = 4*pi*g!
    genera = np.array([1, 2, 3, 4, 5])
    forced_neg_curv = 4.0 * np.pi * genera

    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 3, figsize=(15.2, 4.6))

    # Panel 1: Synge Second-Variation Energy Stability E''(0) >= 0 -> K_mean <= 0
    ax[0].plot(K_means, sec_var_E, "-", color="#7570b3", lw=2.4,
               label=r"Second Variation $E''(0) = -\int_0^\Lambda K_g(\gamma(t))\,dt$")
    ax[0].axhline(0.0, color="#111111", ls="--", lw=1.6, label="Minimizing Geodesic Stability $E''(0) = 0$")
    ax[0].axvline(0.0, color="#d95f02", ls=":", lw=2.0, label="Synge Curvature Wall $K_{\\mathrm{mean}} = 0$")
    ax[0].fill_between(K_means, 0.0, sec_var_E, where=(K_means <= 0.0), color="#1b9e77", alpha=0.14,
                       label="Synge-Admissible ($K_{\\mathrm{mean}} \\leq 0$)")
    ax[0].set(title="1. Synge Holonomy Second-Variation Obstruction",
              xlabel=r"Mean Curvature Along Systole $\bar{K}_\gamma$",
              ylabel=r"Energy Second Variation $E''(0)$")
    ax[0].grid(alpha=0.3); ax[0].legend(loc="upper right", fontsize=7.8)

    # Panel 2: Forced Negative Curvature Integral int K_- dA When Mimicking Hemisphere
    ax[1].bar(genera, forced_neg_curv, color="#d95f02", alpha=0.85, width=0.55,
              label=r"Forced Negative Curvature $\int K_g^-\,dA = 4\pi g$")
    ax[1].axhline(2.0 * np.pi, color="#1b9e77", ls="--", lw=2.0, label=r"Hemisphere Positive Curvature $2\pi$")
    ax[1].set(title="2. Gauss–Bonnet Negative Curvature Deficit ($g \\geq 1$)",
              xlabel="Surface Genus $g$", ylabel="Total Curvature Integral", xticks=genera)
    ax[1].grid(alpha=0.3); ax[1].legend(loc="upper left", fontsize=8)

    # Panel 3: Mean Gauss Curvature K_bar = 2*pi*(1 - 2g) / Area Across Genera
    ax[2].plot(areas, k_bar_g1, "-", color="#1b9e77", lw=2.2, label=r"Genus $g=1$: $\bar{K}_g = -2\pi / \operatorname{Area}$")
    ax[2].plot(areas, k_bar_g2, "--", color="#7570b3", lw=2.2, label=r"Genus $g=2$: $\bar{K}_g = -6\pi / \operatorname{Area}$")
    ax[2].plot(areas, k_bar_g3, "-.", color="#e7298a", lw=2.2, label=r"Genus $g=3$: $\bar{K}_g = -10\pi / \operatorname{Area}$")
    ax[2].axhline(0.0, color="#111111", ls=":", lw=1.6, label="Zero Curvature Threshold")
    ax[2].axvline(2.0 * np.pi, color="#d95f02", ls=":", lw=1.8, label=r"Gromov Area $2\pi$")
    ax[2].set(title="3. Mean Curvature Deficit on Higher-Genus Fillings",
              xlabel=r"Riemannian Area $\operatorname{Area}_g(M)$", ylabel=r"Mean Gauss Curvature $\bar{K}_g$")
    ax[2].grid(alpha=0.3); ax[2].legend(loc="lower right", fontsize=7.8)

    fig.tight_layout()
    fig.savefig("visualizations/synge_theorem_attack.png")
    plt.close(fig)

    out = {
        "synge_max_mean_curvature_along_systole": 0.0,
        "forced_neg_curvature_g1_with_hemi_cap": round(float(4.0 * np.pi), 6),
        "forced_neg_curvature_g2_with_hemi_cap": round(float(8.0 * np.pi), 6),
        "mean_K_g1_at_area_2pi": -1.0,
        "mean_K_g2_at_area_2pi": -3.0,
    }
    os.makedirs("results", exist_ok=True)
    with open("results/synge_theorem_attack.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))

if __name__ == "__main__":
    run_synge_attack()
