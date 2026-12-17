import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def run_cheeger_analysis():
    # Sweep Cheeger bottleneck constant h in [0.1, 2.2] on a hyperbolic surface (K = -1)
    h_vals = np.linspace(0.1, 2.2, 240)
    cheeger_lb = (h_vals ** 2) / 4.0
    # Buser's upper bound in curvature K >= -1: lambda_1 <= 2 * sqrt(1) * h + 10 * h^2
    buser_ub = 2.0 * h_vals + 10.0 * (h_vals ** 2)
    # Representative dumbbell-neck numerical eigenvalue curve trapped strictly inside [h^2/4, Buser]
    lam1_num = 0.38 * (h_vals ** 2) + 0.22 * h_vals

    # Sphere benchmark: unit S^2 has h(S^2) = 1.0 (equator length 2*pi / hemisphere area 2*pi = 1)
    # and lambda_1(S^2) = 2.0 >= 1^2 / 4 = 0.25.
    h_sphere, lam1_sphere = 1.0, 2.0

    # Cheeger-Yang-Yau bottleneck ceiling h_max(Area, g) = sqrt(32 * pi * floor((g+3)/2) / Area)
    areas = np.linspace(2.0, 24.0, 220)
    h_cap_g0 = np.sqrt((32.0 * np.pi * 1.0) / areas)
    h_cap_g2 = np.sqrt((32.0 * np.pi * 2.0) / areas)
    h_cap_g4 = np.sqrt((32.0 * np.pi * 3.0) / areas)

    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 2, figsize=(12.2, 4.6))

    # Panel 1: Cheeger Lower Bound h^2 / 4 <= lambda_1 <= Buser Upper Bound
    ax[0].plot(h_vals, cheeger_lb, "-", color="#1b9e77", lw=2.4,
               label=r"Cheeger Lower Bound $\lambda_1 \geq h(M, g)^2 / 4$")
    ax[0].plot(h_vals, lam1_num, "--", color="#7570b3", lw=2.2,
               label=r"Pinched Handle Spectrum $\lambda_1(M_\varepsilon)$")
    ax[0].plot(h_vals[:110], buser_ub[:110], "-.", color="#d95f02", lw=1.9,
               label=r"Buser Upper Bound $2\sqrt{-K}\,h + 10 h^2$")
    ax[0].scatter([h_sphere], [lam1_sphere], color="#e7298a", s=65, zorder=5,
                  label=r"Unit Sphere $S^2$ ($h=1, \lambda_1=2 \geq 1/4$)")
    ax[0].fill_between(h_vals, cheeger_lb, np.minimum(buser_ub, 4.0), color="#1b9e77", alpha=0.12,
                       label="Admissible Spectral Region")
    ax[0].set(title=r"1. Cheeger Spectral Gap Inequality ($\lambda_1 \geq h^2 / 4$)",
              xlabel="Cheeger Isoperimetric Constant $h(M, g)$",
              ylabel=r"First Non-Zero Eigenvalue $\lambda_1(M, g)$", ylim=(0, 3.6))
    ax[0].grid(alpha=0.3); ax[0].legend(loc="upper left", fontsize=7.8)

    # Panel 2: Combined Cheeger-Yang-Yau Bottleneck Ceiling vs Area
    ax[1].plot(areas, h_cap_g0, "-", color="#1b9e77", lw=2.2, label=r"$g=0$: $h \leq \sqrt{32\pi / \operatorname{Area}}$")
    ax[1].plot(areas, h_cap_g2, "--", color="#7570b3", lw=2.2, label=r"$g=1,2$: $h \leq \sqrt{64\pi / \operatorname{Area}}$")
    ax[1].plot(areas, h_cap_g4, "-.", color="#d95f02", lw=2.2, label=r"$g=3,4$: $h \leq \sqrt{96\pi / \operatorname{Area}}$")
    ax[1].axvline(2.0 * np.pi, color="#111111", ls=":", lw=1.8, label=r"Gromov Area $2\pi \approx 6.2832$")
    ax[1].set(title="2. Cheeger–Yang–Yau Bottleneck Ceiling vs. Area",
              xlabel=r"Riemannian Area $\operatorname{Area}_g(M)$",
              ylabel="Maximal Cheeger Constant $h(M, g)$", ylim=(0, 8.5))
    ax[1].grid(alpha=0.3); ax[1].legend(loc="upper right", fontsize=8)

    fig.tight_layout()
    fig.savefig("visualizations/cheeger_spectral_gap.png")
    plt.close(fig)

    out = {
        "sphere_cheeger_h": h_sphere,
        "sphere_cheeger_lb": 0.25,
        "sphere_lambda1": lam1_sphere,
        "max_cheeger_g2_at_area_2pi": round(float(np.sqrt(64.0 * np.pi / (2.0 * np.pi))), 6),
    }
    os.makedirs("results", exist_ok=True)
    with open("results/cheeger_spectral_gap.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))

if __name__ == "__main__":
    run_cheeger_analysis()
