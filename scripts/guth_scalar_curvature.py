import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def run_guth_scalar_curvature_analysis():
    kappas = np.linspace(0.25, 6.0, 240)
    # 1. Gromov-Lawson / Guth universal 1-Urysohn width ceiling: UW_1(M) <= 2*pi / sqrt(kappa)
    c_gl = 2.0 * np.pi
    uw_gl = c_gl / np.sqrt(kappas)

    # 2. Hemisphere calibration: at R_g = 2*K_g = 2 its width into finite trees is 2*pi/3 (proved in
    #    GromovFillingArea/UrysohnSummary.lean) => C_hemi = (2*pi/3) * sqrt(2)
    c_hemi = (2.0 * np.pi / 3.0) * np.sqrt(2.0)
    uw_hemi = c_hemi / np.sqrt(kappas)

    # 3. Maximum admissible scalar curvature kappa_max(sys_1) = 9 * C_hemi^2 / sys_1^2
    sys_vals = np.linspace(0.8, 4.0, 220)
    kappa_cap_hemi = 9.0 * (c_hemi ** 2) / (sys_vals ** 2)
    kappa_cap_gl = 9.0 * (c_gl ** 2) / (sys_vals ** 2)

    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 2, figsize=(12.2, 4.6))

    # Panel 1: Urysohn Width Ceiling C / sqrt(kappa) vs Scalar Curvature kappa
    ax[0].plot(kappas, uw_gl, "-", color="#7570b3", lw=2.3,
               label=r"Gromov–Lawson Ceiling $\frac{2\pi}{\sqrt{\kappa}}$")
    ax[0].plot(kappas, uw_hemi, "--", color="#1b9e77", lw=2.2,
               label=r"Hemisphere Scaling $\frac{2\pi}{3}\sqrt{2/\kappa}$")
    ax[0].scatter([2.0], [2.0 * np.pi / 3.0], color="#d95f02", s=65, zorder=5,
                  label=r"Unit Hemisphere $\mathbb{S}^2_+$ ($R_g = 2$, $\operatorname{UW}_1 = 2\pi/3$)")
    ax[0].set(title=r"1. Guth Scalar Curvature Width Bound $\operatorname{UW}_1(M) \leq C / \sqrt{\kappa}$",
              xlabel=r"Scalar Curvature Lower Bound $\kappa$ ($R_g \geq \kappa$)",
              ylabel=r"Maximal 1-Urysohn Width $\operatorname{UW}_1(M, g)$", ylim=(0, 8.5))
    ax[0].grid(alpha=0.3); ax[0].legend(loc="upper right", fontsize=8)

    # Panel 2: Macroscopic Scalar Curvature Cap on Essential Fillings (kappa <= 9*C^2 / sys_1^2)
    ax[1].semilogy(sys_vals, kappa_cap_gl, "-", color="#7570b3", lw=2.3,
                   label=r"Universal Curvature Cap $\frac{36\pi^2}{\operatorname{sys}_1^2}$")
    ax[1].semilogy(sys_vals, kappa_cap_hemi, "--", color="#1b9e77", lw=2.2,
                   label=r"With the Hemisphere's Constant $\frac{8\pi^2}{\operatorname{sys}_1^2}$ (Not a Bound)")
    ax[1].axvline(np.pi, color="#d95f02", ls=":", lw=2.0, label=r"Antipodal Systole $\operatorname{sys}_1 = \pi$")
    ax[1].set(title=r"2. Scalar Curvature Obstruction ($\kappa \leq 9C^2 / \operatorname{sys}_1^2$)",
              xlabel=r"1-Systole Length $\operatorname{sys}_1(M, g)$",
              ylabel=r"Maximal Scalar Curvature $\kappa$ (Log Scale)")
    ax[1].grid(True, which="both", alpha=0.3); ax[1].legend(loc="upper right", fontsize=8)

    fig.tight_layout()
    fig.savefig("visualizations/guth_scalar_curvature.png")
    plt.close(fig)

    out = {
        "unit_hemisphere_scalar_curvature": 2.0,
        "unit_hemisphere_uw1": round(float(2.0 * np.pi / 3.0), 6),
        "c_hemi_constant": round(float(c_hemi), 6),
        "c_gromov_lawson_constant": round(float(c_gl), 6),
        "max_kappa_at_sys_pi_hemi": round(float(9.0 * (c_hemi ** 2) / (np.pi ** 2)), 6),
    }
    os.makedirs("results", exist_ok=True)
    with open("results/guth_scalar_curvature.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))

if __name__ == "__main__":
    run_guth_scalar_curvature_analysis()
