import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def run_filling_radius_analysis():
    # Katz's exact filling radius of the unit 2-sphere S^2 (Area = 4*pi):
    # FillRad(S^2) = (1/2) * arccos(-1/3) ~ 0.9553166
    fillrad_s2 = float(0.5 * np.arccos(-1.0 / 3.0))
    area_s2 = float(4.0 * np.pi)
    c2_katz = float(fillrad_s2 / np.sqrt(area_s2))

    # sys_1(M) <= 6 * FillRad(M) is Gromov's theorem. His universal constant in
    # FillRad(M) <= C * sqrt(Area(M)) is much larger than the round sphere's c2_katz used below,
    # so the chained curve is only what the sphere's constant would give, not a bound:
    sys_vals = np.linspace(0.5, 4.5, 220)
    fillrad_min = sys_vals / 6.0

    # Area curves:
    # 1. Filling-radius chain with the round sphere's constant: (sys_1 / (6 * c_2))^2
    area_gromov_chain = (fillrad_min / c2_katz) ** 2
    # 2. Loewner sharp g=1 bound: Area(M) >= (sqrt(3)/2) * sys_1^2
    area_loewner = (np.sqrt(3.0) / 2.0) * (sys_vals ** 2)
    # 3. Sharp Gromov hemisphere target 2*pi when sys_1 = pi (antipodal geodesic loop 2*pi)
    area_hemi_target = (2.0 / np.pi) * (sys_vals ** 2)

    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 2, figsize=(12.0, 4.6))

    # Panel 1: how the filling radius of a round sphere scales with its area
    areas = np.linspace(0.5, 16.0, 220)
    ax[0].plot(areas, c2_katz * np.sqrt(areas), "-", color="#7570b3", lw=2.3,
               label=rf"Round Spheres $c_2 \sqrt{{\operatorname{{Area}}}}$ ($c_2 \approx {c2_katz:.4f}$)")
    ax[0].scatter([area_s2], [fillrad_s2], color="#d95f02", s=65, zorder=5,
                  label=rf"Round $S^2$: $\operatorname{{Area}}=4\pi$, $\operatorname{{FillRad}}=\frac{{1}}{{2}}\arccos(-\frac{{1}}{{3}})$")
    ax[0].axvline(2.0 * np.pi, color="#1b9e77", ls="--", lw=1.8, label=r"Hemisphere Area $2\pi \approx 6.2832$")
    ax[0].set(title=r"1. Filling Radius of Round Spheres vs. Area",
              xlabel=r"Riemannian Area $\operatorname{Area}_g(M)$", ylabel=r"Filling Radius $\operatorname{FillRad}(M, g)$")
    ax[0].grid(alpha=0.3); ax[0].legend(loc="upper left", fontsize=8)

    # Panel 2: Chained Inequality sys_1(M) <= 6 * FillRad(M) <= 6 * c_2 * sqrt(Area(M))
    ax[1].plot(sys_vals, area_loewner, "-", color="#1b9e77", lw=2.3, label=r"Loewner Sharp ($g=1$): $\frac{\sqrt{3}}{2}\operatorname{sys}_1^2$")
    ax[1].plot(sys_vals, area_hemi_target, "--", color="#d95f02", lw=2.1, label=r"Hemisphere Scaling: $\frac{2}{\pi}\operatorname{sys}_1^2$")
    ax[1].plot(sys_vals, area_gromov_chain, "-.", color="#7570b3", lw=2.2,
               label=r"Chain With the Sphere’s $c_2$: $\frac{1}{36 c_2^2}\operatorname{sys}_1^2$")
    ax[1].axhline(2.0 * np.pi, color="#111111", ls=":", lw=1.8, label=r"Round Hemisphere $2\pi$")
    ax[1].set(title=r"2. Systole-to-Area Chain ($\operatorname{sys}_1 \leq 6\operatorname{FillRad}$)",
              xlabel=r"1-Systole Length $\operatorname{sys}_1(M, g)$", ylabel=r"Area (Only the Loewner Curve Is a Proved Bound)")
    ax[1].grid(alpha=0.3); ax[1].legend(loc="upper left", fontsize=8)

    fig.tight_layout()
    fig.savefig("visualizations/gromov_filling_radius.png")
    plt.close(fig)

    out = {
        "katz_sphere_fillrad": round(fillrad_s2, 6),
        "katz_sphere_area": round(area_s2, 6),
        "katz_c2_constant": round(c2_katz, 6),
        "chained_area_coeff_1_over_36_c2_sq": round(float(1.0 / (36.0 * (c2_katz ** 2))), 6),
    }
    os.makedirs("results", exist_ok=True)
    with open("results/gromov_filling_radius.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))

if __name__ == "__main__":
    run_filling_radius_analysis()
