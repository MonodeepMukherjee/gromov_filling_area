import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def run_bonnet_myers_analysis():
    K_vals = np.linspace(0.25, 3.0, 240)
    diam_bm = np.pi / np.sqrt(K_vals)

    # Bishop-Gromov / spherical cap area of radius R = pi / (2 * sqrt(K)) in constant curvature K:
    # Area_K(R) = (2*pi / K) * (1 - cos(sqrt(K) * R))
    # At R = pi / 2 (antipodal isometric radius): Area_K(pi/2) = (2*pi / K) * (1 - cos(sqrt(K) * pi / 2))
    area_cap_pi_half = (2.0 * np.pi / K_vals) * (1.0 - np.cos(np.sqrt(K_vals) * (np.pi / 2.0)))

    # Index form I(V, V) = (pi^2 / L^2 - K) * (L / 2) for K = 1.0 across geodesic lengths L
    L_vals = np.linspace(1.2, 4.2, 220)
    index_form_K1 = ((np.pi ** 2) / (L_vals ** 2) - 1.0) * (0.5 * L_vals)

    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 2, figsize=(12.2, 4.6))

    # Panel 1: Bonnet-Myers Diameter Ceiling pi / sqrt(K) & Isometric Filling Cut K <= 1
    ax[0].plot(K_vals, diam_bm, "-", color="#7570b3", lw=2.4,
               label=r"Bonnet–Myers Ceiling $\operatorname{diam}(M) \leq \pi / \sqrt{K}$")
    ax[0].axhline(np.pi, color="#1b9e77", ls="--", lw=2.0, label=r"Isometric Antipodal Floor $\operatorname{diam} \geq \pi$")
    ax[0].axvline(1.0, color="#d95f02", ls=":", lw=1.8, label=r"Cheng Rigidity Threshold $K = 1$ ($\mathbb{S}^2_+$)")
    ax[0].scatter([1.0], [np.pi], color="#d95f02", s=65, zorder=5, label=r"Unit Hemisphere $\mathbb{S}^2_+$ ($K=1, \operatorname{diam}=\pi$)")
    ax[0].fill_between(K_vals, np.pi, diam_bm, where=(K_vals <= 1.0), color="#1b9e77", alpha=0.14,
                       label="Admissible Positive-Curvature Fillings ($K \\leq 1$)")
    ax[0].set(title=r"1. Bonnet–Myers Diameter & Cheng Rigidity ($\operatorname{Ric}_g \geq (n-1)K$)",
              xlabel=r"Sectional / Ricci Curvature Bound $K$", ylabel=r"Geodesic Diameter $\operatorname{diam}(M, g)$", ylim=(1.6, 6.5))
    ax[0].grid(alpha=0.3); ax[0].legend(loc="upper right", fontsize=7.8)

    # Panel 2: Second-Variation Index Form I(V, V) Stability & Conjugate Point L = pi / sqrt(K)
    ax[1].plot(L_vals, index_form_K1, "-", color="#d95f02", lw=2.4,
               label=r"Index Form $I(V,V) = \frac{L}{2}\left(\frac{\pi^2}{L^2} - K\right)$ ($K=1$)")
    ax[1].axhline(0.0, color="#111111", ls="--", lw=1.6, label="Conjugate Point Threshold $I(V,V) = 0$")
    ax[1].axvline(np.pi, color="#1b9e77", ls=":", lw=2.0, label=r"First Conjugate Point $L = \pi / \sqrt{K} = \pi$")
    ax[1].fill_between(L_vals, 0.0, index_form_K1, where=(L_vals <= np.pi), color="#1b9e77", alpha=0.14,
                       label="Minimizing Geodesic Regime ($L \\leq \\pi$)")
    ax[1].set(title="2. Geodesic Second-Variation Index Form Stability",
              xlabel="Geodesic Segment Length $L$", ylabel="Index Form Value $I(V, V)$")
    ax[1].grid(alpha=0.3); ax[1].legend(loc="upper right", fontsize=8)

    fig.tight_layout()
    fig.savefig("visualizations/bonnet_myers_rigidity.png")
    plt.close(fig)

    out = {
        "hemisphere_curvature_K": 1.0,
        "hemisphere_diameter": round(float(np.pi), 6),
        "hemisphere_area_at_K1": round(float(area_cap_pi_half[np.argmin(np.abs(K_vals - 1.0))]), 6),
        "max_K_for_isometric_filling": 1.0,
    }
    os.makedirs("results", exist_ok=True)
    with open("results/bonnet_myers_rigidity.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))

if __name__ == "__main__":
    run_bonnet_myers_analysis()
