import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def run_cat0_comparison():
    # Equilateral triangle of side length L = 1.5 across curvatures K = -1, 0, +1
    L = 1.5
    t = np.linspace(0.0, 1.0, 220)

    # 1. Euclidean (CAT(0) equality): d_E(z, p(t))^2 = (1 - t)*L^2 + t*L^2 - t*(1 - t)*L^2 = L^2 * (1 - t + t^2)
    d_euclid = L * np.sqrt(1.0 - t + t**2)

    # 2. Hyperbolic K = -1 (CAT(-1) < CAT(0) strictly thinner triangles):
    # Cosine law on triangle with sides (L, t*L) and angle alpha where cos(alpha) = (cosh^2 L - cosh L) / sinh^2 L:
    cos_alpha_h = (np.cosh(L)**2 - np.cosh(L)) / (np.sinh(L)**2)
    d_hyp = np.arccosh(np.cosh(L) * np.cosh(t * L) - np.sinh(L) * np.sinh(t * L) * cos_alpha_h)

    # 3. Spherical K = +1 (CAT(+1) > CAT(0) fatter triangles):
    cos_alpha_s = (np.cos(L) - np.cos(L)**2) / (np.sin(L)**2)
    d_sph = np.arccos(np.cos(L) * np.cos(t * L) + np.sin(L) * np.sin(t * L) * cos_alpha_s)

    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 2, figsize=(12.2, 4.6))

    # Panel 1: CAT(0) Geodesic Triangle Median Comparison d(z, gamma_{xy}(t))
    ax[0].plot(t, d_sph, "--", color="#d95f02", lw=2.2, label=r"Spherical ($K = +1$): Fatter ($d > d_{\mathbb{E}}$)")
    ax[0].plot(t, d_euclid, "-", color="#111111", lw=2.4, label=r"Euclidean CAT(0) ($K = 0$): $L\sqrt{1 - t + t^2}$")
    ax[0].plot(t, d_hyp, "-", color="#1b9e77", lw=2.4, label=r"Hyperbolic CAT(-1) ($K = -1$): Thinner ($d < d_{\mathbb{E}}$)")
    ax[0].fill_between(t, d_hyp, d_euclid, color="#1b9e77", alpha=0.14, label="CAT(0) Thinness Region ($K_g \\leq 0$)")
    ax[0].set(title="1. Cartan–Hadamard CAT(0) Triangle Comparison ($L = 1.5$)",
              xlabel="Geodesic Edge Parameter $t \\in [0, 1]$",
              ylabel=r"Vertex-to-Edge Distance $d(z, \gamma_{xy}(t))$")
    ax[0].grid(alpha=0.3); ax[0].legend(loc="upper center", fontsize=7.8)

    # Panel 2: Squared-Distance Deficit d_E^2 - d_K^2 >= 0 Across Side Lengths L
    L_grid = np.linspace(0.2, 2.5, 200)
    mid_euclid_sq = 0.75 * (L_grid ** 2)
    cos_ah = (np.cosh(L_grid)**2 - np.cosh(L_grid)) / (np.sinh(L_grid)**2)
    mid_hyp_sq = np.arccosh(np.cosh(L_grid) * np.cosh(0.5 * L_grid) - np.sinh(L_grid) * np.sinh(0.5 * L_grid) * cos_ah) ** 2
    ax[1].plot(L_grid, mid_euclid_sq - mid_hyp_sq, "-", color="#7570b3", lw=2.4,
               label=r"CAT(0) Midpoint Thinness Excess $d_{\mathbb{E}}(z, m)^2 - d_{\mathbb{H}^2}(z, m)^2$")
    ax[1].axhline(0.0, color="#111111", ls="--", lw=1.6, label="Euclidean Zero-Curvature Boundary")
    ax[1].set(title="2. CAT(0) Midpoint Squared-Distance Excess ($K_g \\leq 0$)",
              xlabel="Equilateral Triangle Side Length $L$",
              ylabel=r"Squared Distance Deficit $d_{\mathbb{E}}^2 - d_g^2 \geq 0$")
    ax[1].grid(alpha=0.3); ax[1].legend(loc="upper left", fontsize=8)

    fig.tight_layout()
    fig.savefig("visualizations/cartan_hadamard_cat0.png")
    plt.close(fig)

    out = {
        "triangle_side_L": L,
        "midpoint_dist_spherical": round(float(d_sph[len(t)//2]), 6),
        "midpoint_dist_euclidean_cat0": round(float(d_euclid[len(t)//2]), 6),
        "midpoint_dist_hyperbolic": round(float(d_hyp[len(t)//2]), 6),
        "cat0_thinness_verified": bool(np.all(d_hyp <= d_euclid + 1e-12)),
    }
    os.makedirs("results", exist_ok=True)
    with open("results/cartan_hadamard_cat0.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))

if __name__ == "__main__":
    run_cat0_comparison()
