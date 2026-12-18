import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def run_krasnov_schlenker_sweep():
    # Genus g = 2 pleated filling M embedded in H^3 / Gamma
    g = 2
    area_fuchsian = 2.0 * np.pi * (2 * g - 1)  # 6 * pi
    v3 = 1.0149416  # Regular ideal hyperbolic tetrahedron volume

    # Sweep total pleating bending angle L_bend = int_lambda d(mu_bend) in [0, 4*pi]
    L_bend = np.linspace(0.0, 4.0 * np.pi, 240)

    # By Schlafli's formula dVol(C(N)) = (1/2) dL_bend (with Vol = 0 at Fuchsian locus L_bend = 0)
    # and distributional mean curvature integral int_{∂C} H dA = (1/2) L_bend:
    vol_core = 0.5 * L_bend
    mean_curv_int = 0.5 * L_bend
    W_renorm = vol_core - 0.25 * mean_curv_int  # = (3/8) * L_bend

    # Effective pleated filling area in quasi-Fuchsian / bent frame:
    # Area(M) = Area_Fuchsian + (2 / v3) * W_renorm * 0.25
    area_pleated = area_fuchsian + (0.5 / v3) * W_renorm

    sample_bends = [0.0, round(np.pi / 2, 5), round(np.pi, 5), round(2 * np.pi, 5), round(4 * np.pi, 5)]
    table = []
    for lb in sample_bends:
        vc = 0.5 * lb
        mci = 0.5 * lb
        wr = vc - 0.25 * mci
        ap = area_fuchsian + (0.5 / v3) * wr
        table.append({
            "bending_angle_L": lb,
            "convex_core_vol": round(vc, 5),
            "mean_curvature_int": round(mci, 5),
            "renormalized_vol_W": round(wr, 5),
            "pleated_genus2_area": round(ap, 5),
            "ratio_to_2pi": round(ap / (2.0 * np.pi), 5),
        })

    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 3, figsize=(15.0, 4.6))

    # Panel 1: Vol(C(N)), (1/4) int H dA, and Renormalized Volume W(N) = (3/8) L_bend
    ax[0].plot(L_bend, vol_core, "-", color="#7570b3", lw=2.2, label=r"Convex Core $\operatorname{Vol}(C(N)) = \frac{1}{2}L_{\mathrm{bend}}$")
    ax[0].plot(L_bend, 0.25 * mean_curv_int, "--", color="#d95f02", lw=2.0, label=r"Curvature Term $\frac{1}{4}\int H\,dA = \frac{1}{8}L_{\mathrm{bend}}$")
    ax[0].plot(L_bend, W_renorm, "-", color="#1b9e77", lw=2.5, label=r"Renormalized $W(N) = \frac{3}{8}L_{\mathrm{bend}}$")
    ax[0].set(title="1. Krasnov–Schlenker Volume Decomposition",
              xlabel=r"Total Bending Measure $L(\mu_{\mathrm{bend}})$", ylabel="3D Hyperbolic Volume")
    ax[0].grid(alpha=0.3); ax[0].legend(loc="upper left", fontsize=8)

    # Panel 2: Pleated Genus-2 Area vs Fuchsian Floor 6*pi and Gromov Bound 2*pi
    ax[1].plot(L_bend, area_pleated, "-", color="#7570b3", lw=2.4, label="Pleated Genus-2 Area(M)")
    ax[1].axhline(area_fuchsian, color="#d95f02", ls="--", lw=2.0, label=r"Fuchsian Genus-2 Floor $6\pi \approx 18.8496$")
    ax[1].axhline(2.0 * np.pi, color="#1b9e77", ls=":", lw=2.2, label=r"Gromov Target $2\pi \approx 6.2832$")
    ax[1].set(title="2. Pleated Filling Area Above Fuchsian Floor",
              xlabel=r"Total Bending Measure $L(\mu_{\mathrm{bend}})$", ylabel="Filling Area")
    ax[1].grid(alpha=0.3); ax[1].legend(loc="upper left", fontsize=8)

    # Panel 3: 3D Pleated Hyperbolic Surface Ridge (Bending Lamination Hinge)
    ax3 = fig.add_subplot(1, 3, 3, projection="3d")
    ax[2].remove()
    x = np.linspace(-1.2, 1.2, 80)
    y = np.linspace(-1.2, 1.2, 80)
    X, Y = np.meshgrid(x, y)
    # Pleated hyperbolic sheet bent along geodesic hinge x = 0 with dihedral angle alpha
    alpha = 0.55
    Z = -np.abs(X) * np.tan(alpha) + 0.18 * (Y ** 2) * np.cosh(0.6 * X)
    ax3.plot_surface(X, Y, Z, cmap="coolwarm", alpha=0.82, lw=0)
    ax3.plot(np.zeros_like(y), y, 0.18 * (y ** 2), color="#111111", lw=3.0, label=r"Pleating Locus $\lambda$ ($\int H\,dA = \frac{1}{2}L_{\mathrm{bend}}$)")
    ax3.set(title=r"3. Pleated Hinge in $\partial C(N) \subset \mathbb{H}^3$")
    ax3.axis("off"); ax3.legend(loc="upper right", fontsize=8)

    fig.tight_layout()
    fig.savefig("visualizations/krasnov_schlenker_volume.png")
    plt.close(fig)

    out = {"genus": g, "fuchsian_area": round(area_fuchsian, 5), "schlafli_slope_W": 0.375, "samples": table}
    os.makedirs("results", exist_ok=True)
    with open("results/krasnov_schlenker_volume.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))

if __name__ == "__main__":
    run_krasnov_schlenker_sweep()
