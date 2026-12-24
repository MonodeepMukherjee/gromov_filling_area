import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def run_hyperbolic_manifolds_attack():
    # 1. Gauss-Bonnet exact area vs genus g >= 1 on hyperbolic fillings with geodesic boundary
    genera = np.array([1, 2, 3, 4, 5, 6])
    gb_areas = 2.0 * np.pi * (2 * genera - 1)
    ratios = gb_areas / (2.0 * np.pi)

    # 2. Hyperbolic Poincare disk geodesic chords & antipodal horocycle clearance
    # On hyperbolic disk of boundary circumference L = 2*pi:
    # 2*pi * sinh(R_hyp) = 2*pi  =>  R_hyp = arcsinh(1) = ln(1 + sqrt(2)) ~ 0.88137
    # Hyperbolic diameter = 2 * arcsinh(1) ~ 1.76275 < pi!
    # Therefore, a genus-0 hyperbolic disk CANNOT be an isometric filling of S^1 (length 2*pi),
    # For g >= 1 a hyperbolic surface with geodesic boundary has Area = 2*pi*(2g - 1); whether antipodal
    # boundary points stay at distance >= pi depends on the surface and is not checked here.
    R_hyp_disk = float(np.arcsinh(1.0))
    diam_hyp_disk = 2.0 * R_hyp_disk
    area_hyp_disk = float(2.0 * np.pi * (np.cosh(R_hyp_disk) - 1.0))

    # 3. Variable geodesic curvature k_g boundary sweep on genus-1 & genus-2 hyperbolic surfaces:
    # Area_hyp(M) = 2*pi*(2g - 1) + int_{∂M} k_g ds
    k_vals = np.linspace(-0.8, 0.8, 200)
    area_g1_k = 2.0 * np.pi * 1 + 2.0 * np.pi * k_vals
    area_g2_k = 2.0 * np.pi * 3 + 2.0 * np.pi * k_vals

    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 3, figsize=(15.0, 4.6))

    # Panel A: Poincare Disk Hyperbolic Geodesic Web (showing diameter = 2*arcsinh(1) < pi)
    th = np.linspace(0, 2*np.pi, 300)
    ax[0].plot(np.cos(th), np.sin(th), "k-", lw=2.2, label=r"Boundary $S^1$ ($L_{\mathrm{hyp}} = 2\pi$)")
    # Draw orthogonal hyperbolic geodesics in Poincare disk of radius tanh(R_hyp / 2)
    r_p = np.tanh(R_hyp_disk / 2.0)
    ax[0].plot(r_p * np.cos(th), r_p * np.sin(th), "--", color="#d95f02", lw=2,
               label=rf"Poincaré Disk ($2R_{{\mathrm{{hyp}}}} \approx {diam_hyp_disk:.3f} < \pi$)")
    for ang in np.linspace(0, np.pi, 8, endpoint=False):
        ax[0].plot([-r_p*np.cos(ang), r_p*np.cos(ang)], [-r_p*np.sin(ang), r_p*np.sin(ang)],
                   color="#1b9e77", alpha=0.65, lw=1.4)
    ax[0].set(title=r"1. Hyperbolic Disk Shortcut ($2R_{\mathrm{hyp}} < \pi$)", xlabel="$x$", ylabel="$y$", aspect="equal")
    ax[0].grid(alpha=0.25); ax[0].legend(loc="upper right", fontsize=7.8)

    # Panel B: Gauss-Bonnet Hyperbolic Area 2*pi*(2g - 1) across Genera g >= 1
    ax[1].bar(genera, gb_areas, color="#7570b3", alpha=0.85, width=0.55, label=r"Hyperbolic Area $2\pi(2g - 1)$")
    ax[1].axhline(2.0 * np.pi, color="#1b9e77", ls="--", lw=2.2, label=r"Round Hemisphere $2\pi \approx 6.2832$")
    ax[1].set(title=r"2. Gauss-Bonnet Area ($g \geq 1 \Rightarrow \geq 2\pi$)", xlabel="Surface Genus $g$", ylabel="Hyperbolic Area", xticks=genera)
    ax[1].grid(alpha=0.3); ax[1].legend(loc="upper left")

    # Panel C: Geodesic Curvature k_g Perturbation on ∂M
    ax[2].plot(k_vals, area_g1_k, color="#d95f02", lw=2.2, label=r"Genus 1: $2\pi(1 + \bar{k}_g)$")
    ax[2].plot(k_vals, area_g2_k, color="#7570b3", lw=2.2, label=r"Genus 2: $2\pi(3 + \bar{k}_g)$")
    ax[2].axhline(2.0 * np.pi, color="#1b9e77", ls="--", lw=2.0, label=r"Round Hemisphere $2\pi$")
    ax[2].axvline(0.0, color="#111", ls=":", lw=1.4, label=r"Geodesic Boundary ($\bar{k}_g = 0$)")
    ax[2].set(title=r"3. Gauss-Bonnet Boundary Curvature Sweep", xlabel=r"Mean Boundary Curvature $\bar{k}_g$", ylabel="Area")
    ax[2].grid(alpha=0.3); ax[2].legend(loc="upper left", fontsize=8)

    fig.tight_layout(); fig.savefig("visualizations/hyperbolic_manifolds_attack.png"); plt.close(fig)

    summary = {
        "hyperbolic_disk_radius": round(R_hyp_disk, 6),
        "hyperbolic_disk_diameter": round(diam_hyp_disk, 6),
        "hyperbolic_disk_area": round(area_hyp_disk, 6),
        "disk_fails_isometric_condition": bool(diam_hyp_disk < np.pi),
        "genus_1_geodesic_bnd_area": round(2.0 * np.pi, 6),
        "genus_2_geodesic_bnd_area": round(6.0 * np.pi, 6),
    }
    os.makedirs("results", exist_ok=True)
    with open("results/hyperbolic_manifolds_attack.json", "w") as f:
        json.dump(summary, f, indent=2)
    print(json.dumps(summary, indent=2))

if __name__ == "__main__":
    run_hyperbolic_manifolds_attack()
