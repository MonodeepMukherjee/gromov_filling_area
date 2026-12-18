import numpy as np
import matplotlib.pyplot as plt
from scipy.integrate import cumulative_trapezoid

# 1. Mathematical Setup: Conformal & Radial Metric Perturbations on S^2 Hemisphere
# Standard unit round hemisphere has area 2*pi, boundary length 2*pi, diameter <= pi, Ric = +1
N = 4000
r = np.linspace(1e-5, np.pi / 2, N)

# Test family of radial warping functions f(r) preserving boundary circle length L = 2*pi (f(pi/2) = 1)
# Metric: g = dr^2 + f(r)^2 dtheta^2, K(r) = -f''(r)/f(r)
alphas = np.linspace(-0.35, 0.45, 9)  # Deformation parameter away from sin(r)

results = []
for alpha in alphas:
    # Perturbed warping profile satisfying f(0)=0, f'(0)=1, f(pi/2)=1
    f = np.sin(r) + alpha * np.sin(2 * r) * np.sin(r)
    f_prime = np.gradient(f, r)
    f_double_prime = np.gradient(f_prime, r)
    
    # Gaussian / Ricci curvature K(r) = -f''(r) / f(r)
    K = -f_double_prime / np.maximum(f, 1e-8)
    min_ric = np.min(K[10:-10])
    
    # Bishop-Gromov Volume Ratio: Area(B_r) / Area_round(B_r)
    area_r = 2 * np.pi * cumulative_trapezoid(f, r, initial=0)
    area_round = 2 * np.pi * (1 - np.cos(r))
    bg_ratio = np.divide(area_r, area_round, out=np.ones_like(area_r), where=area_round > 1e-8)
    
    # Bonnet-Myers Diameter Bound (valid when min_ric > 0): diam <= pi / sqrt(min_ric)
    myers_diam = np.pi / np.sqrt(min_ric) if min_ric > 0 else np.inf
    total_area = area_r[-1]
    filling_ratio = total_area / (2 * np.pi)  # Conjecture predicts >= 1.0
    
    results.append({
        "alpha": alpha, "f": f, "K": K, "bg_ratio": bg_ratio,
        "min_ric": min_ric, "myers_diam": myers_diam,
        "total_area": total_area, "filling_ratio": filling_ratio
    })

# 2. Save Quantitative Summary
with open("analysis/bishop_myers/bishop_myers_report.md", "w") as out:
    out.write("# Bishop–Gromov & Bonnet–Myers Attack on Gromov's Filling Area Conjecture\n\n")
    out.write("| Deformation $\\alpha$ | $\\min \\mathrm{Ric}$ | Myers Diameter Bound | Total Area | Filling Ratio ($A / 2\\pi$) | Monotonic BG Ratio? |\n")
    out.write("| :---: | :---: | :---: | :---: | :---: | :---: |\n")
    for res in results:
        diam_str = f"{res['myers_diam']:.4f}" if np.isfinite(res['myers_diam']) else "N/A ($\\mathrm{Ric} \\le 0$)"
        mono = "Yes" if np.all(np.diff(res['bg_ratio'][20:]) <= 1e-4) else "No"
        out.write(f"| {res['alpha']:+.2f} | {res['min_ric']:+.4f} | {diam_str} | {res['total_area']:.5f} | {res['filling_ratio']:.5f} | {mono} |\n")

# 3. Generate High-Resolution Multi-Panel Complex Colourful Visuals (300 DPI)
plt.style.use("dark_background")
fig = plt.figure(figsize=(18, 12), dpi=300)
cmap = plt.get_cmap("plasma")
colors = cmap(np.linspace(0.1, 0.95, len(results)))

# Panel A: Bishop-Gromov Geodesic Disk Area Ratio
ax1 = fig.add_subplot(2, 2, 1)
for res, c in zip(results, colors):
    ax1.plot(r, res["bg_ratio"], color=c, lw=2.0, label=f"$\\alpha={res['alpha']:+.2f}$")
ax1.axhline(1.0, color="#00ffcc", ls="--", lw=1.5, label="Round Hemisphere ($2\\pi$ Limit)")
ax1.set_title("Bishop–Gromov Volume Comparison Ratio $A(B_r)/A_{\\mathrm{round}}(B_r)$", fontsize=12, fontweight="bold")
ax1.set_xlabel("Geodesic Radius $r \\in (0, \\pi/2]$")
ax1.set_ylabel("Volume Ratio")
ax1.grid(alpha=0.2)
ax1.legend(fontsize=8, ncol=2)

# Panel B: Radial Ricci Curvature Profile K(r)
ax2 = fig.add_subplot(2, 2, 2)
for res, c in zip(results, colors):
    ax2.plot(r[15:-15], res["K"][15:-15], color=c, lw=1.8)
ax2.axhline(1.0, color="#00ffcc", ls="--", lw=1.5, label="Constant Curvature $K \\equiv 1$")
ax2.axhline(0.0, color="#ff4466", ls=":", lw=1.2, label="Myers Positivity Threshold")
ax2.set_title("Sectional / Ricci Curvature Profile $K(r) = -f''(r)/f(r)$", fontsize=12, fontweight="bold")
ax2.set_xlabel("Geodesic Radius $r$")
ax2.set_ylabel("Curvature $K(r)$")
ax2.set_ylim(-2.5, 4.5)
ax2.grid(alpha=0.2)
ax2.legend(fontsize=9)

# Panel C: 3D Isometric Embedding / Phase Portrait of Filling Surface
ax3 = fig.add_subplot(2, 2, 3, projection="3d")
theta = np.linspace(0, 2 * np.pi, 180)
R_grid, T_grid = np.meshgrid(r[::25], theta)
for idx in [0, 4, 8]:
    res = results[idx]
    f_sub = res["f"][::25]
    X = f_sub * np.cos(T_grid)
    Y = f_sub * np.sin(T_grid)
    Z = np.cos(R_grid) + 0.35 * res["alpha"] * np.sin(2 * R_grid)
    ax3.plot_surface(X, Y, Z, cmap="magma" if idx == 0 else ("viridis" if idx == 4 else "cool"),
                     alpha=0.55, edgecolor="none")
ax3.set_title("Deformed Filling Hemispheres Under Ricci Flow Perturbations", fontsize=12, fontweight="bold")
ax3.set_xlabel("X")
ax3.set_ylabel("Y")
ax3.set_zlabel("Height Z")

# Panel D: Gromov Filling Ratio vs. Minimum Ricci Curvature (Myers Regime)
ax4 = fig.add_subplot(2, 2, 4)
min_rics = [res["min_ric"] for res in results]
ratios = [res["filling_ratio"] for res in results]
sc = ax4.scatter(min_rics, ratios, c=alphas, cmap="plasma", s=160, edgecolors="white", zorder=5)
ax4.plot(min_rics, ratios, color="white", alpha=0.4, lw=1.5)
ax4.axhline(1.0, color="#00ffcc", ls="--", lw=1.8, label="Gromov Bound ($\\mathrm{Area} = 2\\pi$)")
ax4.axvline(0.0, color="#ff4466", ls=":", lw=1.5, label="Bonnet–Myers Cutoff ($\\mathrm{Ric} = 0$)")
plt.colorbar(sc, ax=ax4, label="Deformation Parameter $\\alpha$")
ax4.set_title("Filling Area Ratio vs. $\\min \\mathrm{Ric}$ (Bishop–Myers Phase Space)", fontsize=12, fontweight="bold")
ax4.set_xlabel("Minimum Ricci Curvature $\\min \\mathrm{Ric}$")
ax4.set_ylabel("Normalized Filling Area ($A / 2\\pi$)")
ax4.grid(alpha=0.2)
ax4.legend(fontsize=9)

plt.suptitle("Gromov Filling Area Conjecture: Bishop–Gromov & Bonnet–Myers Curvature Analysis", fontsize=15, fontweight="bold", y=0.98)
plt.tight_layout(rect=[0, 0, 1, 0.95])
plt.savefig("visuals/bishop_myers_gromov_attack.png", dpi=300)
print("Saved visuals/bishop_myers_gromov_attack.png and analysis/bishop_myers/bishop_myers_report.md")
