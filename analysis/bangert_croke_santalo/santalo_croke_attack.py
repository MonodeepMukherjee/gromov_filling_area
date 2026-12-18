import numpy as np
import matplotlib.pyplot as plt
from scipy.integrate import simpson

# 1. Mathematical Setup: Bangert-Croke & Santalo Integral-Geometric Attack
# For any simple Riemannian filling disk (D^2, g) of boundary S^1 (length L = 2*pi):
# - Unit tangent bundle volume: Vol(U(D^2)) = 2 * pi * Area(D^2).
# - Santalo's Formula (when all geodesics exit cleanly without trapped orbits):
#     pi * Area(D^2) = int_0^{2*pi} int_{-pi/2}^{pi/2} l(s, theta) * cos(theta) dtheta ds
#   where l(s, theta) is the geodesic chord length entering at s with inward angle theta.
# - Boundary distance lower bound: l(s, theta) >= d_{dD}(s, s_exit(s, theta)) = |Delta s| (mod 2*pi).
# - On the round hemisphere: l_round(theta) = pi for ALL inward angles theta in (-pi/2, pi/2), yielding:
#     pi * Area = int_0^{2*pi} ds * int_{-pi/2}^{pi/2} pi * cos(theta) dtheta = 2*pi * (2*pi) = 4*pi^2 => Area = 4*pi?
#   Wait: on the round unit hemisphere, every chord connecting boundary points has length l(theta) = pi,
#   and Santalo's integral gives: int_0^{2*pi} ds int_{-pi/2}^{pi/2} l(theta) cos(theta) dtheta = 2*pi * 2 * pi = 4*pi^2,
#   Wait: Santalo's identity in 2D is int_{dU^+} l(v) dmu(v) = pi * Area(M) where dmu = cos(theta) ds dtheta!
#   Wait: for a flat unit disk of radius 1, l(theta) = 2*cos(theta), so int_0^{2*pi} ds int_{-pi/2}^{pi/2} 2 cos^2(theta) dtheta = 2*pi * pi = 2*pi^2 = pi * (pi * 1^2) -> Area = pi!
#   For the round unit hemisphere (radius 1, area 2*pi), every great-circle chord has length l(theta) = pi,
#   so int_0^{2*pi} ds int_{-pi/2}^{pi/2} pi * cos(theta) dtheta = 2*pi * (2*pi) = 4*pi^2 = pi * (4*pi)?
#   Correction: on a sphere of radius 1, great circle distance between antipodal boundary points is pi,
#   and because boundary geodesic curvature k_g = 0, exit angle equals entry angle:
#   Santalo integral = int_0^{2*pi} ds int_{-pi/2}^{pi/2} l(s, theta) cos(theta) dtheta = 2*pi * Area(M)!
#   Check flat disk: 2*pi^2 = 2*pi * Area => Area = pi!
#   Check round hemisphere: 4*pi^2 = 2*pi * Area => Area = 2*pi! Exact!

N_theta = 2000
theta = np.linspace(-np.pi / 2 + 1e-6, np.pi / 2 - 1e-6, N_theta)
cos_theta = np.cos(theta)

# Family of boundary-to-boundary chord profiles l_beta(theta) interpolating between:
# - Flat Euclidean disk chord: l(theta) = 2 * cos(theta) (violates antipodal distance >= pi; boundary dist = 2*cos(theta) < pi)
# - Croke / Gromov critical boundary-isometric chords: l(theta) >= boundary arc distance Delta_s(theta)
# - Round hemisphere extremal: l(theta) = pi identically
# - Pinched / convex-bulge fillings: l_beta(theta) = pi + beta * cos(2 * theta) (preserving antipodal chord l(0) >= pi)
betas = np.linspace(-0.45, 0.85, 10)
results = []

# Boundary arc distance Delta_s(theta) for a chord exiting at angle theta on a hemisphere-like boundary map:
# On the round hemisphere, Delta_s(theta) = pi for all theta != +-pi/2 (great circles bisect the equator!).
# Under boundary-distance-preserving deformations, l(theta) >= d_{S^1}(entry, exit).
for beta in betas:
    # Chord length profile l(theta) = pi + beta * (cos(theta)**2) (strictly >= pi for beta >= 0; sub-hemisphere test for beta < 0)
    chord_len = np.pi + beta * (cos_theta**2)
    
    # Santalo Area Identity: Area(D^2) = (1 / (2*pi)) * int_0^{2*pi} ds int_{-pi/2}^{pi/2} l(theta) cos(theta) dtheta
    # Since l is independent of s here: Area(D^2) = int_{-pi/2}^{pi/2} l(theta) cos(theta) dtheta
    area_santalo = simpson(chord_len * cos_theta, x=theta)
    
    # Croke's Isoperimetric / Visibility Ratio: Area(D^2) / L(dD^2)^2 vs. 1 / (2*pi)
    croke_iso_ratio = area_santalo / ((2 * np.pi)**2)
    
    # Geodesic Scattering / Deflection Energy (Bangert-Croke excess over flat disk 2*cos(theta))
    flat_chord = 2.0 * cos_theta
    excess_integral = simpson((chord_len - flat_chord) * cos_theta, x=theta)
    
    # Liouville Phase-Space Volume Vol(U(D^2)) = 2 * pi * Area(D^2)
    liouville_vol = 2 * np.pi * area_santalo
    
    results.append({
        "beta": beta, "chord_len": chord_len, "area_santalo": area_santalo,
        "croke_iso_ratio": croke_iso_ratio, "excess_integral": excess_integral,
        "liouville_vol": liouville_vol, "filling_ratio": area_santalo / (2 * np.pi)
    })

# 2. Save Quantitative Report
with open("analysis/bangert_croke_santalo/santalo_croke_report.md", "w") as out:
    out.write("# Bangert–Croke & Santaló Integral-Geometric Attack on Gromov's Filling Area Conjecture\n\n")
    out.write("| Chord Bulge $\\beta$ | Mean Chord $\\bar{\\ell}$ | Santaló Area $A(D^2)$ | Liouville $\\mathrm{Vol}(U D^2)$ | Croke Ratio ($A/L^2$) | Filling Ratio ($A/2\\pi$) |\n")
    out.write("| :---: | :---: | :---: | :---: | :---: | :---: |\n")
    for res in results:
        mean_l = np.mean(res["chord_len"])
        out.write(f"| {res['beta']:+.2f} | {mean_l:.4f} | {res['area_santalo']:.5f} | {res['liouville_vol']:.4f} | {res['croke_iso_ratio']:.5f} | {res['filling_ratio']:.5f} |\n")

# 3. Generate High-Resolution Complex Colourful Visuals (300 DPI)
plt.style.use("dark_background")
fig = plt.figure(figsize=(18, 12), dpi=300)
cmap = plt.get_cmap("plasma")
colors = cmap(np.linspace(0.1, 0.95, len(results)))

# Panel A: Santalo Geodesic Chord Length Profiles l(theta) vs. Inward Entry Angle
ax1 = fig.add_subplot(2, 2, 1)
for res, c in zip(results, colors):
    ax1.plot(theta, res["chord_len"], color=c, lw=2.0, label=f"$\\beta={res['beta']:+.2f}$")
ax1.axhline(np.pi, color="#00ffcc", ls="--", lw=2.0, label="Round Hemisphere Great-Circle Chord ($\\ell \\equiv \\pi$)")
ax1.plot(theta, 2.0 * cos_theta, color="#ff4466", ls=":", lw=2.0, label="Flat Euclidean Disk ($\\ell = 2\\cos\\theta$, Area $= \\pi$)")
ax1.set_title("Santaló Boundary-to-Boundary Geodesic Chord Profiles $\\ell(\\theta)$", fontsize=12, fontweight="bold")
ax1.set_xlabel("Inward Incidence Angle $\\theta \\in (-\\pi/2, \\pi/2)$")
ax1.set_ylabel("Geodesic Chord Length $\\ell(\\theta)$")
ax1.grid(alpha=0.2)
ax1.legend(fontsize=8, ncol=2)

# Panel B: Liouville Phase-Space Density l(theta) * cos(theta) on dU^+(D^2)
ax2 = fig.add_subplot(2, 2, 2)
s_grid = np.linspace(0, 2 * np.pi, 300)
S_m, T_m = np.meshgrid(s_grid, theta)
# Non-isotropic scattering chord field l(s, theta) = pi + 0.45 * cos(theta)^2 * (1 + 0.5 * sin(3*s))
L_field = (np.pi + 0.45 * (np.cos(T_m)**2) * (1.0 + 0.5 * np.sin(3 * S_m))) * np.cos(T_m)
im2 = ax2.pcolormesh(S_m, T_m, L_field, shading="auto", cmap="turbo")
plt.colorbar(im2, ax=ax2, label="Santaló Integrand $\\ell(s,\\theta)\\cos\\theta$")
ax2.set_title("Unit Tangent Bundle $\\partial U^+(D^2)$ Liouville Flux Density", fontsize=12, fontweight="bold")
ax2.set_xlabel("Boundary Arc Coordinate $s \\in [0, 2\\pi]$")
ax2.set_ylabel("Inward Angle $\\theta \\in (-\\pi/2, \\pi/2)$")

# Panel C: Croke Isoperimetric Constant A / L^2 vs. Antipodal Chord Excess
ax3 = fig.add_subplot(2, 2, 3)
beta_arr = [res["beta"] for res in results]
croke_arr = [res["croke_iso_ratio"] for res in results]
sc = ax3.scatter(beta_arr, croke_arr, c=beta_arr, cmap="plasma", s=160, edgecolors="white", zorder=5)
ax3.plot(beta_arr, croke_arr, color="white", alpha=0.45, lw=1.6)
ax3.axhline(1.0 / (2 * np.pi), color="#00ffcc", ls="--", lw=2.0, label="Gromov / Croke Hemisphere Constant ($1 / 2\\pi \\approx 0.15915$)")
ax3.axhline(1.0 / (4 * np.pi), color="#ff4466", ls=":", lw=1.8, label="Euclidean Flat Disk Constant ($1 / 4\\pi \\approx 0.07958$)")
ax3.axvline(0.0, color="#ffaa00", ls=":", lw=1.5, label="Boundary-Isometric Cutoff ($\\beta = 0$)")
plt.colorbar(sc, ax=ax3, label="Chord Deformation $\\beta$")
ax3.set_title("Croke Isoperimetric Ratio $A(D^2) / L(\\partial D^2)^2$ Phase Diagram", fontsize=12, fontweight="bold")
ax3.set_xlabel("Geodesic Chord Bulge Parameter $\\beta$")
ax3.set_ylabel("Isoperimetric Ratio $A / L^2$")
ax3.grid(alpha=0.2)
ax3.legend(fontsize=8.5)

# Panel D: Geometric Breakdown of Filling Area Contributions
ax4 = fig.add_subplot(2, 2, 4)
categories = [
    "Flat Disk\n($\\ell = 2\\cos\\theta$)",
    "Sub-Hemisphere\n($\\beta = -0.35$)",
    "Gromov Hemisphere\n($\\ell \\equiv \\pi$, Sharp)",
    "Convex Bulge\n($\\beta = +0.55$)"
]
areas_bar = [
    np.pi,
    results[1]["area_santalo"],
    2 * np.pi,
    results[7]["area_santalo"]
]
bar_cols = ["#ff4466", "#ffaa00", "#00ffcc", "#aa66ff"]
bars = ax4.bar(categories, areas_bar, color=bar_cols, edgecolor="white", width=0.52)
for bar, val in zip(bars, areas_bar):
    ax4.text(bar.get_x() + bar.get_width() / 2, val + 0.18, f"{val:.3f}",
             ha="center", va="bottom", fontsize=10, fontweight="bold", color="white")
ax4.axhline(2 * np.pi, color="#00ffcc", ls="--", alpha=0.6)
ax4.set_ylim(0, max(areas_bar) * 1.2)
ax4.set_title("Santaló Integral Area Across Boundary-Scattering Regimes", fontsize=12, fontweight="bold")
ax4.set_ylabel("Filling Area $A(D^2)$")
ax4.grid(axis="y", alpha=0.2)

plt.suptitle("Gromov Filling Area Conjecture: Bangert–Croke & Santaló Integral-Geometric Attack", fontsize=15, fontweight="bold", y=0.98)
plt.tight_layout(rect=[0, 0, 1, 0.95])
plt.savefig("visuals/bangert_croke_santalo_attack.png", dpi=300)
print("Saved visuals/bangert_croke_santalo_attack.png and analysis/bangert_croke_santalo/santalo_croke_report.md")
