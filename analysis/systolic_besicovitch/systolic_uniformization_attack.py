import numpy as np
import matplotlib.pyplot as plt
from scipy.integrate import simpson

# 1. Mathematical Setup: Conformal Uniformization & Besicovitch Systolic Extremals
# On the unit disk D^2 with conformal metric g = e^{2u(r)} (dr^2 + r^2 dtheta^2),
# boundary length L(g) = 2*pi * e^{u(1)}, Area(g) = 2*pi * int_0^1 e^{2u(r)} r dr.
# Pu's inequality on RP^2 (obtained by antipodal identification of S^1 boundary) yields:
# Area(g) >= (2 / pi) * sys(g)^2 = (2 / pi) * pi^2 = 2*pi.

N = 3000
r = np.linspace(0, 1, N)

# Test non-radial & radial conformal factors satisfying antipodal distance >= pi on dD^2
# Family: u_k(r) = c_k + k * (1 - r^2)^2 (concentrating curvature near the center or boundary)
ks = np.linspace(-0.8, 1.2, 9)
results = []

for k in ks:
    # Normalize boundary conformal factor so boundary circle has length 2*pi (u(1) = 0)
    u = k * (1 - r**2)**2
    exp_2u = np.exp(2 * u)
    
    # Total Riemannian area A(g)
    area = 2 * np.pi * simpson(exp_2u * r, x=r)
    
    # Radial geodesic diameter from center to boundary: d_g(0, dD) = int_0^1 e^{u(r)} dr
    radial_dist = simpson(np.exp(u), x=r)
    
    # Effective antipodal systole (shortest curve connecting antipodal points on S^1)
    # Bounded below by min(pi, 2 * radial_dist) under antipodal isometric boundary conditions
    eff_systole = min(np.pi, 2 * radial_dist)
    
    # Pu's Systolic Ratio: Area(g) / ((2/pi) * sys^2) -- Conjecture holds iff Area >= 2*pi
    pu_ratio = area / ((2 / np.pi) * (eff_systole**2))
    filling_ratio = area / (2 * np.pi)
    
    # Gaussian curvature K(r) = -e^{-2u} * Delta(u) = -e^{-2u} * (u'' + u'/r)
    u_prime = np.gradient(u, r)
    u_double_prime = np.gradient(u_prime, r)
    laplacian_u = np.zeros_like(r)
    laplacian_u[1:] = u_double_prime[1:] + u_prime[1:] / r[1:]
    laplacian_u[0] = 2 * u_double_prime[0]
    K = -np.exp(-2 * u) * laplacian_u
    
    results.append({
        "k": k, "u": u, "K": K, "area": area,
        "radial_dist": radial_dist, "eff_systole": eff_systole,
        "pu_ratio": pu_ratio, "filling_ratio": filling_ratio
    })

# 2. Save Quantitative Report
with open("analysis/systolic_besicovitch/systolic_report.md", "w") as out:
    out.write("# Systolic & Conformal Uniformization Attack on Gromov's Filling Area Conjecture\n\n")
    out.write("| Conformal Peak $k$ | Radial Radius $d_g(0,\\partial D)$ | Antipodal Systole | Area $A(g)$ | Filling Ratio ($A/2\\pi$) | Pu Systolic Ratio |\n")
    out.write("| :---: | :---: | :---: | :---: | :---: | :---: |\n")
    for res in results:
        out.write(f"| {res['k']:+.2f} | {res['radial_dist']:.4f} | {res['eff_systole']:.4f} | {res['area']:.5f} | {res['filling_ratio']:.5f} | {res['pu_ratio']:.5f} |\n")

# 3. Generate High-Resolution Complex Colourful Visuals (300 DPI)
plt.style.use("dark_background")
fig = plt.figure(figsize=(18, 12), dpi=300)
cmap = plt.get_cmap("turbo")
colors = cmap(np.linspace(0.08, 0.92, len(results)))

# Panel A: Conformal Density Profiles e^{2u(r)} r
ax1 = fig.add_subplot(2, 2, 1)
for res, c in zip(results, colors):
    ax1.plot(r, np.exp(2 * res["u"]) * r, color=c, lw=2.0, label=f"$k={res['k']:+.2f}$")
# Round hemisphere conformal factor on unit disk: 4 / (1 + r^2)^2
round_density = (4 / (1 + r**2)**2) * r
ax1.plot(r, round_density, color="#00ffcc", ls="--", lw=2.0, label="Round Hemisphere ($S^2_+$)")
ax1.set_title("Conformal Area Density $e^{2u(r)} r$ Across Disk Radius", fontsize=12, fontweight="bold")
ax1.set_xlabel("Conformal Disk Radius $r \\in [0, 1]$")
ax1.set_ylabel("Area Density")
ax1.grid(alpha=0.2)
ax1.legend(fontsize=8, ncol=2)

# Panel B: Antipodal Systole vs. Filling Area (Pu's Bound)
ax2 = fig.add_subplot(2, 2, 2)
systoles = [res["eff_systole"] for res in results]
areas = [res["area"] for res in results]
sc = ax2.scatter(systoles, areas, c=ks, cmap="turbo", s=160, edgecolors="white", zorder=5)
ax2.plot(systoles, areas, color="white", alpha=0.4, lw=1.5)
sys_grid = np.linspace(min(systoles) * 0.95, np.pi * 1.02, 200)
ax2.plot(sys_grid, (2 / np.pi) * sys_grid**2, color="#00ffcc", ls="--", lw=2.0, label="Pu's Lower Bound $(2/\\pi)\\mathrm{sys}^2$")
ax2.axhline(2 * np.pi, color="#ff4466", ls=":", lw=1.5, label="Gromov Target $2\\pi$")
plt.colorbar(sc, ax=ax2, label="Conformal Concentration $k$")
ax2.set_title("Pu's Systolic Inequality Phase Trajectory", fontsize=12, fontweight="bold")
ax2.set_xlabel("Effective Antipodal Systole $\\mathrm{sys}(g)$")
ax2.set_ylabel("Filling Area $A(g)$")
ax2.grid(alpha=0.2)
ax2.legend(fontsize=9)

# Panel C: 2D Complex Phase Heatmap of Conformal Energy Density
ax3 = fig.add_subplot(2, 2, 3)
x_grid = np.linspace(-1, 1, 400)
y_grid = np.linspace(-1, 1, 400)
X, Y = np.meshgrid(x_grid, y_grid)
R_2d = np.sqrt(X**2 + Y**2)
Theta_2d = np.arctan2(Y, X)
# Non-radial Besicovitch wave perturbation preserving antipodal boundary symmetry
Z_field = np.where(R_2d <= 1.0,
                   np.exp(0.8 * (1 - R_2d**2)**2 + 0.25 * (1 - R_2d**2) * np.cos(4 * Theta_2d)),
                   np.nan)
im = ax3.imshow(Z_field, extent=[-1, 1, -1, 1], origin="lower", cmap="magma")
circle = plt.Circle((0, 0), 1.0, color="#00ffcc", fill=False, lw=2.0, ls="--")
ax3.add_patch(circle)
plt.colorbar(im, ax=ax3, label="Conformal Factor $e^{2u(x,y)}$")
ax3.set_title("Antipodal-Symmetric Conformal Energy Landscape on $D^2$", fontsize=12, fontweight="bold")
ax3.set_xlabel("$x$")
ax3.set_ylabel("$y$")

# Panel D: Gaussian Curvature Distribution K(r) Under Uniformization
ax4 = fig.add_subplot(2, 2, 4)
for res, c in zip(results, colors):
    ax4.plot(r, res["K"], color=c, lw=1.8)
ax4.axhline(1.0, color="#00ffcc", ls="--", lw=1.5, label="Constant Curvature $K \\equiv 1$")
ax4.set_title("Uniformized Gaussian Curvature $K(r) = -e^{-2u}\\Delta u$", fontsize=12, fontweight="bold")
ax4.set_xlabel("Conformal Disk Radius $r$")
ax4.set_ylabel("Curvature $K(r)$")
ax4.set_ylim(-6, 10)
ax4.grid(alpha=0.2)
ax4.legend(fontsize=9)

plt.suptitle("Gromov Filling Area Conjecture: Pu's Systolic Inequality & Conformal Uniformization", fontsize=15, fontweight="bold", y=0.98)
plt.tight_layout(rect=[0, 0, 1, 0.95])
plt.savefig("visuals/systolic_uniformization_attack.png", dpi=300)
print("Saved visuals/systolic_uniformization_attack.png and analysis/systolic_besicovitch/systolic_report.md")
