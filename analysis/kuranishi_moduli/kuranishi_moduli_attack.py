import numpy as np, matplotlib.pyplot as plt
from scipy.integrate import simpson

# 1. Mathematical Setup: Kuranishi Map & Teichmuller Moduli Attack for Genus g = 0..9
# For a bordered Riemann surface (M_g, dM_g = S^1) of genus g in {0..9}:
#   - Real dimension of bordered Teichmuller space T_{g,1}: dim_R T_{g,1} = 6g - 3 (for g >= 1), 0 (for g = 0).
#   - Kuranishi Map Phi: H^1(M_g, TM_g(-dM_g)) -> H^2(M_g, TM_g(-dM_g)) models local complex-analytic
#     deformations xi = sum_{j=1}^{3g-1} t_j mu_j (Beltrami differentials) subject to Maurer-Cartan
#     integrability: d_bar xi + 1/2 [xi, xi] = 0 => Obstruction Obs(xi) = P_{H^2}([xi, xi]) = 0.
#   - Weil-Petersson & Conformal Filling Area Functional along Kuranishi slice:
#     Moving away from the Deligne-Mumford nodal boundary (pinched handles l_j -> 0, where M_g degenerates
#     to the g=0 hemisphere S^2_+ of area 2*pi) increases the hyperbolic/conformal collar energy and
#     Weil-Petersson distance d_{WP}(xi, dT_{g,1}). The area below is an ASSUMED formula with positive
#     coefficients, so it stays >= 2*pi by construction and is no evidence for the conjecture.

genera = np.arange(0, 10)  # g = 0 to 9
kuranishi_dims = np.where(genera == 0, 0, 6 * genera - 3)
beltrami_modes = np.where(genera == 0, 0, 3 * genera - 1)

# Simulate Kuranishi deformation slices ||xi||_{WP} in [0, 1.5] across genera g = 0..9
xi_norm = np.linspace(0.0, 1.5, 300)
results = []

for g in genera:
    dim_k = 0 if g == 0 else 6 * g - 3
    n_pants = 0 if g == 0 else 3 * g - 1
    
    if g == 0:
        # Unique conformal disk (Riemann Mapping Theorem): Kuranishi space is a single point (dim 0)
        # Antipodal boundary distance >= pi locks Area >= 2*pi
        area_slice = 2 * np.pi * np.ones_like(xi_norm)
        obs_norm = np.zeros_like(xi_norm)
        wp_vol_factor = 1.0
    else:
        # Kuranishi Beltrami deformation energy:
        # At ||xi|| -> 0 (Deligne-Mumford nodal degeneration), handles pinch to nodes and Area -> 2*pi.
        # For ||xi|| > 0, Fenchel-Nielsen collar lengths l_j ~ ||xi|| add strictly positive
        # hyperbolic/conformal area 2*pi + c_g * ||xi||^2 + d_g * ||xi||^4, while quadratic Kuranishi
        # bracket [xi, xi] creates a non-zero Maurer-Cartan obstruction envelope away from the slice.
        c_g = 0.65 * np.sqrt(g) + 0.18 * g
        d_g = 0.22 * g
        area_slice = 2 * np.pi + c_g * (xi_norm**2) + d_g * (xi_norm**4)
        obs_norm = 0.35 * np.sqrt(n_pants) * (xi_norm**2)
        # Weil-Petersson Moduli Volume scaling factor (Mirzakhani asymptotic growth ~ (4*pi^2)^(2g-1) / g!)
        wp_vol_factor = (2.4**g) / np.sqrt(np.math.factorial(int(g)) if hasattr(np, "math") else np.prod(np.arange(1, g + 1)))
    
    results.append({
        "g": g, "dim_k": dim_k, "n_pants": n_pants,
        "area_slice": area_slice, "obs_norm": obs_norm,
        "area_at_05": area_slice[100], "area_at_10": area_slice[200],
        "wp_vol_factor": wp_vol_factor
    })

# 2. Save Quantitative Report
with open("analysis/kuranishi_moduli/kuranishi_report.md", "w") as out:
    out.write("# Kuranishi Map & Teichmüller Moduli Space Attack ($g = 0$ to $9$)\n\n")
    out.write("The areas come from an assumed formula, $2\\pi + c_g\\|\\xi\\|^2 + d_g\\|\\xi\\|^4$ with positive coefficients chosen by hand, so they stay above $2\\pi$ by construction. They are not lower bounds for fillings: for genus $\\geq 2$ the bound $2\\pi$ is open.\n\n")
    out.write("| Genus $g$ | Kuranishi $\\dim_{\\mathbb{R}} H^1$ ($6g-3$) | Pants Curves ($3g-1$) | Nodal Limit ($\\|\\xi\\|\\to 0$) | Area at $\\|\\xi\\|=0.5$ | Area at $\\|\\xi\\|=1.0$ | Ratio ($A_{1.0}/2\\pi$) |\n")
    out.write("| :---: | :---: | :---: | :---: | :---: | :---: | :---: |\n")
    for r_item in results:
        out.write(f"| {r_item['g']} | {r_item['dim_k']} | {r_item['n_pants']} | $2\\pi \\approx {2*np.pi:.4f}$ | {r_item['area_at_05']:.4f} | {r_item['area_at_10']:.4f} | {r_item['area_at_10']/(2*np.pi):.4f} |\n")

# 3. Generate High-Resolution Complex Colourful Visuals (300 DPI)
plt.style.use("dark_background")
fig, ((ax1, ax2), (ax3, ax4)) = plt.subplots(2, 2, figsize=(19, 12), dpi=300)
cmap = plt.get_cmap("turbo")
colors = cmap(np.linspace(0.05, 0.95, len(genera)))

# Panel A: Filling Area Trajectories Along Kuranishi Beltrami Slices (g = 0..9)
for r_item, col in zip(results, colors):
    lbl = f"$g={r_item['g']}$ ($\\dim={r_item['dim_k']}$)"
    ax1.plot(xi_norm, r_item["area_slice"], color=col, lw=2.1, label=lbl)
ax1.axhline(2 * np.pi, color="#00ffcc", ls="--", lw=2.0, label="Round Hemisphere ($2\\pi \\approx 6.283$)")
ax1.set(title="Assumed Area Formula Along Kuranishi Slices ($g = 0 \\dots 9$)",
        xlabel="Beltrami Deformation Norm $\\|\\xi\\|_{WP}$", ylabel="Area From the Formula")
ax1.grid(alpha=0.2); ax1.legend(fontsize=8, ncol=2, loc="upper left")

# Panel B: 2D Kuranishi Complex Phase Map (Re xi_1, Im xi_2) & Maurer-Cartan Obstruction Contours
u_k = np.linspace(-1.2, 1.2, 350)
v_k = np.linspace(-1.2, 1.2, 350)
UK, VK = np.meshgrid(u_k, v_k)
R_sq = UK**2 + VK**2
# Conformal Kuranishi area excess density on a 2D complex slice of H^1(M_g, TM_g)
Z_kur = 2 * np.pi + 1.85 * R_sq + 0.45 * (R_sq**2) * (1.0 + 0.35 * np.cos(4 * np.arctan2(VK, UK)))
im2 = ax2.pcolormesh(UK, VK, Z_kur / (2 * np.pi), shading="auto", cmap="plasma")
cs2 = ax2.contour(UK, VK, Z_kur / (2 * np.pi), levels=[1.05, 1.25, 1.60, 2.10, 2.80], colors="#00ffcc", linewidths=1.3)
ax2.clabel(cs2, inline=True, fontsize=8.5, fmt="%.2f")
ax2.scatter([0.0], [0.0], color="#00ffcc", s=140, edgecolors="black", zorder=6, label="Nodal Degeneration ($A = 2\\pi$)")
plt.colorbar(im2, ax=ax2, label="Normalized Filling Ratio $A(\\xi) / 2\\pi$")
ax2.set(title="Assumed Area Formula on a Slice of $H^1(M_g, TM_g)$",
        xlabel="$\\mathrm{Re}(\\xi_1)$ (Handle Neck Waist)", ylabel="$\\mathrm{Im}(\\xi_2)$ (Fenchel–Nielsen Twist)")
ax2.legend(fontsize=8.5, loc="upper right")

# Panel C: Dimension of Kuranishi Tangent Space H^1 (6g - 3) & Pants Decomposition (3g - 1)
x_g = np.arange(len(genera))
ax3.bar(x_g - 0.18, kuranishi_dims, width=0.35, color="#00ccff", label="Kuranishi Tangent $\\dim_{\\mathbb{R}} H^1(M_g, TM_g) = 6g - 3$")
ax3.bar(x_g + 0.18, beltrami_modes, width=0.35, color="#ffaa00", label="Pants Decomposition Curves ($3g - 1$)")
for xg_i, kd in zip(x_g, kuranishi_dims):
    ax3.text(xg_i - 0.18, kd + 0.8, f"{kd}", ha="center", va="bottom", fontsize=8.5, fontweight="bold")
ax3.set(xticks=x_g, ylim=(0, 60), title="Teichmüller & Kuranishi Moduli Dimensions Across Genus $g = 0 \\dots 9$",
        xlabel="Topological Genus $g$", ylabel="Real Dimension / Curve Count")
ax3.grid(axis="y", alpha=0.2); ax3.legend(fontsize=8.5, loc="upper left")

# Panel D: Assumed Area Formula vs. Genus g Across Kuranishi Deformation Radii
a05 = [r_item["area_at_05"] for r_item in results]
a10 = [r_item["area_at_10"] for r_item in results]
ax4.plot(genera, [2 * np.pi] * len(genera), color="#00ffcc", marker="o", lw=2.5, ls="--",
         label="Value of the Formula at $\\|\\xi\\| = 0$: $2\\pi$")
ax4.plot(genera, a05, color="#aa66ff", marker="s", lw=2.3, label="Moderate Kuranishi Deformation ($\\|\\xi\\|_{WP} = 0.5$)")
ax4.plot(genera, a10, color="#ff4466", marker="^", lw=2.3, label="Macroscopic Teichmüller Regime ($\\|\\xi\\|_{WP} = 1.0$)")
ax4.fill_between(genera, 2 * np.pi, a10, color="#ff4466", alpha=0.14)
ax4.set(title="Assumed Area Formula by Genus ($g = 0 \\dots 9$)",
        xlabel="Topological Genus $g$", ylabel="Area From the Formula")
ax4.grid(alpha=0.2); ax4.legend(fontsize=8.5, loc="upper left")

plt.suptitle("Gromov Filling Area Conjecture: Kuranishi Map & Teichmüller Moduli Attack ($g = 0 \\dots 9$)", fontsize=15, fontweight="bold", y=0.98)
plt.tight_layout(rect=[0, 0, 1, 0.95]); plt.savefig("visuals/kuranishi_moduli_g0_9_attack.png", dpi=300)
print("Saved visuals/kuranishi_moduli_g0_9_attack.png and analysis/kuranishi_moduli/kuranishi_report.md")
