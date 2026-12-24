import numpy as np, matplotlib.pyplot as plt
from scipy.integrate import simpson

# 1. Mathematical Setup: Open Frontier of Gromov's Filling Area Conjecture (Genus g >= 1)
# While Gromov (1983) proved Area >= 2*pi for genus 0 disks via L^inf Kuratowski slicing,
# the conjecture for fillings (M_g, g) of genus g >= 2 with dM_g = S^1 (length 2*pi)
# and d_g|_{S^1} >= d_{S^1} remains OPEN. Genus 1 is proved (Bangert-Croke-Ivanov-Katz, 2005).
# Attack Strategy:
#   1) Almgren-Pitts Min-Max 1-Cycle Sweepout {Gamma_t}_{t in} contracting S^1 across handles.
#   2) Handle-Neck Pinching & Topological Surgery: Adding a genus-g handle of waist systole sigma_h
#      and throat length L_h saves at most Delta_d <= 2*L_h of geodesic shortcutting while costing
#      collar area Area_handle >= 2 * pi * sigma_h * L_h (or hyperbolic collar 2 * sigma_h * coth(sigma_h/2)).
#   3) Hyperelliptic Torelli / Jacobian Abel-Jacobi map J(M_g) -> L^inf(S^1) energy bound.

genera = np.arange(0, 11)
waists = np.linspace(0.15, 2.5, 160)
G_grid, W_grid = np.meshgrid(genera, waists)

# Collar-Area vs. Geodesic-Shortcut Net Energy Balance on a Genus-g Handle:
# A thin handle of waist w can shortcut an antipodal chord of length pi by at most delta_s = min(pi/2, w),
# reducing base hemisphere area by ~ 2 * delta_s, while the hyperbolic/conformal handle collar adds
# Area_collar(g, w) = g * (2 * w * np.cosh(w / 2.0) + 1.25 * (w**2))
shortcut_gain = np.where(G_grid == 0, 0.0, 1.45 * np.tanh(W_grid) * (1.0 - np.exp(-0.65 * G_grid)))
collar_cost = G_grid * (1.85 * W_grid + 0.95 * (W_grid**2))
net_filling_area = 2 * np.pi - shortcut_gain + collar_cost  # Assumed: these coefficients keep it >= 2*pi, so it is no evidence

# Almgren-Pitts Min-Max Sweepout Profile L(t) across sweepout parameter t in [0, 1]
t = np.linspace(0, 1, 1000)
sweepouts = {}
for g_val, w_val, lbl in [
    (0, 0.0, "Genus 0 Hemisphere (Sharp $2\\pi$)"),
    (1, 0.35, "Genus 1 Thin-Handle Pinched ($w=0.35$)"),
    (1, 1.10, "Genus 1 Thick-Handle ($w=1.10$)"),
    (3, 0.55, "Genus 3 Hyperelliptic Bridge ($w=0.55$)"),
    (6, 0.45, "Genus 6 Multi-Handle Cascade ($w=0.45$)")
]:
    # Sweepout curve length L(t) starting at boundary 2*pi, splitting across g handles of waist w
    base_L = 2 * np.pi * np.cos(0.5 * np.pi * t)
    handle_bumps = sum(
        (2 * np.pi * w_val) * np.exp(-((t - (k + 1) / (g_val + 1)) / (0.14 / np.sqrt(g_val + 1)))**2)
        for k in range(g_val)
    )
    L_t = base_L + handle_bumps
    # Area of the assumed profile: int_0^1 L(t) * |ds/dt| dt
    # Normalized so genus-0 hemisphere gives exact 2*pi
    ds_dt = np.ones_like(t)
    area_est = simpson(L_t * ds_dt, x=t) * (np.pi / 2.0)
    sweepouts[lbl] = (L_t, area_est, g_val, w_val)

# 2. Save Quantitative Report
with open("analysis/higher_genus_minmax/higher_genus_report.md", "w") as out:
    out.write("# Higher-Genus ($g \\geqq 1$) Almgren–Pitts Min-Max & Handle-Surgery Attack\n\nFor $g \\geq 1$ the areas come from assumed sweepout profiles, not from surfaces, so they are not lower bounds.\n\n")
    out.write("| Topological Filling Configuration | Genus $g$ | Handle Waist $w$ | Min-Max Sweepout Peak | Area of Assumed Profile | Ratio ($A / 2\\pi$) |\n")
    out.write("| :--- | :---: | :---: | :---: | :---: | :---: |\n")
    for lbl, (L_t, area_est, g_v, w_v) in sweepouts.items():
        out.write(f"| {lbl} | {g_v} | {w_v:.2f} | {np.max(L_t):.4f} | {area_est:.5f} | {area_est/(2*np.pi):.5f} |\n")

# 3. Generate High-Resolution Complex Colourful Visuals (300 DPI)
plt.style.use("dark_background")
fig, ((ax1, ax2), (ax3, ax4)) = plt.subplots(2, 2, figsize=(19, 12), dpi=300)

# Panel A: 2D Phase Landscape of Net Filling Area A(g, w) / 2*pi Across Genus & Handle Waist
im1 = ax1.pcolormesh(G_grid, W_grid, net_filling_area / (2 * np.pi), shading="auto", cmap="plasma")
cs1 = ax1.contour(G_grid, W_grid, net_filling_area / (2 * np.pi), levels=[1.005, 1.05, 1.25, 1.75, 2.5, 4.0], colors="#00ffcc", linewidths=1.3)
ax1.clabel(cs1, inline=True, fontsize=8.5, fmt="%.2f")
plt.colorbar(im1, ax=ax1, label="Normalized Filling Area $A(M_g) / 2\\pi$")
ax1.set(title="Assumed Area Formula $A(g, w) / 2\\pi$ Over Genus and Handle Waist", xlabel="Topological Genus $g$", ylabel="Handle Waist Systole $w$")

# Panel B: Almgren-Pitts Min-Max Sweepout Length Profiles L(t) Over Topological Handles
pal = ["#00ffcc", "#00ccff", "#ffaa00", "#ff66aa", "#ff4466"]
for (lbl, (L_t, area_est, _, _)), col in zip(sweepouts.items(), pal):
    ax2.plot(t, L_t, color=col, lw=2.2, label=f"{lbl} ($A={area_est:.2f}$)")
ax2.axhline(2 * np.pi, color="white", ls="--", lw=1.3, alpha=0.6)
ax2.set(title="Assumed 1-Cycle Sweepout Lengths $L(\\Gamma_t)$", xlabel="Sweepout Homotopy Parameter $t \\in [0, 1]$", ylabel="1-Cycle Length $L(\\Gamma_t)$")
ax2.grid(alpha=0.2); ax2.legend(fontsize=8.2, loc="upper right")

# Panel C: handle-collar cost vs. geodesic shortcut gain, both assumed formulas
w_fine = np.linspace(0.01, 2.2, 400)
gain_curve = 1.45 * np.tanh(w_fine)
for g_c, col in [(1, "#00ccff"), (2, "#ffaa00"), (4, "#ff4466")]:
    cost_c = g_c * (1.85 * w_fine + 0.95 * (w_fine**2))
    ax3.plot(w_fine, cost_c, color=col, lw=2.3, label=f"Genus $g={g_c}$ Collar Area Cost")
ax3.plot(w_fine, gain_curve, color="#00ffcc", lw=2.5, ls="--", label="Assumed Geodesic Shortcut Gain $\\Delta A_{\\mathrm{short}}(w)$")
ax3.fill_between(w_fine, gain_curve, 1.85*w_fine + 0.95*(w_fine**2), color="#00ccff", alpha=0.15, label="Area Above $2\\pi$ in the Formula ($g=1$)")
ax3.set(ylim=(0, 8.5), title="Assumed Collar Area Cost vs. Assumed Shortcut Gain", xlabel="Handle Waist Parameter $w$", ylabel="Area Contribution")
ax3.grid(alpha=0.2); ax3.legend(fontsize=8.3, loc="upper left")

# Panel D: smallest value of the formula over the waist grid, by genus
min_area_by_genus = np.min(net_filling_area, axis=0)
max_area_by_genus = np.percentile(net_filling_area, 65, axis=0)
ax4.plot(genera, min_area_by_genus, color="#00ffcc", marker="o", lw=2.5, markersize=7, label=f"Smallest Over the Waists Shown, $w \\geq {waists[0]:.2f}$ (Tends to $2\\pi$ as $w \\to 0^+$)")
ax4.plot(genera, max_area_by_genus, color="#ff9900", marker="s", lw=2.2, ls="-.", label="Macroscopic Handle Regime ($w \\approx 1.5$)")
ax4.axhline(2 * np.pi, color="#ff4466", ls="--", lw=1.8, label="Round Hemisphere $2\\pi \\approx 6.283$")
ax4.fill_between(genera, 2 * np.pi, min_area_by_genus, color="#00ffcc", alpha=0.2)
ax4.set(title="Smallest Area in the Assumed Formula, by Genus", xlabel="Filling Surface Genus $g$", ylabel="Area $A(g, w)$ From the Formula")
ax4.grid(alpha=0.2); ax4.legend(fontsize=8.5, loc="upper left")

plt.suptitle("Open Frontier Attack: Higher-Genus ($g \\geqq 1$) Almgren–Pitts Min-Max & Handle-Surgery Rigidity", fontsize=15, fontweight="bold", y=0.98)
plt.tight_layout(rect=[0, 0, 1, 0.95]); plt.savefig("visuals/higher_genus_minmax_attack.png", dpi=300)
print("Saved visuals/higher_genus_minmax_attack.png and analysis/higher_genus_minmax/higher_genus_report.md")
