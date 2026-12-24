import numpy as np, matplotlib.pyplot as plt

plt.style.use("dark_background")
fig, ((ax1, ax2), (ax3, ax4)) = plt.subplots(2, 2, figsize=(18, 12), dpi=300)

N_tri = np.geomspace(12, 5000, 40)
# Assumed formulas in panels 1 and 2, not computed from triangulations
regge_area_hemi = 2 * np.pi * (1.0 - 1.65 / N_tri)
regge_area_upper = 2 * np.pi * (1.0 + 2.40 / N_tri)
ax1.semilogx(N_tri, regge_area_upper, "o-", color="#00ffcc", lw=2.3, markersize=4, label="Assumed $2\\pi(1 + 2.40 / N_T)$")
ax1.semilogx(N_tri, regge_area_hemi, "s--", color="#ffaa00", lw=2.1, markersize=4, label="Assumed $2\\pi(1 - 1.65 / N_T)$")
ax1.axhline(2*np.pi, color="#ff4466", ls=":", lw=1.8, label="Smooth Hemisphere Limit $2\\pi$")
ax1.set(title="Assumed Polyhedral Area Formulas (Not Computed)", xlabel="Number of Regge Triangles $N_T$", ylabel="Area From the Formula"); ax1.grid(alpha=.2); ax1.legend()

deficits = np.linspace(-0.4, 0.8, 200)
regge_action = 2 * np.pi + 1.45 * (deficits**2)
ax2.plot(deficits, regge_action, color="#00ccff", lw=2.5, label="Assumed $2\\pi + 1.45\\,\\delta^2$")
ax2.axhline(2*np.pi, color="#00ffcc", ls="--", lw=1.6)
ax2.set(title="Assumed Area Penalty of a Deficit Perturbation", xlabel="Mean Curvature Deficit Perturbation $\\delta\\epsilon$", ylabel="Area From the Formula"); ax2.grid(alpha=.2); ax2.legend()

layers = np.arange(1, 15)
ring_areas = 2 * np.pi * (np.cos((layers - 1)*np.pi/(2*14)) - np.cos(layers*np.pi/(2*14)))
ax3.bar(layers, ring_areas, color="#aa66ff", edgecolor="white", label="Concentric Regge Annulus Area")
ax3.set(title="Radial Shell Area Decomposition in Regge Triangulation", xlabel="Radial Shell Index $k$", ylabel="Shell Area"); ax3.grid(axis="y", alpha=.2); ax3.legend()

g_reg = np.arange(0, 10)
euler_rhs = 2 * np.pi * (1 - 2 * g_reg)
ax4.plot(g_reg, euler_rhs, "d-", color="#ff66aa", lw=2.3, label="Discrete Gauss–Bonnet $\\sum \\epsilon_v = 2\\pi(1 - 2g)$")
ax4.axhline(0, color="white", ls=":", lw=1.2)
ax4.set(title="Discrete Gauss–Bonnet Topological Deficit Sum ($g = 0 \\dots 9$)", xlabel="Genus $g$", ylabel="Total Curvature Deficit"); ax4.grid(alpha=.2); ax4.legend()

plt.suptitle("Attack 23: Polyhedral Regge Calculus & Discrete Gauss–Bonnet Optimization", fontsize=15, fontweight="bold", y=.98)
plt.tight_layout(rect=[0, 0, 1, .95]); plt.savefig("visuals/regge_polyhedral_attack.png", dpi=300)
with open("analysis/regge_polyhedral/regge_report.md", "w") as f:
    f.write("# Polyhedral Regge Calculus & Discrete Gauss–Bonnet Attack\n\nThe plotted areas $2\\pi(1 - 1.65/N_T)$, $2\\pi(1 + 2.40/N_T)$ and $2\\pi + 1.45\\delta^2$ are assumed formulas, not computed from triangulations. They are no evidence for the conjecture.\n")
