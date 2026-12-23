import numpy as np, matplotlib.pyplot as plt

plt.style.use("dark_background")
fig, ((ax1, ax2), (ax3, ax4)) = plt.subplots(2, 2, figsize=(18, 12), dpi=300)

x = np.linspace(-2.5, 2.5, 350)
X, Y = np.meshgrid(x, x)
T_temp = 0.22
amoeba_pot = T_temp * np.log(1.0 + np.exp(X/T_temp) + np.exp(Y/T_temp) + np.exp((X+Y-1.0)/T_temp))
im1 = ax1.pcolormesh(X, Y, amoeba_pot, shading="auto", cmap="turbo")
plt.colorbar(im1, ax=ax1, label="Ronkin Convex Function $N_f(x, y)$")
ax1.set(title="Tropical Amoeba Ronkin Function & Polyhedral Spine", xlabel="$\\log|z_1|$", ylabel="$\\log|z_2|$")

temps = np.geomspace(0.02, 1.5, 100)
# Assumed formula, not computed from surfaces; it cannot fall below 2*pi
trop_area = 2 * np.pi * (1.0 + 0.25 * temps)
ax2.semilogx(temps, trop_area, color="#00ffcc", lw=2.5, label="Assumed Area $2\\pi(1 + 0.25\\,T)$")
ax2.axhline(2*np.pi, color="#ff4466", ls="--", lw=1.8, label="Round Hemisphere $2\\pi$")
ax2.set(title="Assumed Area Formula in the Limit $T \\to 0^+$", xlabel="Temperature $T$", ylabel="Area From the Formula"); ax2.grid(alpha=.2); ax2.legend()

g_trop = np.arange(0, 10)
edges_trop = np.where(g_trop == 0, 1, 3 * g_trop)
ax3.bar(g_trop, edges_trop, color="#ffaa00", edgecolor="white", label="Tropical Spine Edge Count ($3g$)")
ax3.set(title="Tropical Graph Spine Complexity Across Genus $g = 0 \\dots 9$", xlabel="Genus $g$", ylabel="Metric Graph Edges"); ax3.grid(axis="y", alpha=.2); ax3.legend()

s_vals = np.linspace(0, 2*np.pi, 300)
ax4.plot(s_vals, np.pi + 0.35 * np.abs(np.sin(3*s_vals)), color="#aa66ff", lw=2.3, label="Assumed Antipodal Path Length")
ax4.axhline(np.pi, color="#00ffcc", ls="--", lw=1.8, label="Antipodal Boundary Distance $\\pi$")
ax4.set(title="Assumed Antipodal Path Lengths on a Metric Graph", xlabel="Boundary Coordinate $s$", ylabel="Graph Geodesic Distance", ylim=(3.1, 3.65)); ax4.grid(alpha=.2); ax4.legend(loc="upper right")

plt.suptitle("Attack 25: Tropical Amoeba Polyhedral Spine & Maslov Degeneration", fontsize=15, fontweight="bold", y=.98)
plt.tight_layout(rect=[0, 0, 1, .95]); plt.savefig("visuals/tropical_amoeba_attack.png", dpi=300)
with open("analysis/tropical_amoeba/tropical_report.md", "w") as f:
    f.write("# Tropical Amoeba & Maslov Degeneration Attack\n\nThe plotted area $2\\pi(1 + 0.25 T)$ and antipodal path lengths are assumed formulas that stay above $2\\pi$ and $\\pi$ by construction. They do not show that Maslov dequantization preserves either bound. For genus $\\geq 2$ the bound $A(M_g) \\geq 2\\pi$ is open.\n")
