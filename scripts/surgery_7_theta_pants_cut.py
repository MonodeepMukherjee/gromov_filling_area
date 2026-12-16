import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
fig, ax = plt.subplots(1, 2, figsize=(11.8, 4.5))

# 7A: Figure-eight / Theta-graph cut on fundamental domain
th = np.linspace(0, 2*np.pi, 300)
ax[0].plot(np.cos(th) - 0.85, np.sin(th), color="#ff2222", lw=2.5, label=r"Loop $\sigma_1$ ($\Lambda_1$)")
ax[0].plot(np.cos(th) + 0.85, np.sin(th), color="#d95f02", lw=2.5, label=r"Loop $\sigma_2$ ($\Lambda_2$)")
ax[0].plot([-0.85, 0.85], [0, 0], "--", color="#7570b3", lw=2.3, label=r"Bridge Seam ($\Theta$-Graph)")
ax[0].fill(np.cos(th) - 0.85, np.sin(th), color="#1b9e77", alpha=0.14)
ax[0].fill(np.cos(th) + 0.85, np.sin(th), color="#1b9e77", alpha=0.14, label="Excised Pair of Pants")
ax[0].set(title=r"7A. Simultaneous $\Theta$-Graph Pants Excision", xlabel="$x$", ylabel="$y$", aspect="equal")
ax[0].grid(alpha=0.3); ax[0].legend(loc="upper right", fontsize=8)

# 7B: Single disk cap cost (L1 + L2)^2 / pi vs Pants Area 2*pi
L1, L2 = np.meshgrid(np.linspace(0.2, 2.2, 120), np.linspace(0.2, 2.2, 120))
cap_single = ((L1 + L2) ** 2) / np.pi
cf = ax[1].contourf(L1, L2, 2.0 * np.pi - cap_single, levels=24, cmap="RdYlGn")
ax[1].contour(L1, L2, 2.0 * np.pi - cap_single, levels=[0.0], colors="#111", linewidths=2.2)
ax[1].set(title=r"7B. Net Pants Savings $2\pi - (\Lambda_1 + \Lambda_2)^2/\pi > 0$",
          xlabel=r"First Loop $\Lambda_1$", ylabel=r"Second Loop $\Lambda_2$")
fig.colorbar(cf, ax=ax[1], fraction=0.046, label="Net Area Saved")

fig.tight_layout(); fig.savefig("visualizations/surgery_7_theta_pants_cut.png"); plt.close(fig)
with open("results/surgery_7_theta_pants_cut.json", "w") as f: json.dump({"threshold": "Lambda_1 + Lambda_2 <= sqrt(2)*pi"}, f, indent=2)
