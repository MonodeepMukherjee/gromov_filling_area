import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
fig, ax = plt.subplots(1, 2, figsize=(11.8, 4.5))

# 8A: Cheeger bottleneck neck separating high-area handle lobe from boundary disk
x = np.linspace(-2.0, 2.5, 300)
profile = np.where(x < 0, 1.15 * np.sqrt(np.maximum(0, 1 - (x/2.0)**2)),
                   0.22 + 0.95 * np.sin(np.pi * np.clip(x / 2.5, 0, 1))**1.3)
ax[0].fill_between(x, -profile, profile, color="#7570b3", alpha=0.22)
ax[0].plot(x, profile, color="#111", lw=2); ax[0].plot(x, -profile, color="#111", lw=2)
ax[0].plot([0.0, 0.0], [-0.22, 0.22], color="#ff2222", lw=3.2, label=r"Cheeger Bottleneck $\Gamma$ ($L = \min L_g$)")
ax[0].text(-1.2, 0.0, r"$M_{\mathrm{bnd}}$ ($\partial M = S^1$)", fontsize=9.5, ha="center")
ax[0].text(1.3, 0.0, r"Isolated Handle $\operatorname{Area} \geq L/h_0$", fontsize=9.5, ha="center")
ax[0].set(title="8A. Cheeger Isoperimetric Bottleneck Decomposition", xlabel="Axial Coordinate", ylabel="Profile Radius")
ax[0].grid(alpha=0.3); ax[0].legend(loc="upper left")

# 8B: Cheeger area lower bound L / h0 vs Disk Cap Cost L^2 / (4*pi)
L = np.linspace(0.2, 5.0, 200)
for h0, col in [(0.8, "#1b9e77"), (1.2, "#d95f02"), (1.8, "#7570b3")]:
    ax[1].plot(L, L / h0, lw=2, color=col, label=f"Cheeger Lobe Area $L / h_0$ ($h_0={h0}$)")
ax[1].plot(L, (L**2)/(4.0*np.pi), "k--", lw=2.2, label=r"Glued Disk Cap $L^2 / (4\pi)$")
ax[1].set(title=r"8B. Cheeger Cut Savings ($L \leq 4\pi / h_0$)", xlabel=r"Bottleneck Length $L$", ylabel="Area", ylim=(0, 4.5))
ax[1].grid(alpha=0.3); ax[1].legend(fontsize=8)

fig.tight_layout(); fig.savefig("visualizations/surgery_8_cheeger_bottleneck.png"); plt.close(fig)
with open("results/surgery_8_cheeger_bottleneck.json", "w") as f: json.dump({"cheeger_condition": "L <= 4*pi / h0"}, f, indent=2)
