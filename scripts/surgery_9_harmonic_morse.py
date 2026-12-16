import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
fig, ax = plt.subplots(1, 2, figsize=(11.8, 4.5))

# 9A: Harmonic Morse potential u(x) with saddle critical point on genus-2 handle
x, y = np.meshgrid(np.linspace(-1.6, 1.6, 220), np.linspace(-1.2, 1.2, 220))
# Double-well harmonic-like Morse landscape with saddle at (0,0)
U_morse = 0.5 + 0.35 * (x**2 - 0.8*y**2) - 0.12 * (x**4)
cf = ax[0].contourf(x, y, U_morse, levels=24, cmap="coolwarm")
ax[0].contour(x, y, U_morse, levels=[0.5], colors="#111", linewidths=2.4)
ax[0].scatter([0.0], [0.0], color="#ffff00", edgecolor="#111", s=70, zorder=5, label="Morse Saddle ($\\nabla_g u = 0$)")
ax[0].set(title=r"9A. Harmonic Level-Set Foliation $\{u = t\}$ & Saddle", xlabel="$x$", ylabel="$y$"); ax[0].legend(loc="upper right")
fig.colorbar(cf, ax=ax[0], fraction=0.046, label="Potential $u(x)$")

# 9B: Harmonic capacity bound Lambda^2 / C vs Two-Cap Cost Lambda^2 / pi
Cs = np.linspace(0.6, 4.5, 200)
Lam = 1.8
area_harm = (Lam ** 2) / Cs
cap_cost = (Lam ** 2) / np.pi
ax[1].plot(Cs, area_harm, color="#1b9e77", lw=2.3, label=r"Harmonic Flux Area $\Lambda^2 / \operatorname{Cap}(\partial M, \sigma)$")
ax[1].axhline(cap_cost, color="#d95f02", ls="--", lw=2, label=r"Two-Cap Cost $\Lambda^2 / \pi$")
ax[1].axvline(np.pi, color="#7570b3", ls=":", lw=1.8, label=r"Critical Capacity $C^* = \pi$")
ax[1].fill_between(Cs, cap_cost, area_harm, where=(Cs <= np.pi), color="#1b9e77", alpha=0.15, label=r"Surplus Regime ($\operatorname{Cap} \leq \pi$)")
ax[1].set(title="9B. Harmonic Capacity vs. Two-Cap Gluing Cost", xlabel=r"Handle Harmonic Capacity $C$", ylabel="Area", ylim=(0, 4.5))
ax[1].grid(alpha=0.3); ax[1].legend(fontsize=8)

fig.tight_layout(); fig.savefig("visualizations/surgery_9_harmonic_morse.png"); plt.close(fig)
with open("results/surgery_9_harmonic_morse.json", "w") as f: json.dump({"critical_capacity": round(np.pi, 5)}, f, indent=2)
