import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
fig, ax = plt.subplots(1, 3, figsize=(14.5, 4.3))

X, Y = np.meshgrid(np.linspace(-1.2, 1.2, 200), np.linspace(-1.5, 1.5, 200))
R_dist = np.abs(X) * (1.0 + 0.25 * np.cos(2.0 * Y))
cf = ax[0].contourf(X, Y, R_dist, levels=18, cmap="YlGnBu")
ax[0].axvline(0.0, color="#ff3333", lw=2.8, label=r"Minimal Loop $\sigma$ (Length $\Lambda$)")
ax[0].axvline(-0.45, color="#d95f02", ls="--", lw=1.8, label=r"Tube Cut $r = \Lambda/(2\pi)$")
ax[0].axvline(0.45, color="#d95f02", ls="--", lw=1.8)
ax[0].set(title=r"3A. Coarea Foliation $r(x)=d_g(x,\sigma)$", xlabel="Normal Distance $r$", ylabel="Arc $s$"); ax[0].legend(loc="upper right")
fig.colorbar(cf, ax=ax[0], fraction=0.046)

r = np.linspace(0, 0.8, 150)
# Assumed slice lengths for illustration
L_r = 2.0 * np.pi * (1.0 + 0.35 * (r ** 2))
ax[1].plot(r, L_r, color="#1b9e77", lw=2.3, label=r"Assumed Slice Length $2\pi(1 + 0.35r^2)$")
ax[1].axhline(2.0 * np.pi, color="#d95f02", ls="--", lw=2, label=r"Systole Floor $\Lambda$")
ax[1].fill_between(r[r <= 0.5], 0, L_r[r <= 0.5], color="#1b9e77", alpha=0.16, label=r"Excised Tube ($r \leq 0.5$)")
ax[1].set(title=r"3B. Coarea Integral $\int_{-R}^R L_g(r)\,dr \geq 2 R \Lambda$", xlabel="Tube Radius $r$", ylabel="Perimeter"); ax[1].grid(alpha=0.3); ax[1].legend()

R_vals, Lam = np.linspace(0.0, 0.4, 150), 1.5
ax[2].plot(R_vals, 2.0 * R_vals * Lam, color="#1b9e77", lw=2.3, label=r"Coarea Tube Area $2 R \Lambda$")
ax[2].axhline((Lam ** 2) / np.pi, color="#d95f02", ls="--", lw=2, label=r"Two-Cap Cost $\Lambda^2 / \pi$")
ax[2].axvline(Lam / (2.0 * np.pi), color="#7570b3", ls=":", lw=1.8, label=r"Critical $R^* = \Lambda/(2\pi)$")
ax[2].set(title="3C. Tube Radius vs. Cap Cost", xlabel="Tube Half-Width $R$", ylabel="Area"); ax[2].grid(alpha=0.3); ax[2].legend()

fig.tight_layout(); fig.savefig("visualizations/surgery_3_coarea_tube.png"); plt.close(fig)
with open("results/surgery_3_coarea_tube.json", "w") as f: json.dump({"critical_radius_ratio": "Lambda / (2*pi)"}, f, indent=2)
