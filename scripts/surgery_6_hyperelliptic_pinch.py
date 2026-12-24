import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.optimize import brentq

plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
fig = plt.figure(figsize=(14.5, 4.5))

# 6A: Branched double cover sheets with Weierstrass slit [p1, p2]
ax1 = fig.add_subplot(1, 3, 1, projection="3d")
x, y = np.meshgrid(np.linspace(-1.4, 1.4, 70), np.linspace(-1.4, 1.4, 70))
z_top = 0.65 + 0.18 * np.sqrt(np.maximum(0.02, (x**2 - 0.25)**2 + y**2))
z_bot = -z_top
ax1.plot_surface(x, y, z_top, cmap="viridis", alpha=0.55, lw=0)
ax1.plot_surface(x, y, z_bot, cmap="plasma", alpha=0.55, lw=0)
t_slit = np.linspace(-0.5, 0.5, 50)
ax1.plot(t_slit, np.zeros_like(t_slit), np.zeros_like(t_slit), color="#ff1111", lw=3.2, label=r"Branch Slit $[p_1, p_2]$ ($\delta=\Lambda/2$)")
ax1.set(title="6A. Double-Cover Branch Cut Lift"); ax1.axis("off"); ax1.legend(loc="upper right", fontsize=8)

# 6B: Collapsed slit-cap gluing after merging branch points p1 -> p2
ax2 = fig.add_subplot(1, 3, 2, projection="3d")
z_merged = 0.65 + 0.18 * np.sqrt(x**2 + y**2)
ax2.plot_surface(x, y, z_merged, cmap="viridis", alpha=0.6, lw=0)
u, v = np.meshgrid(np.linspace(0, 2*np.pi, 40), np.linspace(0, np.pi/2, 20))
ax2.plot_surface(0.32*np.cos(u)*np.sin(v), 0.32*np.sin(u)*np.sin(v), 0.65 + 0.32*np.cos(v), color="#1b9e77", alpha=0.92)
ax2.set(title=r"6B. Merged Branch Slit-Cap ($\Lambda^2/4\pi$)"); ax2.axis("off")

# 6C: Cost comparison (Lambda^2 / 4pi vs Lambda^2 / pi)
ax3 = fig.add_subplot(1, 3, 3)
Ls = np.linspace(0.2, 5.4, 250)
# Loop lengths at which each cost equals the collar area 2*l / sinh(l / 2)
l_caps, l_slit = (brentq(lambda l: 2.0*l/np.sinh(l/2.0) - l**2/(k*np.pi), 1.0, 8.0) for k in (1, 4))
collar = (2.0 * Ls) / np.sinh(Ls / 2.0)
ax3.plot(Ls, collar, color="#1b9e77", lw=2.3, label=r"Excised Collar $2\ell/\sinh(\ell/2)$")
ax3.plot(Ls, (Ls**2)/np.pi, "--", color="#d95f02", lw=1.8, label=rf"Standard 2-Cap $\ell^2/\pi$ ($\ell^*\approx {l_caps:.3f}$)")
ax3.plot(Ls, (Ls**2)/(4.0*np.pi), "-.", color="#7570b3", lw=2.3, label=rf"Double-Cover Slit-Cap $\ell^2/(4\pi)$ ($\ell_{{\mathrm{{hyp}}}}^*\approx {l_slit:.3f}$)")
ax3.set(title="6C. 75% Cap-Cost Reduction via Sheet Pinch", xlabel=r"Lifted Loop Length $\Lambda$", ylabel="Area", ylim=(0, 5.2)); ax3.grid(alpha=0.3); ax3.legend(fontsize=8)

fig.tight_layout(); fig.savefig("visualizations/surgery_6_hyperelliptic_pinch.png"); plt.close(fig)
with open("results/surgery_6_hyperelliptic_pinch.json", "w") as f: json.dump({"slit_cap_cost": "Lambda^2 / (4*pi)", "critical_l_star": round(l_slit, 4)}, f, indent=2)
