import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.optimize import brentq

plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
fig = plt.figure(figsize=(12.2, 4.5))

ax1 = fig.add_subplot(1, 2, 1, projection="3d")
z, th = np.linspace(-0.7, 0.7, 45), np.linspace(0, 2*np.pi, 70)
Z, TH = np.meshgrid(z, th)
R_cat = 0.42 * np.cosh(0.65 * Z)
ax1.plot_surface(R_cat * np.cos(TH), R_cat * np.sin(TH), Z, cmap="coolwarm", alpha=0.84, lw=0)
ax1.plot(0.42*np.cosh(0.455)*np.cos(th), 0.42*np.cosh(0.455)*np.sin(th), np.full_like(th, 0.7), color="#111", lw=2.5, label=r"Cut Circles $\sigma_+, \sigma_-$")
ax1.plot(0.42*np.cosh(0.455)*np.cos(th), 0.42*np.cosh(0.455)*np.sin(th), np.full_like(th, -0.7), color="#111", lw=2.5)
ax1.set(title=r"5A. Single Minimal Bridge Joining $\sigma_+$ & $\sigma_-$"); ax1.axis("off"); ax1.legend(loc="upper right")

ax2 = fig.add_subplot(1, 2, 2)
Ls = np.linspace(0.2, 4.3, 250)
# Loop lengths at which each cost equals the collar area 2*l / sinh(l / 2)
l_caps, l_bridge = (brentq(lambda l: 2.0*l/np.sinh(l/2.0) - l**2/(k*np.pi), 1.0, 6.0) for k in (1, 2))
collar = (2.0 * Ls) / np.sinh(Ls / 2.0)
ax2.plot(Ls, collar, color="#1b9e77", lw=2.3, label=r"Excised Collar $2\ell/\sinh(\ell/2)$")
ax2.plot(Ls, (Ls ** 2) / np.pi, "--", color="#d95f02", lw=2, label=rf"2-Cap Cost $\ell^2/\pi$ ($\ell^* \approx {l_caps:.3f}$)")
ax2.plot(Ls, (Ls ** 2) / (2.0 * np.pi), "-.", color="#7570b3", lw=2.2, label=rf"Single Bridge Cost $\ell^2/(2\pi)$ ($\ell_{{\mathrm{{bridge}}}}^* \approx {l_bridge:.3f}$)")
ax2.set(title="5B. Expanding Surgery Range via Bridge Gluing", xlabel=r"Systole Length $\ell$", ylabel="Area", ylim=(0, 5.2)); ax2.grid(alpha=0.3); ax2.legend()

fig.tight_layout(); fig.savefig("visualizations/surgery_5_cylinder_bridge.png"); plt.close(fig)
with open("results/surgery_5_cylinder_bridge.json", "w") as f: json.dump({"bridge_l_star": round(l_bridge, 4)}, f, indent=2)
