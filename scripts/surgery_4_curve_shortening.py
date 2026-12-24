import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
fig, ax = plt.subplots(1, 2, figsize=(11.5, 4.4))

th = np.linspace(0, 2*np.pi, 200)
for t, col in [(0.0, "#e7298a"), (0.35, "#d95f02"), (0.8, "#7570b3"), (2.0, "#1b9e77")]:
    r_t = 1.0 + 0.55 * np.exp(-1.8 * t) * np.cos(3.0 * th)
    ax[0].plot(r_t * np.cos(th), r_t * np.sin(th), lw=2, color=col,
               label=f"CSF $t={t}$" + (r" $\to$ Geodesic $\sigma$" if t == 2.0 else ""))
ax[0].set(title=r"4A. Curve-Shortening Flow $\partial_t \gamma_t = \kappa_g \mathbf{n}$", xlabel="$x$", ylabel="$y$", aspect="equal")
ax[0].grid(alpha=0.3); ax[0].legend(loc="upper right")

ts = np.linspace(0, 2.5, 200)
# Assumed curve and cost for illustration; no flow is computed
swept = 0.85 * (1.0 - np.exp(-2.2 * ts)) + 1.15
ax[1].plot(ts, swept, color="#1b9e77", lw=2.3, label="Assumed Swept Area + Collar")
ax[1].axhline(1.65, color="#d95f02", ls="--", lw=2, label="Assumed Two-Cap Cost (1.65)")
ax[1].fill_between(ts, 1.65, swept, where=(swept >= 1.65), color="#1b9e77", alpha=0.15, label="Difference of the Two")
ax[1].set(title="4B. Illustration With Assumed Numbers", xlabel="Flow Time $t$", ylabel="Area (Assumed)"); ax[1].grid(alpha=0.3); ax[1].legend()

fig.tight_layout(); fig.savefig("visualizations/surgery_4_curve_shortening.png"); plt.close(fig)
with open("results/surgery_4_curve_shortening.json", "w") as f: json.dump({"status": "illustration with assumed curves, nothing verified"}, f, indent=2)
