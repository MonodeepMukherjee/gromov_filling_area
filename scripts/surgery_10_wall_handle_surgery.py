import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
fig, ax = plt.subplots(1, 2, figsize=(11.8, 4.5))

# 10A: Fundamental square domain of genus-1 handle with antipodal walls + closed handle wall loop
ax[0].plot([-1, 1, 1, -1, -1], [-1, -1, 1, 1, -1], "k-", lw=2, label="Glued Handle Edges")
for y0 in np.linspace(-0.7, 0.7, 5):
    ax[0].plot([-1, 1], [y0, y0], "--", color="#1b9e77", lw=1.6, label="Boundary Walls" if y0 == -0.7 else "")
# Non-contractible closed handle wall loop (vertical red line)
ax[0].plot([0.15, 0.15], [-1, 1], color="#ff2222", lw=3, label=r"Closed Handle Wall $\omega_{\mathrm{loop}}$ (Excised)")
ax[0].scatter(np.full(5, 0.15), np.linspace(-0.7, 0.7, 5), color="#ff2222", s=55, zorder=5, label="Removed Handle Crossings")
ax[0].set(title="10A. Cossarini Handle Wall-Loop Deletion", xlabel="$x$", ylabel="$y$", aspect="equal")
ax[0].grid(alpha=0.3); ax[0].legend(loc="upper right", fontsize=7.8)

# 10B: Crossing count reduction vs Boundary Distance Preservation
n_walls = np.arange(4, 25)
crossings_with_handle = n_walls * (n_walls - 1) // 2 + n_walls
crossings_after_del = n_walls * (n_walls - 1) // 2
ax[1].plot(n_walls, crossings_with_handle, "o-", color="#d95f02", lw=2, label=r"Pre-Surgery Crossings $\binom{n}{2} + m$")
ax[1].plot(n_walls, crossings_after_del, "s--", color="#1b9e77", lw=2, label=r"Post-Surgery Crossings $\binom{n}{2}$ (Assumes $d_{\partial M}$ Is Kept)")
ax[1].set(title="10B. Zero-Cap-Cost Discrete Handle Reduction", xlabel="Number of Boundary Walls $n$", ylabel="Total Wall Crossings")
ax[1].grid(alpha=0.3); ax[1].legend(loc="upper left")

fig.tight_layout(); fig.savefig("visualizations/surgery_10_wall_handle_surgery.png"); plt.close(fig)
with open("results/surgery_10_wall_handle_surgery.json", "w") as f: json.dump({"cap_cost": 0, "crossings_saved": "m >= 1"}, f, indent=2)
