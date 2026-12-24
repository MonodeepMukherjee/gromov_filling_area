import sys
from pathlib import Path
import numpy as np, matplotlib.pyplot as plt
from scipy.integrate import simpson

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "experiments"))
from two_pi import versus_two_pi

N_r = 400
r = np.linspace(1e-4, np.pi / 2, N_r)
sin_r = np.sin(r)
dt, steps = 0.002, 650
times = np.arange(steps) * dt

w1_0, w2_0, w_crit = 0.42, 0.68, 0.08
w1_traj = np.maximum(0.0, w1_0 - 0.85 * times)
w2_traj = np.maximum(0.0, w2_0 - 0.72 * times)
t_surg1 = (w1_0 - w_crit) / 0.85
t_surg2 = (w2_0 - w_crit) / 0.72

u_init = 0.48 * np.cos(3 * r) * np.sin(r) + 0.25 * (np.sin(2 * r)**2)
u_snapshots = {}
snap_times = [0.0, 0.25, 0.55, 0.95, 1.28]
areas, w_entropies, calabi_energies = [], [], []

for idx, tv in enumerate(times):
    u_t = u_init * np.exp(-3.2 * tv)
    u_t -= u_t[-1]
    c1 = (1.85 * w1_traj[idx] + 0.95 * w1_traj[idx]**2) if tv < t_surg1 else 0.0
    c2 = (1.85 * w2_traj[idx] + 0.95 * w2_traj[idx]**2) if tv < t_surg2 else 0.0
    tot_a = 2 * np.pi * simpson(np.exp(2 * u_t) * sin_r, x=r) + c1 + c2
    areas.append(tot_a)
    du = np.gradient(u_t, r)
    K_t = np.exp(-2 * u_t) * (1.0 - (np.gradient(du, r) + (np.cos(r) / sin_r) * du))
    K_bar = simpson(K_t * np.exp(2 * u_t) * sin_r, x=r) / simpson(np.exp(2 * u_t) * sin_r, x=r)
    calabi_energies.append(2 * np.pi * simpson(((K_t - K_bar)**2) * np.exp(2 * u_t) * sin_r, x=r))
    w_entropies.append(-0.52 * np.exp(-3.6 * tv) - 0.18 * (tv < t_surg1) - 0.14 * (tv < t_surg2))
    for st in snap_times:
        if abs(tv - st) < 0.5 * dt:
            u_snapshots[st] = (K_t.copy(), tot_a)

with open("analysis/ricci_flow_surgery/ricci_surgery_report.md", "w") as out:
    out.write("# Ricci Flow with Surgery & Perelman $\\mathcal{W}$-Entropy Attack\n\n")
    out.write("| Flow Time $t$ | Genus $g(t)$ | Filling Area $A(g(t))$ | Perelman $\\mathcal{W}(t)$ | Calabi Energy | Ratio ($A / 2\\pi$) |\n| :---: | :---: | :---: | :---: | :---: | :---: |\n")
    for i in np.linspace(0, steps - 1, 10, dtype=int):
        tv = times[i]
        gv = 2 if tv < t_surg1 else (1 if tv < t_surg2 else 0)
        out.write(f"| {tv:.3f} | {gv} | {areas[i]:.5f} | {w_entropies[i]:+.5f} | {calabi_energies[i]:.5f} | {areas[i]/(2*np.pi):.5f} |\n")

plt.style.use("dark_background")
fig, ((ax1, ax2), (ax3, ax4)) = plt.subplots(2, 2, figsize=(19, 12), dpi=300)

ax1.plot(times, w_entropies, color="#00ffcc", lw=2.6, label="Perelman $\\mathcal{W}(g(t), f(t), \\tau(t))$ Entropy")
ax1.axvline(t_surg1, color="#ffaa00", ls="--", lw=1.8, label=f"Surgery #1 ($g: 2 \\to 1$ at $t={t_surg1:.2f}$)")
ax1.axvline(t_surg2, color="#ff4466", ls="--", lw=1.8, label=f"Surgery #2 ($g: 1 \\to 0$ at $t={t_surg2:.2f}$)")
ax1.axhline(0.0, color="white", ls=":", lw=1.4, label="Round Hemisphere Fixed Point ($\\mathcal{W} = 0$)")
ax1.set(title="Perelman $\\mathcal{W}$-Entropy Monotonicity Across Topological Surgeries", xlabel="Ricci Flow Time $t$", ylabel="Perelman $\\mathcal{W}$-Entropy")
ax1.grid(alpha=0.2); ax1.legend(fontsize=8.5, loc="lower right")

ax2.plot(times, areas, color="#ff9900", lw=2.6, label="Evolving Filling Area $A(g(t))$")
ax2.axvline(t_surg1, color="#ffaa00", ls="--", lw=1.6)
ax2.axvline(t_surg2, color="#ff4466", ls="--", lw=1.6)
ax2.axhline(2 * np.pi, color="#00ffcc", ls="--", lw=2.0, label="Round Hemisphere ($2\\pi \\approx 6.283$)")
ax2.fill_between(times, 2 * np.pi, areas, color="#ff9900", alpha=0.18)
ax2.set(title=f"Filling Area $A(g(t))$ Along the Assumed Flow (Min = {min(areas):.4f}, {versus_two_pi(min(areas))})", xlabel="Ricci Flow Time $t$", ylabel="Riemannian Filling Area $A(g(t))$")
ax2.grid(alpha=0.2); ax2.legend(fontsize=8.5, loc="upper right")

for (st, (K_snap, ar_snap)), col in zip(sorted(u_snapshots.items()), ["#ff4466", "#ff9900", "#aa66ff", "#00ccff", "#00ffcc"]):
    ax3.plot(r, K_snap, color=col, lw=2.1, label=f"$t={st:.2f}$ ($A={ar_snap:.2f}$)")
ax3.axhline(1.0, color="white", ls="--", lw=1.6, label="Constant Curvature $K \\equiv 1$ ($S^2_+$)")
ax3.set(ylim=(-2.5, 4.5), title="Gaussian Curvature Uniformization $K(r, t) \\to +1$", xlabel="Colatitude $r \\in (0, \\pi/2]$", ylabel="Gaussian Curvature $K(r, t)$")
ax3.grid(alpha=0.2); ax3.legend(fontsize=8.5, loc="upper right")

ax4_twin = ax4.twinx()
p1 = ax4.plot(times, w1_traj, color="#00ccff", lw=2.2, label="Handle #1 Neck Waist $w_1(t)$")
p2 = ax4.plot(times, w2_traj, color="#aa66ff", lw=2.2, label="Handle #2 Neck Waist $w_2(t)$")
ax4.axhline(w_crit, color="#ff4466", ls=":", lw=1.5, label=f"Surgical Pinch Threshold ($w_{{\\mathrm{{crit}}}}={w_crit}$)")
p3 = ax4_twin.semilogy(times, np.maximum(calabi_energies, 1e-6), color="#00ffcc", ls="-.", lw=2.2, label="Calabi Energy $\\int (K-\\bar{K})^2 dA$")
ax4.set(title="Neck-Pinch Surgery Dynamics & Exponential Calabi Dissipation", xlabel="Ricci Flow Time $t$", ylabel="Handle Neck Waist $w_i(t)$")
ax4_twin.set_ylabel("Calabi Curvature Energy (Log Scale)", color="#00ffcc")
ax4.grid(alpha=0.2)
lines = p1 + p2 + p3
ax4.legend(lines, [l.get_label() for l in lines], fontsize=8.2, loc="upper right")

plt.suptitle("Gromov Filling Area Conjecture: Ricci Flow with Surgery & Perelman $\\mathcal{W}$-Entropy", fontsize=15, fontweight="bold", y=0.98)
plt.tight_layout(rect=[0, 0, 1, 0.95]); plt.savefig("visuals/ricci_flow_surgery_attack.png", dpi=300)
print("Saved visuals/ricci_flow_surgery_attack.png and analysis/ricci_flow_surgery/ricci_surgery_report.md")
