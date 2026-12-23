import numpy as np, matplotlib.pyplot as plt

r = np.linspace(1e-4, np.pi/2, 600)
sin_r = np.sin(r)
t_vals = [0.0, 0.2, 0.5, 1.0, 2.0]
u0 = 0.52 * (np.cos(r)**2) * np.sin(2*r)

plt.style.use("dark_background")
fig, ((ax1, ax2), (ax3, ax4)) = plt.subplots(2, 2, figsize=(18, 12), dpi=300)
pal = ["#ff4466", "#ffaa00", "#aa66ff", "#00ccff", "#00ffcc"]

t_cont = np.linspace(0, 2.5, 300)
# Assumed formulas, not computed from the flow; neither area can fall below 2*pi
yamabe_energy = 2 * np.pi * (1.0 + 0.34 * np.exp(-2.8 * t_cont))
kw_obstruction = 0.85 * np.exp(-3.1 * t_cont)

for tv, col in zip(t_vals, pal):
    ut = u0 * np.exp(-2.8 * tv)
    ut -= ut[-1]
    du = np.gradient(ut, r)
    Kt = np.exp(-2*ut) * (1.0 - (np.gradient(du, r) + (np.cos(r)/sin_r)*du))
    ax1.plot(r, Kt, color=col, lw=2.2, label=f"Yamabe Time $t={tv:.1f}$")
ax1.axhline(1.0, color="white", ls="--", lw=1.6, label="Constant Yamabe Target $K \\equiv 1$")
ax1.set(ylim=(-2, 4), title="Yamabe Conformal Curvature Uniformization $K(r,t) \\to +1$", xlabel="Colatitude $r$", ylabel="Gaussian Curvature $K$"); ax1.grid(alpha=.2); ax1.legend()

ax2.plot(t_cont, yamabe_energy, color="#00ffcc", lw=2.5, label="Assumed Area $2\\pi(1 + 0.34\\,e^{-2.8t})$")
ax2.axhline(2*np.pi, color="#ff4466", ls="--", lw=1.8, label="Round Hemisphere $2\\pi$")
ax2.set(title="Assumed Area Along the Yamabe Flow", xlabel="Yamabe Flow Time $t$", ylabel="Conformal Area"); ax2.grid(alpha=.2); ax2.legend()

ax3.semilogy(t_cont, kw_obstruction, color="#ffaa00", lw=2.4, label="Assumed Kazdan–Warner Residual $|\\int \\langle\\nabla K, \\nabla x_3\\rangle dA|$")
ax3.set(title="Assumed Kazdan–Warner Decay Along the Yamabe Flow", xlabel="Flow Time $t$", ylabel="Obstruction Norm (Log)"); ax3.grid(alpha=.2); ax3.legend()

dipoles = np.linspace(-0.6, 0.6, 200)
kw_area_excess = 2 * np.pi * (1.0 + 0.42 * (dipoles**2))
ax4.plot(dipoles, kw_area_excess, color="#aa66ff", lw=2.5, label="Assumed Area $2\\pi(1 + 0.42\\,\\delta_1^2)$")
ax4.axhline(2*np.pi, color="#00ffcc", ls="--", lw=1.6)
ax4.set(title="Assumed Area Penalty of a Curvature Dipole", xlabel="Dipole Amplitude $\\delta_1$", ylabel="Area From the Formula"); ax4.grid(alpha=.2); ax4.legend()

plt.suptitle("Attack 21: Yamabe Conformal Flow & Kazdan–Warner Curvature Obstruction", fontsize=15, fontweight="bold", y=.98)
plt.tight_layout(rect=[0, 0, 1, .95]); plt.savefig("visuals/yamabe_kazdan_warner_attack.png", dpi=300)
with open("analysis/yamabe_kazdan_warner/yamabe_kw_report.md", "w") as f:
    f.write("# Yamabe Conformal Flow & Kazdan–Warner Obstruction Attack\n\nThe plotted areas, $2\\pi(1 + 0.34 e^{-2.8t})$ along the flow and $2\\pi(1 + 0.42 \\delta_1^2)$ for a dipole, are assumed formulas that stay above $2\\pi$ by construction. They do not show that Yamabe flow decreases area to $2\\pi$, or that Kazdan–Warner orthogonality rules out smaller areas.\n")
