import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def cap_hemisphere(center, axis_dir, radius, nu=40, nv=20):
    u, v = np.linspace(0, 2*np.pi, nu), np.linspace(0, np.pi/2, nv)
    U, V = np.meshgrid(u, v)
    n = np.array(axis_dir, dtype=float); n /= np.linalg.norm(n)
    t1 = np.array([-n[1], n[0], 0.0]) if abs(n[2]) < 0.9 else np.array([1.0, 0.0, 0.0])
    t1 /= np.linalg.norm(t1); t2 = np.cross(n, t1)
    return (center[0] + radius*(np.cos(U)*np.sin(V)*t1[0] + np.sin(U)*np.sin(V)*t2[0] + np.cos(V)*n[0]),
            center[1] + radius*(np.cos(U)*np.sin(V)*t1[1] + np.sin(U)*np.sin(V)*t2[1] + np.cos(V)*n[1]),
            center[2] + radius*(np.cos(U)*np.sin(V)*t1[2] + np.sin(U)*np.sin(V)*t2[2] + np.cos(V)*n[2]))

plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
fig = plt.figure(figsize=(14.5, 4.5))
u, v = np.linspace(0, 2*np.pi, 80), np.linspace(0, 2*np.pi, 40)
U, V = np.meshgrid(u, v)
th = np.linspace(0, 2*np.pi, 80)
RB, THB = np.meshgrid(np.linspace(0.35, 1.35, 25), th)

ax1 = fig.add_subplot(1, 3, 1, projection="3d")
ax1.plot_surface((1.1 + 0.45*np.cos(V))*np.cos(U) + 1.4, (1.1 + 0.45*np.cos(V))*np.sin(U), 0.45*np.sin(V), cmap="plasma", alpha=0.55)
ax1.plot(np.full_like(th, 0.35), 0.48*np.cos(th), 0.48*np.sin(th), color="#ff0000", lw=3)
ax1.plot_surface(-RB*np.cos(THB) + 0.35, RB*np.sin(THB), 0.15*np.sin(RB*2), cmap="Blues", alpha=0.45)
ax1.set(title=r"2A. Separating Meridian $\gamma$ ($L_g(\gamma) < 2\pi$)"); ax1.axis("off")

ax2 = fig.add_subplot(1, 3, 2, projection="3d")
ax2.plot_surface(-RB*np.cos(THB) + 0.35, RB*np.sin(THB), 0.15*np.sin(RB*2), cmap="Blues", alpha=0.55)
XC, YC, ZC = cap_hemisphere([0.35, 0.0, 0.0], [1.0, 0.0, 0.0], 0.48)
ax2.plot_surface(XC, YC, ZC, color="#1b9e77", alpha=0.9)
ax2.set(title=r"2B. Handle Discarded + Disk Cap ($L^2/4\pi$)"); ax2.axis("off")

ax3 = fig.add_subplot(1, 3, 3)
L = np.linspace(0.5, 6.28, 200)
# Loewner's bound uses the handle's systole, not the separating loop, so the comparison below holds only
# if the two lengths agree; a flat cap can also shorten boundary distances
loewner, cap_cost = (np.sqrt(3.0) / 2.0) * (L ** 2), (L ** 2) / (4.0 * np.pi)
ax3.plot(L, loewner, color="#7570b3", lw=2.3, label=r"Loewner $\frac{\sqrt{3}}{2}L^2$ if $L$ Were the Systole")
ax3.plot(L, cap_cost, "--", color="#1b9e77", lw=2.2, label=r"Replaced Cap Cost $L^2 / (4\pi)$")
ax3.fill_between(L, cap_cost, loewner, color="#1b9e77", alpha=0.14, label="Difference (Not Guaranteed)")
ax3.set(title="2C. Loewner vs. Cap Cost, Assuming $L$ = Systole", xlabel=r"Separating Loop Length $L_g(\gamma)$", ylabel="Area"); ax3.grid(alpha=0.3); ax3.legend()

fig.tight_layout(); fig.savefig("visualizations/surgery_2_separating_meridian.png"); plt.close(fig)
with open("results/surgery_2_separating_meridian.json", "w") as f: json.dump({"loewner_const": round(np.sqrt(3)/2, 5), "cap_const": round(1/(4*np.pi), 5)}, f, indent=2)
