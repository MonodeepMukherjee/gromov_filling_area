import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.optimize import brentq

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
u, v = np.linspace(0, 2*np.pi, 100), np.linspace(0, 2*np.pi, 45)
U, V = np.meshgrid(u, v)
r = 0.58 * (1.0 - 0.62 * np.exp(-((U - np.pi)/0.45)**2))

ax1 = fig.add_subplot(1, 3, 1, projection="3d")
ax1.plot_surface((1.6 + r*np.cos(V))*np.cos(U), (1.6 + r*np.cos(V))*np.sin(U), r*np.sin(V), cmap="viridis", alpha=0.55, lw=0)
UC, VC = np.meshgrid(np.linspace(np.pi - 0.35, np.pi + 0.35, 30), v)
rc = 0.58 * (1.0 - 0.62 * np.exp(-((UC - np.pi)/0.45)**2))
ax1.plot_surface((1.6 + rc*np.cos(VC))*np.cos(UC), (1.6 + rc*np.cos(VC))*np.sin(UC), rc*np.sin(VC), color="#ff3333", alpha=0.88)
ax1.set(title="1A. Pinched KHB Collar to Excise"); ax1.axis("off")

ax2 = fig.add_subplot(1, 3, 2, projection="3d")
UR, VR = np.meshgrid(np.linspace(-np.pi + 0.38, np.pi - 0.38, 85), v)
rr = 0.58 * (1.0 - 0.62 * np.exp(-((UR - np.pi)/0.45)**2))
ax2.plot_surface((1.6 + rr*np.cos(VR))*np.cos(UR), (1.6 + rr*np.cos(VR))*np.sin(UR), rr*np.sin(VR), cmap="viridis", alpha=0.55, lw=0)
for u_cut, sgn in [(np.pi - 0.38, 1.0), (np.pi + 0.38, -1.0)]:
    r_cut = 0.58 * (1.0 - 0.62 * np.exp(-((u_cut - np.pi)/0.45)**2))
    XC, YC, ZC = cap_hemisphere([1.6*np.cos(u_cut), 1.6*np.sin(u_cut), 0.0], [-sgn*np.sin(u_cut), sgn*np.cos(u_cut), 0.0], r_cut)
    ax2.plot_surface(XC, YC, ZC, color="#d95f02", alpha=0.92)
ax2.set(title="1B. Collar Removed + 2 Caps Glued"); ax2.axis("off")

ax3 = fig.add_subplot(1, 3, 3)
ls = np.linspace(0.2, 2.6, 200)
eff = (2.0 / ls) / np.cosh(ls / 2.0)
ax3.plot(ls, eff, color="#1b9e77", lw=2.3, label=r"KHB Collar $\frac{2}{\ell}\operatorname{sech}(\ell/2)$")
ax3.axhline(1.0 / np.pi, color="#d95f02", ls="--", lw=2, label=r"2-Cap Cost $1/\pi$")
ax3.fill_between(ls, 1.0/np.pi, eff, where=(eff >= 1.0/np.pi), color="#1b9e77", alpha=0.15, label="Scale-Free Surplus")
ax3.set(title="1C. Conformal Area Balance", xlabel=r"Cuff Length $\ell_k$", ylabel=r"Area / $\Lambda_k^2$"); ax3.grid(alpha=0.3); ax3.legend()

fig.tight_layout(); fig.savefig("visualizations/surgery_1_khb_collar.png"); plt.close(fig)
# Cuff length at which the collar area equals the cost of two caps
l_star = brentq(lambda l: (2.0/l)/np.cosh(l/2.0) - 1.0/np.pi, 1.0, 6.0)
with open("results/surgery_1_khb_collar.json", "w") as f: json.dump({"l_star": round(l_star, 4), "plot": "visualizations/surgery_1_khb_collar.png"}, f, indent=2)
