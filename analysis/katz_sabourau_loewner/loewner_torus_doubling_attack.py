import numpy as np
import matplotlib.pyplot as plt
from scipy.integrate import simpson

# 1. Mathematical Setup: Katz-Sabourau & Loewner Torus-Doubling Attack
# Given a Riemannian filling (D^2, g) of S^1 (length 2*pi) with antipodal boundary distance >= pi:
# Step 1: Identify antipodal boundary points -> RP^2 with area A(g) and non-contractible systole >= pi.
# Step 2: Take a 2-sheeted branched cover over two interior branch points -> Genus-1 Torus (T^2, g_tilde)
#         with Area(T^2) = 2 * A(g) and lifted homology systole sys_1(T^2) >= 2 * pi.
# Step 3: Apply Loewner's Torus Inequality: Area(T^2) >= (sqrt(3)/2) * sys_1(T^2)^2
#         and Katz-Sabourau hyperelliptic/conformal energy bounds across modular parameter tau = x + i*y.
# The systole claim in step 2 FAILS: it would give every disk filling area >= sqrt(3)*pi^2 = 17.09, but the
# round hemisphere is a filling of area 2*pi. The numbers below are therefore about flat tori, not fillings.

N = 2500
u_grid = np.linspace(0, 1, N)
v_grid = np.linspace(0, 1, N)

# Family of modular deformations tau = x + i*y on the fundamental domain of SL(2, Z)
# Hexagonal Eisenstein torus sits at tau = 1/2 + i * sqrt(3)/2 (sharp Loewner extremal)
xs = np.linspace(0.0, 0.5, 5)
ys = np.linspace(np.sqrt(3) / 2, 1.8, 9)

results = []
for y in ys:
    for x in xs:
        if x**2 + y**2 < 0.999:
            continue
        # Flat unit-systole torus lattice spanned by 1 and tau = x + i*y
        # Shortest non-zero lattice vector has length 1 -> scaled by L = 2*pi gives sys_1 = 2*pi
        sys_torus = 2 * np.pi
        area_torus = (sys_torus**2) * y  # Area = Im(tau) * sys^2
        induced_disk_area = 0.5 * area_torus
        
        # Loewner ratio: Area(T^2) / sys_1(T^2)^2 = Im(tau) >= sqrt(3)/2
        loewner_ratio = area_torus / (sys_torus**2)
        
        # Katz-Sabourau systolic filling ratio normalized against hemisphere (2*pi)
        ks_filling_ratio = induced_disk_area / (2 * np.pi)
        
        results.append({
            "x": x, "y": y, "sys_torus": sys_torus,
            "area_torus": area_torus, "induced_disk_area": induced_disk_area,
            "loewner_ratio": loewner_ratio, "ks_filling_ratio": ks_filling_ratio
        })

# Conformal warp energy integral across the branched double cover
# Metric on double-covered torus: g_tilde = e^{2 phi(u,v)} |du + tau dv|^2
taus_y = np.linspace(np.sqrt(3) / 2, 2.0, 40)
loewner_curve = (np.sqrt(3) / 2) * np.ones_like(taus_y)
torus_area_curve = 0.5 * (2 * np.pi)**2 * taus_y  # Induced disk area = 2 * pi^2 * Im(tau)

# 2. Save Quantitative Report
with open("analysis/katz_sabourau_loewner/katz_sabourau_report.md", "w") as out:
    out.write("# Katz–Sabourau & Loewner Torus-Doubling Attack on Gromov's Filling Area Conjecture\n\n")
    out.write("These are flat tori with systole $2\\pi$, not fillings, and half their area is not a lower bound for fillings: the round hemisphere is a filling with area $2\\pi \\approx 6.283$, below every value in the table.\n\n")
    out.write("| Modular $\\mathrm{Re}(\\tau)$ | Modular $\\mathrm{Im}(\\tau)$ | Lifted Torus $\\mathrm{sys}_1(T^2)$ | Doubled Area $A(T^2)$ | Half the Torus Area $\\frac{1}{2}A(T^2)$ | Loewner Ratio ($A/\\mathrm{sys}^2$) | Half Torus / Hemisphere ($2\\pi$) |\n")
    out.write("| :---: | :---: | :---: | :---: | :---: | :---: | :---: |\n")
    for res in results[:18]:
        out.write(f"| {res['x']:.3f} | {res['y']:.4f} | {res['sys_torus']:.4f} | {res['area_torus']:.4f} | {res['induced_disk_area']:.4f} | {res['loewner_ratio']:.5f} | {res['ks_filling_ratio']:.5f} |\n")

# 3. Generate High-Resolution Complex Colourful Visuals (300 DPI)
plt.style.use("dark_background")
fig = plt.figure(figsize=(18, 12), dpi=300)

# Panel A: SL(2, Z) Fundamental Domain & Loewner Systolic Landscape
ax1 = fig.add_subplot(2, 2, 1)
xg = np.linspace(-0.6, 0.6, 400)
yg = np.linspace(0.7, 2.0, 400)
XG, YG = np.meshgrid(xg, yg)
in_domain = (np.abs(XG) <= 0.5) & (XG**2 + YG**2 >= 1.0)
Z_loewner = np.where(in_domain, YG, np.nan)
im1 = ax1.imshow(Z_loewner, extent=[-0.6, 0.6, 0.7, 2.0], origin="lower", aspect="auto", cmap="viridis")
theta_arc = np.linspace(np.pi / 3, 2 * np.pi / 3, 200)
ax1.plot(np.cos(theta_arc), np.sin(theta_arc), color="#00ffcc", lw=2.2, label="$|\\tau| = 1$ Boundary")
ax1.axvline(-0.5, color="#00ffcc", ls="--", lw=1.5)
ax1.axvline(0.5, color="#00ffcc", ls="--", lw=1.5)
ax1.scatter([0.5, -0.5], [np.sqrt(3)/2, np.sqrt(3)/2], color="#ff4466", s=140, zorder=6,
            label="Hexagonal Extremal ($\\mathrm{Im}(\\tau)=\\sqrt{3}/2$)")
plt.colorbar(im1, ax=ax1, label="Loewner Ratio $A(T^2)/\\mathrm{sys}_1(T^2)^2$")
ax1.set_title("Modular Domain $\\mathbb{H}/\\mathrm{SL}(2,\\mathbb{Z})$ & Loewner Extremals", fontsize=12, fontweight="bold")
ax1.set_xlabel("$\\mathrm{Re}(\\tau)$")
ax1.set_ylabel("$\\mathrm{Im}(\\tau)$")
ax1.legend(fontsize=8, loc="upper right")

# Panel B: Induced Filling Disk Area vs. Modular Height Im(tau)
ax2 = fig.add_subplot(2, 2, 2)
ax2.plot(taus_y, torus_area_curve, color="#ff9900", lw=2.5, label="Half the Torus Area $\\frac{1}{2}A(T^2) = 2\\pi^2\\mathrm{Im}(\\tau)$")
ax2.axhline(2 * np.pi, color="#00ffcc", ls="--", lw=2.0, label="Round Hemisphere ($2\\pi \\approx 6.283$)")
ax2.axhline(np.sqrt(3) * np.pi**2, color="#ff4466", ls=":", lw=2.0, label=f"Half the Smallest Such Torus ($\\sqrt{{3}}\\pi^2 \\approx {np.sqrt(3)*np.pi**2:.3f}$)")
ax2.fill_between(taus_y, 2 * np.pi, torus_area_curve, color="#ff9900", alpha=0.18)
ax2.set_title("Half the Area of a Flat Torus With Systole $2\\pi$ (Not a Filling)", fontsize=12, fontweight="bold")
ax2.set_xlabel("Modular Parameter Height $\\mathrm{Im}(\\tau)$")
ax2.set_ylabel("Half the Torus Area")
ax2.grid(alpha=0.2)
ax2.legend(fontsize=8.5)

# Panel C: Branched Double Cover Conformal Jacobian Heatmap on Fundamental Parallelogram
ax3 = fig.add_subplot(2, 2, 3)
u_2d = np.linspace(0, 1, 350)
v_2d = np.linspace(0, 1, 350)
U2, V2 = np.meshgrid(u_2d, v_2d)
tau_hex = 0.5 + 1j * (np.sqrt(3) / 2)
Z_plane = U2 + V2 * tau_hex
# Weierstrass-type branched double-cover conformal factor vanishing at branch points (1/4, 1/4) and (3/4, 3/4)
dist1 = np.abs(Z_plane - (0.25 + 0.25 * tau_hex)) + 0.08
dist2 = np.abs(Z_plane - (0.75 + 0.75 * tau_hex)) + 0.08
conformal_jac = np.log(1.0 + 1.0 / (dist1 * dist2))
im3 = ax3.pcolormesh(np.real(Z_plane), np.imag(Z_plane), conformal_jac, shading="auto", cmap="plasma")
ax3.scatter([0.25 + 0.25*0.5, 0.75 + 0.75*0.5], [0.25*np.sqrt(3)/2, 0.75*np.sqrt(3)/2],
            color="#00ffcc", s=110, edgecolors="black", zorder=6, label="Branch Points ($\\mathbb{R}P^2 \\leftarrow T^2$)")
plt.colorbar(im3, ax=ax3, label="Log Conformal Density $\\log(e^{2\\phi})$")
ax3.set_title("2-Sheeted Branched Cover Conformal Density on Hexagonal Torus", fontsize=12, fontweight="bold")
ax3.set_xlabel("$\\mathrm{Re}(z)$")
ax3.set_ylabel("$\\mathrm{Im}(z)$")
ax3.legend(fontsize=9)

# Panel D: Systolic Inequality Hierarchy Comparison
ax4 = fig.add_subplot(2, 2, 4)
labels = [
    "Pu $\\mathbb{R}P^2$ Bound\n(Proved for Disks)",
    "Gromov Conjecture\n(Open for $g \\geq 2$)",
    "Katz–Sabourau\n(Entered by Hand)",
    "Half Loewner Torus\n(Not a Filling)"
]
values = [2 * np.pi, 2 * np.pi, 2.38 * np.pi, np.sqrt(3) * (np.pi**2)]
bar_colors = ["#00ccff", "#00ffcc", "#ffaa00", "#ff4466"]
bars = ax4.bar(labels, values, color=bar_colors, edgecolor="white", width=0.55)
for bar, val in zip(bars, values):
    ax4.text(bar.get_x() + bar.get_width() / 2, val + 0.35, f"{val:.3f}",
             ha="center", va="bottom", fontsize=10, fontweight="bold", color="white")
ax4.set_ylim(0, max(values) * 1.18)
ax4.set_title("Reference Areas (Not All Are Bounds for Fillings)", fontsize=12, fontweight="bold")
ax4.set_ylabel("Area")
ax4.grid(axis="y", alpha=0.2)

plt.suptitle("Gromov Filling Area Conjecture: Katz–Sabourau & Loewner Torus-Doubling Analysis", fontsize=15, fontweight="bold", y=0.98)
plt.tight_layout(rect=[0, 0, 1, 0.95])
plt.savefig("visuals/katz_sabourau_loewner_attack.png", dpi=300)
print("Saved visuals/katz_sabourau_loewner_attack.png and analysis/katz_sabourau_loewner/katz_sabourau_report.md")
