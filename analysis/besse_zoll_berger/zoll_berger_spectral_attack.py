import numpy as np
import matplotlib.pyplot as plt
from scipy.integrate import simpson, cumulative_trapezoid

# 1. Mathematical Setup: Besse / Zoll Blaschke Surfaces & Berger Sphere Deformations
# A Zoll surface on S^2 has metric g = (1 + h(cos(r)))^2 dr^2 + sin^2(r) dtheta^2
# where h: [-1, 1] -> (-1, 1) is an ODD smooth function: h(-x) = -h(x).
# By Besse's Theorem on Zoll/Blaschke manifolds:
#   1) Every geodesic is closed of identical length L = 2*pi (so every equator is a closed geodesic of length 2*pi).
#   2) Despite varying Gaussian curvature K(r) != 1, Total Area(S^2_Zoll) = 4*pi identically!
#   3) The northern hemisphere D^2_Zoll has boundary length 2*pi and area 2*pi*(1 + int_0^1 h).
#      If h >= 0 on [0, 1], the metric is at least the round one, so there are no shortcuts, and
#      the area is > 2*pi unless h = 0. So these surfaces do not give a second 2*pi extremal.
# The poles are smooth only if h(1) = h(-1) = 0; otherwise they are cone points.

N = 3000
r = np.linspace(1e-5, np.pi - 1e-5, N)
x = np.cos(r)

# Family of odd Zoll deformation functions h_eps(x) = eps * (x - x^3), with h(1) = 0: smooth poles
epsilons = np.linspace(0.0, 0.55, 9)
zoll_results = []

for eps in epsilons:
    # Odd function h(cos r) guaranteeing all geodesics close at period 2*pi
    h = eps * (x - x**3)
    dh_dx = eps * (1.0 - 3.0 * x**2)
    
    # Arc-length differential ds = (1 + h(cos r)) dr, azimuthal radius R(r) = sin(r)
    ds_dr = 1.0 + h
    s = cumulative_trapezoid(ds_dr, r, initial=0)
    
    # Total closed geodesic length (meridian loop 2 * s(pi))
    geodesic_period = 2.0 * s[-1]
    
    # Area of northern Zoll hemisphere r in [0, pi/2] (bounded by equator r = pi/2 of length 2*pi)
    r_n = np.linspace(0.0, np.pi / 2, N)
    x_n = np.cos(r_n)
    area_hemi = 2 * np.pi * simpson(np.sin(r_n) * (1.0 + eps * (x_n - x_n**3)), x=r_n)
    area_total = 2 * np.pi * simpson(np.sin(r) * ds_dr, x=r)
    
    # Gaussian curvature K = -f''/f in arc length, f = sin(r), d/ds = (1 + h)^(-1) d/dr:
    # K = (1 + h(x) - x * h'(x)) / (1 + h(x))^3 with x = cos(r)
    K = (1.0 + h - x * dh_dx) / (1.0 + h)**3
    # Checks: Gauss-Bonnet (fails for a wrong K or for cone points) and the exact area
    total_K = 2 * np.pi * simpson(K * np.sin(r) * ds_dr, x=r)
    assert abs(total_K - 4 * np.pi) < 1e-6, total_K
    assert abs(area_hemi - 2 * np.pi * (1 + eps / 4)) < 1e-8, area_hemi

    # Upper bound for the first nonzero Laplace eigenvalue: Rayleigh quotient of cos(r) minus its
    # mean. (For h != 0 the mean of cos(r) is not zero, so it must be subtracted.)
    dA = np.sin(r) * ds_dr
    phi = x - simpson(x * dA, x=r) / simpson(dA, x=r)
    lambda_1_est = simpson(np.sin(r)**2 / (1.0 + h)**2 * dA, x=r) / simpson(phi**2 * dA, x=r)

    zoll_results.append({
        "eps": eps, "r": r, "s": s, "K": K, "h": h,
        "geodesic_period": geodesic_period,
        "area_hemi": area_hemi, "area_total": area_total,
        "lambda_1": lambda_1_est, "total_K": total_K
    })

# 2. Berger Sphere Hopf-Fibration Spectral Deformation g_t = g_base + t^2 * eta (x) eta on S^3 -> S^2
# Fiber shrinkage t in (0, 1.5] deforms S^3 (radius 1) toward S^2(1/2) while tracking first non-zero eigenvalues:
# Base eigenvalues on S^3: lifts from S^2(1/2) have 8; the linear functions have 2 + 1/t^2 (3 at t = 1)
t_vals = np.linspace(0.25, 1.6, 300)
lam_horizontal = 8.0 * np.ones_like(t_vals)         # Lift of the first eigenmode of S^2(1/2): 2 / (1/2)^2 = 8
lam_fiber = 2.0 + 1.0 / (t_vals**2)                 # Vertical Hopf fiber eigenmode
lam_1_berger = np.minimum(lam_horizontal, lam_fiber)
berger_vol = 2 * (np.pi**2) * t_vals                # Vol(S^3, g_t) = 2 * pi^2 * t
# Normalized Yau/Gromov spectral-area invariant: lambda_1(g_t) * Vol(g_t)^(2/3)
spectral_invariant = lam_1_berger * (berger_vol**(2.0 / 3.0))

# 3. Save Quantitative Report
with open("analysis/besse_zoll_berger/zoll_berger_report.md", "w") as out:
    out.write("# Besse / Zoll Blaschke Manifold & Berger Sphere Spectral Attack\n\n")
    out.write("| Zoll Odd Deformation $\\varepsilon$ | Closed Geodesic Period | Zoll Hemisphere Area | Total $S^2$ Area | $\\min K(r)$ | $\\max K(r)$ | Upper bound for $\\lambda_1$ | $\\int K\\,dA / 4\\pi$ |\n")
    out.write("| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |\n")
    for res in zoll_results:
        out.write(f"| {res['eps']:.3f} | {res['geodesic_period']:.5f} | {res['area_hemi']:.5f} | {res['area_total']:.5f} | {np.min(res['K']):+.4f} | {np.max(res['K']):+.4f} | {res['lambda_1']:.5f} | {res['total_K'] / (4 * np.pi):.6f} |\n")
    out.write("\nThe metric is $(1+h(\\cos r))^2dr^2+\\sin^2 r\\,d\\theta^2$ with $h=\\varepsilon(x-x^3)$. Since $h(\\pm1)=0$, "
              "the poles are smooth.\nThe curvature is $K=(1+h-xh'(x))/(1+h)^3$. For $\\varepsilon>0$ the hemisphere has "
              "no shortcuts and area\n$2\\pi(1+\\varepsilon/4)>2\\pi$, so it is not a second extremal. "
              "The total sphere area is always $4\\pi$.\n")

# 4. Generate High-Resolution Complex Colourful Visuals (300 DPI)
plt.style.use("dark_background")
fig = plt.figure(figsize=(18, 12), dpi=300)
cmap = plt.get_cmap("plasma")
colors = cmap(np.linspace(0.1, 0.95, len(zoll_results)))

# Panel A: Zoll Gaussian Curvature Profiles K(r) at constant total sphere area 4*pi
ax1 = fig.add_subplot(2, 2, 1)
for res, c in zip(zoll_results, colors):
    ax1.plot(res["r"], res["K"], color=c, lw=2.0, label=f"$\\varepsilon={res['eps']:.2f}$")
ax1.axhline(1.0, color="#00ffcc", ls="--", lw=1.6, label="Round Sphere $K \\equiv 1$")
ax1.axvline(np.pi / 2, color="#ff4466", ls=":", lw=1.5, label="Zoll Equator ($L = 2\\pi$)")
ax1.set_title("Besse–Zoll Blaschke Curvature $K(r)$, Total Area $4\\pi$", fontsize=12, fontweight="bold")
ax1.set_xlabel("Colatitude $r \\in (0, \\pi)$")
ax1.set_ylabel("Gaussian Curvature $K(r)$")
ax1.grid(alpha=0.2)
ax1.legend(fontsize=8, ncol=2)

# Panel B: 3D Isometric Embeddings of Asymmetric Zoll Surfaces (All Geodesics Closed, Area = 4*pi)
ax2 = fig.add_subplot(2, 2, 2, projection="3d")
theta_3d = np.linspace(0, 2 * np.pi, 160)
r_sub = r[::25]
R_m, T_m = np.meshgrid(r_sub, theta_3d)
# Only eps < 1/2: beyond that K < 0 at the south pole and this surface of revolution does not embed
for idx, cm in [(0, "viridis"), (4, "magma"), (6, "cool")]:
    res = zoll_results[idx]
    # Meridional height z(r) integrated from dz/dr = sqrt((1 + h)^2 - cos^2(r))
    dz_sq = (1.0 + res["h"])**2 - np.cos(r)**2
    assert dz_sq.min() > -1e-12
    dz_dr = np.sqrt(np.maximum(dz_sq, 0.0))
    z_prof = cumulative_trapezoid(dz_dr, r, initial=0)
    z_prof -= z_prof[len(r) // 2]  # Center equator at z = 0
    z_sub = z_prof[::25]
    X_3d = np.sin(R_m) * np.cos(T_m)
    Y_3d = np.sin(R_m) * np.sin(T_m)
    Z_3d = np.tile(z_sub, (len(theta_3d), 1))
    ax2.plot_surface(X_3d, Y_3d, Z_3d, cmap=cm, alpha=0.52, edgecolor="none")
ax2.set_title("Zoll Surfaces, $\\varepsilon = 0, 0.28, 0.41$ (Total Area $4\\pi$)", fontsize=12, fontweight="bold")
ax2.set_xlabel("X")
ax2.set_ylabel("Y")
ax2.set_zlabel("Height Z")

# Panel C: Berger Sphere Spectral Crossing (Horizontal vs. Hopf Fiber Eigenmodes)
ax3 = fig.add_subplot(2, 2, 3)
ax3.plot(t_vals, lam_horizontal, color="#00ffcc", lw=2.3, ls="--", label="Horizontal $S^2(1/2)$ Mode ($\\lambda = 8$)")
ax3.plot(t_vals, lam_fiber, color="#ff4466", lw=2.3, label="Hopf Fiber Mode ($\\lambda = 2 + t^{-2}$)")
ax3.plot(t_vals, lam_1_berger, color="#ffaa00", lw=3.0, alpha=0.85, label="First Eigenvalue $\\lambda_1(S^3, g_t)$")
ax3.axvline(1.0, color="white", ls=":", lw=1.4, label="Round $S^3$ ($t = 1, \\lambda_1 = 3$)")
ax3.axvline(1.0 / np.sqrt(6.0), color="#aa66ff", ls="--", lw=1.5, label="Spectral Crossing ($t = 1/\\sqrt{6}, \\lambda_1 = 8$)")
ax3.set_ylim(1.5, 10.0)
ax3.set_title("Berger Sphere Hopf-Fibration Spectral Deformation", fontsize=12, fontweight="bold")
ax3.set_xlabel("Hopf Fiber Aspect Ratio $t$")
ax3.set_ylabel("Laplacian Eigenvalue $\\lambda$")
ax3.grid(alpha=0.2)
ax3.legend(fontsize=8.5)

# Panel D: Spectral-Geometric Rigidity (hemisphere area vs. upper bound for lambda_1)
ax4 = fig.add_subplot(2, 2, 4)
eps_arr = [res["eps"] for res in zoll_results]
hemi_arr = [res["area_hemi"] for res in zoll_results]
lam_arr = [res["lambda_1"] for res in zoll_results]

ax4_twin = ax4.twinx()
p1 = ax4.plot(eps_arr, hemi_arr, color="#00ffcc", marker="o", lw=2.4, label="Zoll Hemisphere Area $A(D^2_{\\mathrm{Zoll}})$")
ax4.axhline(2 * np.pi, color="#00ffcc", ls="--", alpha=0.5)
ax4.text(0.3, 2 * np.pi - 0.05, "round hemisphere, area $2\\pi$", color="#00ffcc", fontsize=9)
p2 = ax4_twin.plot(eps_arr, lam_arr, color="#ff66aa", marker="s", lw=2.2, ls="-.", label="Upper Bound for $\\lambda_1(g_\\varepsilon)$")
ax4.set_ylim(2 * np.pi - 0.15, max(hemi_arr) + 0.15)
ax4.set_title("Hemisphere Area $2\\pi(1 + \\varepsilon/4)$ and Spectral Bound", fontsize=12, fontweight="bold")
ax4.set_xlabel("Zoll Odd Deformation Amplitude $\\varepsilon$")
ax4.set_ylabel("Filling Hemisphere Area", color="#00ffcc")
ax4_twin.set_ylabel("Upper Bound for $\\lambda_1$", color="#ff66aa")
ax4.grid(alpha=0.2)
lines = p1 + p2
labels = [l.get_label() for l in lines]
ax4.legend(lines, labels, fontsize=8.5, loc="upper left")

plt.suptitle("Gromov Filling Area Conjecture: Besse–Zoll Blaschke Manifolds & Berger Sphere Spectrum", fontsize=15, fontweight="bold", y=0.98)
plt.tight_layout(rect=[0, 0, 1, 0.95])
plt.savefig("visuals/besse_zoll_berger_attack.png", dpi=300)
print("Saved visuals/besse_zoll_berger_attack.png and analysis/besse_zoll_berger/zoll_berger_report.md")
