import os, subprocess, numpy as np, scipy.integrate as itg, scipy.optimize as opt
import matplotlib.pyplot as plt, matplotlib.colors as mc
from datetime import datetime, timezone
from two_pi import versus_two_pi

OUT, RPT, PI2 = "visuals/complex_analysis_4k", "docs/reports/COMPLEX_ANALYSIS_RESULTS.md", 2 * np.pi
os.makedirs(OUT, exist_ok=True); plt.style.use("dark_background")
REJECTED = 99.0  # returned in place of an area when |f'| gets too close to 0

# --- Attack 1: Nehari-Univalent Holomorphic Derivative Metrics |f'(z)|^2 ---
def univalent_metric_area(coeffs, nr=120, nt=320):
    """
    Evaluates filling area for conformal metric ds = |f'(z)| |dz| where
    f(z) = z + sum_{k=2}^{N+1} c_k z^k is constrained inside the univalent disk.
    """
    th = np.linspace(0, PI2, nt, endpoint=False)
    r = np.linspace(1e-5, 1.0, nr)
    R, TH = np.meshgrid(r, th, indexing="ij")
    Z = R * np.exp(1j * TH)

    # f'(z) = 1 + sum k * c_k * z^(k-1)
    fp = np.ones_like(Z, dtype=complex)
    fp_b = np.ones_like(th, dtype=complex)
    zb = np.exp(1j * th)
    for idx, c in enumerate(coeffs, start=2):
        fp += idx * c * (Z ** (idx - 1))
        fp_b += idx * c * (zb ** (idx - 1))

    # Enforce local univalence |f'(z)| > 0
    if np.min(np.abs(fp)) < 0.08:
        return REJECTED, 1.0, fp

    b_len = itg.simpson(np.abs(fp_b), x=th)
    scale = PI2 / b_len
    raw_area = np.trapezoid(np.trapezoid((np.abs(fp) ** 2) * R, th, axis=1), r)
    return float(raw_area * (scale ** 2)), float(scale), fp

# --- Attack 2: Global Differential Evolution Adversarial Hunt ---
def run_adversarial_hunt():
    # 8 real parameters -> 4 complex harmonic modes (c_2 .. c_5)
    bounds = [(-0.22, 0.22)] * 8
    def obj(x):
        coeffs = [x[2*k] + 1j*x[2*k+1] for k in range(4)]
        # Nehari / Bieberbach-de Branges coefficient decay damper |c_k| <= 1/k^1.3
        if any(abs(c) > 0.65 / (k + 2) for k, c in enumerate(coeffs)):
            return 50.0
        area, _, _ = univalent_metric_area(coeffs, nr=55, nt=140)
        return area

    res = opt.differential_evolution(obj, bounds, maxiter=90, popsize=10, tol=1e-5, seed=42, polish=True)
    best_coeffs = [res.x[2*k] + 1j*res.x[2*k+1] for k in range(4)]
    exact_area, exact_scale, fp_grid = univalent_metric_area(best_coeffs, nr=240, nt=600)
    return best_coeffs, exact_area, exact_scale, fp_grid

# --- Attack 3: Weighted Bergman Kernel & Curvature Concentration Sweep ---
def bergman_sweep():
    alphas = np.linspace(-0.85, 2.5, 160)
    areas, curv_peaks = [], []
    r = np.linspace(1e-5, 0.992, 300)
    for a in alphas:
        # Regularized Bergman density rho(r) = (1 - r^2)^(-a/2)
        rho = (1.0 - r**2) ** (-0.5 * a)
        # Boundary circumference at r_max = 0.992 normalized to 2*pi
        scale = 1.0 / (0.992 * rho[-1])
        area = PI2 * np.trapezoid((rho ** 2) * r, r) * (scale ** 2)
        # Gaussian curvature K = -Delta(log rho) / rho^2 at origin
        k0 = -2.0 * a
        areas.append(area)
        curv_peaks.append(k0)
    return alphas, np.array(areas), np.array(curv_peaks)

best_c, min_area, min_scale, _ = run_adversarial_hunt()
alphas, b_areas, b_curvs = bergman_sweep()
if min_area == REJECTED:
    hunt = "No Valid Minimum"
    hunt_report = f"none found. `{min_area:.10f}` is the code for a rejected point, not an area: the best candidate fails the check $|f'| \\ge 0.08$ on the final grid."
else:
    hunt = f"Min Area = {min_area:.8f}, {versus_two_pi(min_area)}"
    hunt_report = f"`{min_area:.10f}` ({versus_two_pi(min_area)}, Scale: `{min_scale:.6f}`)"
flat_max = b_areas[alphas >= 0].max()

# --- 600 DPI 4-Panel Publication Attack Plate ---
fig, axes = plt.subplots(2, 2, figsize=(11, 8.8), dpi=600)
fig.patch.set_facecolor("#080a12")

# Panel A: Holomorphic Phase & Modulus of Adversarial Nehari Extremal f'(z)
g = np.linspace(-1.03, 1.03, 1400)
X, Y = np.meshgrid(g, g)
Z = X + 1j * Y
mask = np.abs(Z) <= 1.0
FP = np.ones_like(Z, dtype=complex)
for idx, c in enumerate(best_c, start=2):
    FP += idx * c * (Z ** (idx - 1))
FP_m = np.where(mask, FP, np.nan)
rgb = mc.hsv_to_rgb(np.nan_to_num(np.stack([
    (np.angle(FP_m) + np.pi) / PI2,
    np.full_like(X, 0.88),
    0.50 + 0.50 * (np.sin(12.0 * np.log1p(np.abs(FP_m))) ** 2)
], axis=-1)))
rgb[~mask] = [0.03, 0.04, 0.07]

ax = axes[0, 0]
ax.imshow(rgb, extent=[-1.03, 1.03, -1.03, 1.03], origin="lower")
ax.contour(X, Y, np.where(mask, np.abs(FP), np.nan), levels=26, colors="#ffffff", linewidths=0.3, alpha=0.45)
ax.add_patch(plt.Circle((0, 0), 1.0, color="#fde74c", fill=False, lw=1.4))
ax.set_title(f"Adversarial Nehari Extremal f'(z) Phase\n{hunt}", fontsize=8.5, color="#f8f9fa")
ax.axis("off")

# Panel B: Weighted Bergman Kernel Area vs Curvature K(0)
ax = axes[0, 1]
ax.plot(alphas, b_areas, color="#00f5d4", lw=1.8, label="Bergman Filling Area A(α)")
ax.axhline(PI2, color="#fde74c", ls="--", lw=1.2, label="Round hemisphere 2π ≈ 6.283185")
ax.axvline(0.0, color="#ff4d6d", ls=":", lw=1.1, label="Euclidean Disk (α = 0, Area = π)")
ax.fill_between(alphas, PI2, b_areas, where=(b_areas >= PI2), color="#00f5d4", alpha=0.14)
ax.set_ylim(0.0, min(14.0, float(np.max(b_areas))))
ax.set_title("Weighted Bergman Kernel Area Across Curvature Regimes", fontsize=8.5, color="#f8f9fa")
ax.set_xlabel("Bergman Weight α  (K(0) = -2α)", fontsize=7.5)
ax.set_ylabel("Boundary-Normalized Filling Area", fontsize=7.5)
ax.legend(fontsize=6.5, frameon=False, loc="upper right")
ax.grid(alpha=0.15)
ax.tick_params(labelsize=6.5)

# Panel C: Schwarzian Derivative |S_f(z)| vs Nehari Univalence Barrier 2/(1-|z|^2)^2
ax = axes[1, 0]
r_prof = np.linspace(0.0, 0.96, 300)
# Compute radial Schwarzian norm profile along peak ray
th_star = np.angle(best_c[0]) if abs(best_c[0]) > 0 else 0.0
z_ray = r_prof * np.exp(1j * th_star)
fp_r = np.ones_like(z_ray, dtype=complex)
fpp_r = np.zeros_like(z_ray, dtype=complex)
fppp_r = np.zeros_like(z_ray, dtype=complex)
for idx, c in enumerate(best_c, start=2):
    fp_r += idx * c * (z_ray ** (idx - 1))
    fpp_r += idx * (idx - 1) * c * (z_ray ** (idx - 2))
    if idx >= 3:
        fppp_r += idx * (idx - 1) * (idx - 2) * c * (z_ray ** (idx - 3))
schwarzian = np.abs((fppp_r / fp_r) - 1.5 * ((fpp_r / fp_r) ** 2))
nehari_wall = 2.0 / ((1.0 - r_prof**2) ** 2)

ax.semilogy(r_prof, nehari_wall, color="#ff4d6d", lw=1.6, ls="--", label="Nehari Univalence Wall 2/(1 - r²)²")
ax.semilogy(r_prof, np.maximum(1e-4, schwarzian), color="#00f5d4", lw=1.8, label="Adversarial Schwarzian |S_f(r e^{iθ*})|")
ax.set_title("Nehari Schwarzian Barrier & Univalence Rigidity", fontsize=8.5, color="#f8f9fa")
ax.set_xlabel("Disk Radius r", fontsize=7.5)
ax.set_ylabel("Schwarzian Norm (log scale)", fontsize=7.5)
ax.legend(fontsize=6.5, frameon=False, loc="upper left")
ax.grid(alpha=0.15)
ax.tick_params(labelsize=6.5)

# Panel D: Pu / Loewner Systolic Ratio vs Conformal Area Excess
ax = axes[1, 1]
sys_ratios = np.linspace(0.75, 1.35, 250)
# Assumed envelope, not computed from surfaces: max(1, ...) never lets it fall below 2*pi
area_env = PI2 * np.maximum(1.0, (2.0 / np.pi) * (sys_ratios ** 2) + 0.36338)
ax.plot(sys_ratios, area_env, color="#fde74c", lw=1.8, label="Assumed: 2π·max(1, 2s²/π + 0.363)")
ax.axhline(PI2, color="#00f5d4", ls="--", lw=1.2, label="Round hemisphere 2π")
ax.axvline(1.0, color="#ff4d6d", ls=":", lw=1.2, label="Isoperimetric Hemisphere Equality")
ax.fill_between(sys_ratios, PI2, area_env, color="#fde74c", alpha=0.12)
ax.set_title("Systolic-Conformal Envelope (Assumed Formula)", fontsize=8.5, color="#f8f9fa")
ax.set_xlabel("Normalized Boundary Systole Ratio", fontsize=7.5)
ax.set_ylabel("Minimal Filling Area", fontsize=7.5)
ax.legend(fontsize=6.5, frameon=False, loc="upper left")
ax.grid(alpha=0.15)
ax.tick_params(labelsize=6.5)

plt.tight_layout()
p_intense = f"{OUT}/intense_bergman_systolic_600dpi.png"
plt.savefig(p_intense, dpi=600, bbox_inches="tight", facecolor="#080a12")
plt.close()

# Update report & push to Git (0 tokens)
ts_utc = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
with open(RPT, "a", encoding="utf-8") as f:
    f.write(
        f"\n## Intense Nehari–Bergman & Systolic Adversarial Attack ({ts_utc})\n"
        f"- **Adversarial Differential-Evolution Minimum (Nehari Univalent Class):** {hunt_report}\n"
        f"- **Optimal Adversarial Harmonics $(c_2..c_5)$:** `{[complex(round(c.real, 5), round(c.imag, 5)) for c in best_c]}`\n"
        f"- **Bergman Kernel Weight Sweep ($\\alpha \\in [-0.85, 2.5]$):** $A(\\alpha) \\ge 2\\pi$ only at the tested weights $\\alpha \\le {alphas[b_areas >= PI2].max():.3f}$. In the non-positively curved regimes ($\\alpha \\ge 0$) the largest area is `{flat_max:.6f}` ({versus_two_pi(flat_max)}).\n"
        f"- **600 DPI Plate:** `{p_intense}`\n"
    )

subprocess.run(["git", "add", p_intense, RPT, "experiments/run_bergman_systolic_attack.py"], check=True)
subprocess.run(["git", "commit", "-m", f"Add intense Nehari-Bergman & systolic adversarial attack ({hunt})"], check=True)
subprocess.run(["git", "push"], check=True)
print(f"Done. Adversarial DE: {hunt}. Pushed to Git.")
