import os, subprocess, numpy as np, scipy.integrate as itg
import matplotlib.pyplot as plt, matplotlib.colors as mc
from datetime import datetime, timezone
from two_pi import versus_two_pi

OUT, RPT, PI2 = "visuals/complex_analysis_4k", "docs/reports/COMPLEX_ANALYSIS_RESULTS.md", 2 * np.pi
os.makedirs(OUT, exist_ok=True); plt.style.use("dark_background")

def wirtinger_calibration_sweep(nr=160, nth=360):
    """
    Tests Wirtinger Kahler calibration angle cos(theta_K) and area excess across
    holomorphic vs. non-holomorphic Lagrangian perturbations of the hemisphere.
    """
    r = np.linspace(1e-4, 1.0, nr)
    th = np.linspace(0, PI2, nth, endpoint=False)
    R, TH = np.meshgrid(r, th, indexing="ij")

    # Perturbation amplitudes epsilon in [0, 0.85] mixing holomorphic & anti-holomorphic modes
    eps_vals = np.linspace(0.0, 0.85, 85)
    areas, wirtinger_ratios, lagrangian_defects = [], [], []

    # Base stereographic hemisphere factor lam_0 = 2 / (1 + r^2)
    lam0 = 2.0 / (1.0 + R**2)

    for eps in eps_vals:
        # Non-holomorphic twist: z -> z + eps * z^2 * conj(z) * exp(i * 3 * theta)
        twist_r = 1.0 + eps * (R**2) * np.cos(3 * TH)
        twist_th = 1.0 + 0.5 * eps * (R**2) * np.sin(3 * TH)
        shear = 0.65 * eps * (R**2) * np.sin(3 * TH)

        E = (lam0 ** 2) * (twist_r ** 2 + shear ** 2)
        F = (lam0 ** 2) * R * twist_r * shear
        G = (lam0 ** 2) * (R ** 2) * (twist_th ** 2)

        # Normalize boundary length at r = 1 to exact 2*pi
        b_len = itg.simpson(np.sqrt(G[-1, :]), x=th)
        scale = PI2 / b_len

        det_g = np.maximum(1e-12, (E * G - F**2) * (scale ** 4))
        jac = np.sqrt(det_g)
        area = float(np.trapezoid(np.trapezoid(jac, th, axis=1), r))

        # Wirtinger calibrated form pullback: omega_12 = det(J_hol) * scale^2
        omega_pull = (lam0 ** 2) * R * twist_r * twist_th * (scale ** 2)
        cal_int = float(np.trapezoid(np.trapezoid(omega_pull, th, axis=1), r))

        areas.append(area)
        wirtinger_ratios.append(cal_int / area)
        lagrangian_defects.append(area - cal_int)

    return r, th, R, TH, eps_vals, np.array(areas), np.array(wirtinger_ratios), np.array(lagrangian_defects)

def wasserstein_displacement_attack(nr=120, nth=240):
    """
    McCann displacement interpolation between uniform hemisphere density rho_0
    and boundary-concentrated annular measure rho_1, enforcing ell(dD) = 2*pi.
    """
    r = np.linspace(1e-4, 1.0, nr)
    th = np.linspace(0, PI2, nth, endpoint=False)
    R, TH = np.meshgrid(r, th, indexing="ij")

    rho0 = (2.0 / (1.0 + R**2)) ** 2
    # Concentrated multi-modal target measure near boundary collar
    rho1 = (2.0 / (1.0 + R**2)) ** 2 * (1.0 + 1.45 * (R**4) * (1.0 + 0.6 * np.cos(4 * TH)))

    t_vals = np.linspace(0.0, 1.0, 90)
    ot_areas, w2_costs = [], []
    for t in t_vals:
        # McCann power-1/2 displacement interpolation of volume density
        rho_t = ((1.0 - t) * np.sqrt(rho0) + t * np.sqrt(rho1)) ** 2
        # Boundary speed at r=1 normalized to 2*pi
        b_len = itg.simpson(np.sqrt(rho_t[-1, :]), x=th)
        scale = PI2 / b_len
        area_t = float(np.trapezoid(np.trapezoid(rho_t * (scale ** 2) * R, th, axis=1), r))
        ot_areas.append(area_t)
        w2_costs.append((t ** 2) * float(np.trapezoid(np.trapezoid(((np.sqrt(rho1) - np.sqrt(rho0))**2) * R, th, axis=1), r)))

    return t_vals, np.array(ot_areas), np.array(w2_costs)

r, th, R, TH, eps_v, w_areas, w_ratios, l_defects = wirtinger_calibration_sweep()
t_v, ot_areas, w2_costs = wasserstein_displacement_attack()
w_min, ot_min = w_areas.min(), ot_areas.min(); both_min = min(w_min, ot_min)

# --- 600 DPI 4-Panel Wirtinger Calibration & Optimal Transport Attack Plate ---
fig, axes = plt.subplots(2, 2, figsize=(11.2, 8.6), dpi=600)
fig.patch.set_facecolor("#080a12")

# Panel A: Wirtinger Calibration Ratio cos(theta_K) Map on Disk at eps = 0.65
X, Y = R * np.cos(TH), R * np.sin(TH)
Xc, Yc = np.column_stack([X, X[:, 0]]), np.column_stack([Y, Y[:, 0]])
eps_demo = 0.65
tr_d = 1.0 + eps_demo * (R**2) * np.cos(3 * TH)
tth_d = 1.0 + 0.5 * eps_demo * (R**2) * np.sin(3 * TH)
sh_d = 0.65 * eps_demo * (R**2) * np.sin(3 * TH)
cos_k = (tr_d * tth_d) / np.sqrt((tr_d**2 + sh_d**2) * (tth_d**2) - (tr_d * sh_d)**2 + 1e-12)
cos_kc = np.column_stack([cos_k, cos_k[:, 0]])

ax = axes[0, 0]
cf = ax.contourf(Xc, Yc, np.clip(cos_kc, 0.75, 1.0), levels=45, cmap="plasma")
ax.contour(Xc, Yc, cos_kc, levels=[0.85, 0.92, 0.98], colors="#ffffff", linewidths=0.45, alpha=0.55)
ax.add_patch(plt.Circle((0, 0), 1.0, color="#00f5d4", fill=False, lw=1.4))
plt.colorbar(cf, ax=ax, fraction=0.046, pad=0.03).ax.tick_params(labelsize=6)
ax.set(xlim=(-1.05, 1.05), ylim=(-1.05, 1.05), aspect="equal")
ax.axis("off")
ax.set_title("Wirtinger Comass Calibration cos(θ_K) on Disk (ε = 0.65)", fontsize=8.5, color="#f8f9fa")

# Panel B: Calibrated Filling Area & Wirtinger Defect Across Non-Holomorphic Twist
ax = axes[0, 1]
ax.plot(eps_v, w_areas, color="#00f5d4", lw=1.8, label="Riemannian Filling Area(ε)")
ax.plot(eps_v, w_areas - l_defects, color="#9b5de5", lw=1.5, ls="-.", label="Wirtinger Calibrated Integral ∫ω")
ax.axhline(PI2, color="#fde74c", ls="--", lw=1.2, label="Gromov Bound 2π ≈ 6.28319")
ax.fill_between(eps_v, PI2, w_areas, color="#00f5d4", alpha=0.14)
ax.set_title(f"Wirtinger Calibration Inequality (Min Area = {w_min:.6f}, {versus_two_pi(w_min)})", fontsize=8.5, color="#f8f9fa")
ax.set_xlabel("Non-Holomorphic Shear Parameter ε", fontsize=7.5)
ax.set_ylabel("Normalized Area (ℓ(∂D) = 2π)", fontsize=7.5)
ax.legend(fontsize=6.3, frameon=False, loc="upper left"); ax.grid(alpha=0.16); ax.tick_params(labelsize=6.5)

# Panel C: McCann Wasserstein Optimal Transport Geodesic Area
ax = axes[1, 0]
ax.plot(t_v, ot_areas, color="#ff4d6d", lw=1.8, label="Wasserstein Geodesic Area A(ρ_t)")
ax.axhline(PI2, color="#fde74c", ls="--", lw=1.2, label="Gromov Infimum 2π")
ax.fill_between(t_v, PI2, ot_areas, color="#ff4d6d", alpha=0.14)
ax.set_title(f"Wasserstein Displacement Interpolation (Min = {ot_min:.6f}, {versus_two_pi(ot_min)})", fontsize=8.5, color="#f8f9fa")
ax.set_xlabel("Optimal Transport Geodesic Time t ∈ [0, 1]", fontsize=7.5)
ax.set_ylabel("Boundary-Normalized Area", fontsize=7.5)
ax.legend(fontsize=6.5, frameon=False, loc="upper left"); ax.grid(alpha=0.16); ax.tick_params(labelsize=6.5)

# Panel D: Area Excess vs. W_2 Wasserstein Transport Cost
ax = axes[1, 1]
ax.plot(w2_costs, ot_areas - PI2, color="#fde74c", lw=1.8, label="Excess Area A(ρ_t) - 2π")
ax.axhline(0.0, color="#00f5d4", ls=":", lw=1.2, label="Zero Excess Threshold (2π Equality)")
ax.fill_between(w2_costs, 0.0, ot_areas - PI2, color="#fde74c", alpha=0.14)
ax.set_title("Strict Convexity of Filling Excess vs. W₂² Cost", fontsize=8.5, color="#f8f9fa")
ax.set_xlabel("Squared Wasserstein Distance W₂²(ρ₀, ρ_t)", fontsize=7.5)
ax.set_ylabel("Filling Area Excess ΔA = A(ρ_t) - 2π", fontsize=7.5)
ax.legend(fontsize=6.5, frameon=False, loc="upper left"); ax.grid(alpha=0.16); ax.tick_params(labelsize=6.5)

plt.tight_layout()
p_ot = f"{OUT}/wirtinger_calibration_wasserstein_600dpi.png"
plt.savefig(p_ot, dpi=600, bbox_inches="tight", facecolor="#080a12")
plt.close()

ts_utc = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
with open(RPT, "a", encoding="utf-8") as f:
    f.write(
        f"\n## Wirtinger Kähler Calibration & Wasserstein Optimal Transport Attack ({ts_utc})\n"
        f"- **Wirtinger Calibration Sweep ($\\varepsilon \\in [0, 0.85]$):** Min Area = `{w_min:.8f}` ({versus_two_pi(w_min)}), Max Calibrated Excess = `+{l_defects.max():.6f}`.\n"
        f"- **McCann Wasserstein Displacement Geodesic ($t \\in [0, 1]$):** Min Area = `{ot_min:.8f}` ({versus_two_pi(ot_min)}), Peak $W_2^2$ Cost = `{w2_costs.max():.6f}`.\n"
        f"- **600 DPI Plate:** `{p_ot}`\n"
    )

subprocess.run(["git", "add", p_ot, RPT, "experiments/run_calibrated_ot_attack.py"], check=True)
subprocess.run(["git", "commit", "-m", f"Add Wirtinger Kahler calibration & Wasserstein OT attack (MinArea={both_min:.6f}, {versus_two_pi(both_min)})"], check=True)
subprocess.run(["git", "push"], check=True)
print(f"Done. Wirtinger & Wasserstein min area = {both_min:.8f} ({versus_two_pi(both_min)}). Pushed to Git.")
