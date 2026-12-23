import os
import subprocess
from datetime import datetime, timezone
import numpy as np
import scipy.optimize as opt
import scipy.integrate as integrate
import matplotlib.pyplot as plt
import matplotlib.colors as mcolors
from matplotlib.colors import LinearSegmentedColormap
from two_pi import versus_two_pi

OUTPUT_DIR = "visuals/complex_analysis"
REPORT_FILE = "docs/reports/COMPLEX_ANALYSIS_RESULTS.md"
TARGET_AREA = 2 * np.pi
os.makedirs(OUTPUT_DIR, exist_ok=True)


def beltrami_conformal_factor(z, alpha, beta):
    mu = alpha * z + beta * (z ** 2)
    return np.abs(1.0 + mu * np.exp(-2j * np.angle(z + 1e-12)))


def boundary_length(alpha, beta, n_pts=2048):
    theta = np.linspace(0, 2 * np.pi, n_pts, endpoint=False)
    z = np.exp(1j * theta)
    ds = beltrami_conformal_factor(z, alpha, beta)
    return integrate.simpson(ds, x=theta)


def filling_area(alpha, beta, n_r=120, n_theta=240):
    r = np.linspace(1e-5, 1.0, n_r)
    theta = np.linspace(0, 2 * np.pi, n_theta, endpoint=False)
    R, TH = np.meshgrid(r, theta, indexing="ij")
    Z = R * np.exp(1j * TH)
    mu = alpha * Z + beta * (Z ** 2)
    jacobian = np.maximum(1e-6, 1.0 - np.abs(mu) ** 2)
    raw_area = np.trapezoid(np.trapezoid(jacobian * R, theta, axis=1), r)
    b_len = boundary_length(alpha, beta)
    scale = (2 * np.pi) / b_len
    return raw_area * (scale ** 2), scale


def optimize_complex_filling():
    def objective(params):
        a_re, a_im, b_re, b_im = params
        alpha = a_re + 1j * a_im
        beta = b_re + 1j * b_im
        if np.abs(alpha) + np.abs(beta) >= 0.85:
            return 100.0
        area, _ = filling_area(alpha, beta, n_r=60, n_theta=120)
        return area

    res = opt.minimize(
        objective,
        x0=[0.15, -0.1, 0.08, 0.12],
        method="Nelder-Mead",
        options={"maxiter": 250, "xatol": 1e-4},
    )
    alpha_opt = res.x[0] + 1j * res.x[1]
    beta_opt = res.x[2] + 1j * res.x[3]
    high_res_area, scale = filling_area(alpha_opt, beta_opt, n_r=300, n_theta=600)
    return alpha_opt, beta_opt, high_res_area, scale


def generate_visualizations(alpha_opt, beta_opt, min_area):
    plt.style.use("dark_background")

    grid_n = 1200
    x = np.linspace(-1.05, 1.05, grid_n)
    y = np.linspace(-1.05, 1.05, grid_n)
    X, Y = np.meshgrid(x, y)
    Z = X + 1j * Y
    mask = np.abs(Z) <= 1.0

    phi = np.where(mask, (1.0 - alpha_opt * Z - beta_opt * (Z ** 2)) ** (-2), np.nan)
    phase = np.angle(phi)
    mag = np.log1p(np.abs(phi))

    hue = (phase + np.pi) / (2 * np.pi)
    val = 0.55 + 0.45 * np.sin(8 * mag) ** 2
    sat = 0.85 * np.ones_like(hue)

    hsv = np.stack([hue, sat, val], axis=-1)
    rgb = mcolors.hsv_to_rgb(np.nan_to_num(hsv, nan=0.0))
    rgb[~mask] = [0.04, 0.05, 0.08]

    fig, ax = plt.subplots(figsize=(10, 10), dpi=300)
    ax.imshow(rgb, extent=[-1.05, 1.05, -1.05, 1.05], origin="lower")

    w_approx = Z - 0.5 * alpha_opt * (Z ** 2) - (1.0 / 3.0) * beta_opt * (Z ** 3)
    w_imag = np.where(mask, np.imag(w_approx), np.nan)
    ax.contour(X, Y, w_imag, levels=28, colors="white", linewidths=0.45, alpha=0.45)

    circle = plt.Circle((0, 0), 1.0, color="#00f5d4", fill=False, lw=1.8)
    ax.add_patch(circle)
    ax.set_title(
        f"Holomorphic Quadratic Differential & Strebel Trajectories\n"
        f"Min Conformal Area = {min_area:.6f}  (2π = {TARGET_AREA:.6f})",
        fontsize=13,
        pad=14,
        color="#f8f9fa",
    )
    ax.axis("off")
    fig1_path = os.path.join(OUTPUT_DIR, "beltrami_strebel_phase_300dpi.png")
    plt.savefig(fig1_path, dpi=300, bbox_inches="tight", facecolor="#0a0c14")
    plt.close(fig)

    a_vals = np.linspace(-0.45, 0.45, 65)
    b_vals = np.linspace(-0.45, 0.45, 65)
    A, B = np.meshgrid(a_vals, b_vals)
    Area_Grid = np.zeros_like(A)

    for i in range(A.shape[0]):
        for j in range(A.shape[1]):
            al = A[i, j] + 0.1j
            be = B[i, j] - 0.1j
            Area_Grid[i, j], _ = filling_area(al, be, n_r=45, n_theta=90)

    cmap = LinearSegmentedColormap.from_list(
        "gromov", ["#0b132b", "#1c2541", "#3a506b", "#5bc0be", "#fde74c"]
    )
    fig, ax = plt.subplots(figsize=(11, 8.5), dpi=300)
    cf = ax.contourf(A, B, Area_Grid, levels=45, cmap=cmap)
    cs = ax.contour(
        A, B, Area_Grid, levels=[TARGET_AREA, 6.4, 6.6, 7.0], colors="white", linewidths=0.9
    )
    ax.clabel(cs, inline=True, fontsize=8, fmt="%.3f")
    cbar = plt.colorbar(cf, ax=ax)
    cbar.set_label("Normalized Filling Area (Boundary = 2π)", fontsize=11)

    ax.set_xlabel("Re(α) — First Beltrami Harmonic", fontsize=11)
    ax.set_ylabel("Re(β) — Second Beltrami Harmonic", fontsize=11)
    ax.set_title(
        "Gromov Filling Area Landscape over Holomorphic Beltrami Slice\n"
        f"Smallest Area Found = {min_area:.6f} ({versus_two_pi(min_area)})",
        fontsize=13,
        pad=12,
    )
    fig2_path = os.path.join(OUTPUT_DIR, "teichmuller_area_landscape_300dpi.png")
    plt.savefig(fig2_path, dpi=300, bbox_inches="tight", facecolor="#0a0c14")
    plt.close(fig)

    return fig1_path, fig2_path


def write_report_and_push(alpha_opt, beta_opt, min_area, scale, fig1, fig2):
    timestamp = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")
    gap = min_area - TARGET_AREA
    report = f"""# Complex Analytic & Teichmüller Attack on Gromov's Filling Area Conjecture

- **Timestamp:** {timestamp}
- **Method:** Holomorphic Beltrami differentials $\\mu(z) = \\alpha z + \\beta z^2$ & Jenkins–Strebel quadratic differential trajectories (0-token local compute)
- **Optimal Beltrami Parameters:** $\\alpha = {alpha_opt:.5f}$, $\\beta = {beta_opt:.5f}$
- **Boundary Normalization Scale:** `{scale:.6f}` (enforcing $\\ell(\\partial D) = 2\\pi$)
- **Computed Minimal Filling Area:** `{min_area:.8f}`
- **Gromov Conjectured Lower Bound ($2\\pi$):** `{TARGET_AREA:.8f}`
- **Difference from $2\\pi$:** `{gap:+.8e}` ({versus_two_pi(min_area)})

## High-Resolution Visualizations
1. `{fig1}` — 300 DPI Domain coloring of $\\Phi(z) = (1 - \\alpha z - \\beta z^2)^{{-2}}$ with Strebel horizontal trajectories.
2. `{fig2}` — 300 DPI Conformal filling area surface across the $(\\text{{Re}}(\\alpha), \\text{{Re}}(\\beta))$ Teichmüller slice.
"""
    with open(REPORT_FILE, "w", encoding="utf-8") as f:
        f.write(report)

    subprocess.run(["git", "add", OUTPUT_DIR, REPORT_FILE, "experiments/run_complex_attack.py"], check=True)
    subprocess.run(
        [
            "git",
            "commit",
            "-m",
            f"Add complex Beltrami-Strebel analysis and 300DPI visuals (Area={min_area:.6f}, {versus_two_pi(min_area)})",
        ],
        check=True,
    )
    subprocess.run(["git", "push"], check=True)


if __name__ == "__main__":
    alpha_opt, beta_opt, min_area, scale = optimize_complex_filling()
    f1, f2 = generate_visualizations(alpha_opt, beta_opt, min_area)
    write_report_and_push(alpha_opt, beta_opt, min_area, scale, f1, f2)
    print(f"Done. Minimal Area = {min_area:.8f} ({versus_two_pi(min_area)}). Pushed to Git.")
