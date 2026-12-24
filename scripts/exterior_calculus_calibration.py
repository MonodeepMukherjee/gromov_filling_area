import os
import sys
from pathlib import Path

import numpy as np
import matplotlib.pyplot as plt

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments"))
from two_pi import versus_two_pi  # noqa: E402

os.makedirs("docs/figures", exist_ok=True)

def build_dec_surface_mesh(genus: int, n_radial: int = 16, n_theta: int = 48):
    r = np.linspace(0.0, 1.0, n_radial)
    theta = np.linspace(0.0, 2.0 * np.pi, n_theta, endpoint=False)
    R, TH = np.meshgrid(r, theta, indexing="ij")

    g_rr = np.ones_like(R)
    g_tt = np.maximum(np.sin(0.5 * np.pi * R) ** 2, 1e-6)
    if genus > 0:
        # Assumed genus-g bump on the disc; no handles are attached
        handle_bump = 0.18 * genus * np.exp(-((R - 0.55) ** 2) / 0.03) * (np.cos(genus * TH) ** 2)
        g_rr = g_rr + handle_bump

    sqrt_det_g = np.sqrt(g_rr * g_tt)
    dr = 1.0 / (n_radial - 1)
    dth = 2.0 * np.pi / n_theta
    total_area = float(np.sum(sqrt_det_g[:-1, :] * dr * dth))

    f_r = 1.0 - np.cos(0.5 * np.pi * R[:, 0])
    df_dr = np.gradient(f_r, dr)
    comass_field = np.abs(df_dr[:, None]) / sqrt_det_g
    max_comass = float(np.max(comass_field))
    stokes_flux = float(2.0 * np.pi * f_r[-1])
    lower_bound = stokes_flux / max(max_comass, 1.0)
    return R, TH, sqrt_det_g, comass_field, total_area, lower_bound

def main():
    genera = list(range(10))
    areas = []
    cal_bounds = []

    for g in genera:
        _, _, _, _, area, lb = build_dec_surface_mesh(g)
        areas.append(area)
        cal_bounds.append(lb)

    fig, ax = plt.subplots(figsize=(8.5, 5.0), dpi=300)
    ax.plot(genera, areas, "o-", linewidth=2.2, color="#1b4965", label="Area of a disc with an assumed genus-g bump")
    ax.plot(genera, cal_bounds, "s--", linewidth=2.0, color="#ca6702", label=r"Stokes bound for that disc, $\int\alpha / \max\|d\alpha\|^*$")
    ax.axhline(2.0 * np.pi, color="#ae2012", linestyle=":", linewidth=2.0, label=r"Round hemisphere $2\pi \approx 6.2832$")
    ax.set_title("Stokes Bound for a Disc Model of Radius 1 (Not an Isometric Filling)", fontsize=12, fontweight="bold")
    ax.set_xlabel("Surface Genus g", fontsize=11)
    ax.set_ylabel("Area / Stokes bound for the model", fontsize=11)
    ax.set_xticks(genera)
    ax.grid(True, alpha=0.3)
    ax.legend(frameon=True)
    fig.tight_layout()
    fig.savefig("docs/figures/exterior_calculus_calibration_g0_9.png", dpi=300)
    plt.close(fig)

    fig, axes = plt.subplots(1, 2, subplot_kw={"projection": "polar"}, figsize=(10.0, 4.6), dpi=300)
    for idx, g in enumerate([0, 3]):
        R, TH, _, comass_field, area, _ = build_dec_surface_mesh(g)
        pcm = axes[idx].pcolormesh(TH, R, comass_field, shading="auto", cmap="viridis", vmin=0.0, vmax=1.05)
        axes[idx].set_title(f"Genus g = {g} | ||dα||* Comass\nArea = {area:.3f} ({versus_two_pi(area)})", fontsize=10.5, fontweight="bold")
    cbar = fig.colorbar(pcm, ax=axes.ravel().tolist(), shrink=0.82, pad=0.08)
    cbar.set_label(r"Pointwise Comass Norm $\|d\alpha\|_g^*$", fontsize=10)
    fig.savefig("docs/figures/dec_comass_density_polar.png", dpi=300)
    plt.close(fig)
    print("Plots generated successfully in docs/figures/")

if __name__ == "__main__":
    main()
