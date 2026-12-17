import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def model_ball_area_2d(K, r):
    """Exact 2D geodesic disk area Vol_K(B_K(r)) in constant curvature K."""
    if K > 0:
        sk = np.sqrt(K)
        return (2.0 * np.pi / K) * (1.0 - np.cos(sk * np.minimum(r, np.pi / sk)))
    elif K < 0:
        sk = np.sqrt(-K)
        return (2.0 * np.pi / (-K)) * (np.cosh(sk * r) - 1.0)
    else:
        return np.pi * (r ** 2)

def run_bishop_gromov_analysis():
    r = np.linspace(0.05, np.pi, 240)
    v_pos = model_ball_area_2d(1.0, r)    # Sphere K = +1
    v_flat = model_ball_area_2d(0.0, r)   # Euclidean K = 0
    v_hyp = model_ball_area_2d(-1.0, r)   # Hyperbolic K = -1

    # Compare a variable-curvature surface with Ric_g >= 1 (e.g., K(t) = 1 + 0.45 * sin^2(t)):
    # Jacobi equation J''(t) + K(t) J(t) = 0, J(0) = 0, J'(0) = 1
    dt = r[1] - r[0]
    t_grid = np.arange(0.0, np.pi + dt, dt)
    J = np.zeros_like(t_grid)
    Jp = np.ones_like(t_grid)
    for i in range(len(t_grid) - 1):
        Kt = 1.0 + 0.55 * (np.sin(t_grid[i]) ** 2)
        Jpp = -Kt * J[i]
        Jp[i + 1] = Jp[i] + Jpp * dt
        J[i + 1] = J[i] + Jp[i + 1] * dt
    J = np.maximum(J, 0.0)
    area_var = 2.0 * np.pi * np.cumsum(J) * dt
    # Interpolate onto r
    area_var_r = np.interp(r, t_grid, area_var)
    bg_ratio = area_var_r / v_pos

    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 2, figsize=(12.2, 4.6))

    # Panel 1: Model Space Geodesic Disk Areas Vol_K(B_K(r)) for K = -1, 0, +1
    ax[0].plot(r, v_hyp, "-", color="#7570b3", lw=2.3, label=r"Hyperbolic ($K = -1$): $2\pi(\cosh r - 1)$")
    ax[0].plot(r, v_flat, "--", color="#111111", lw=2.0, label=r"Euclidean ($K = 0$): $\pi r^2$")
    ax[0].plot(r, v_pos, "-", color="#1b9e77", lw=2.3, label=r"Spherical ($K = +1$): $2\pi(1 - \cos r)$")
    ax[0].plot(r, area_var_r, "-.", color="#d95f02", lw=2.2, label=r"Variable $K_g \geq 1$ ($\operatorname{Area}_g(B(x,r))$)")
    ax[0].axvline(np.pi / 2.0, color="#e7298a", ls=":", lw=1.8, label=r"Hemisphere Radius $r = \pi/2$ ($\operatorname{Area}=2\pi$)")
    ax[0].set(title="1. Model-Space Geodesic Ball Area Comparison",
              xlabel="Geodesic Radius $r$", ylabel="Disk Area $\operatorname{Vol}(B(x, r))$", ylim=(0, 22))
    ax[0].grid(alpha=0.3); ax[0].legend(loc="upper left", fontsize=7.8)

    # Panel 2: Monotone Non-Increasing Bishop-Gromov Ratio Vol_g(B(x,r)) / Vol_K(B_K(r))
    ax[1].plot(r, bg_ratio, "-", color="#d95f02", lw=2.4,
               label=r"Bishop–Gromov Ratio $\frac{\operatorname{Vol}_g(B(x, r))}{\operatorname{Vol}_{K=1}(B_{K=1}(r))}$")
    ax[1].axhline(1.0, color="#1b9e77", ls="--", lw=2.0, label=r"Small-Ball Asymptotic Limit $1.0$")
    ax[1].fill_between(r, bg_ratio, 1.0, color="#d95f02", alpha=0.14, label="Monotone Curvature Deficit")
    ax[1].set(title="2. Bishop–Gromov Monotone Volume Ratio ($r \\in (0, \\pi]$)",
              xlabel="Geodesic Radius $r$", ylabel="Normalized Volume Ratio", ylim=(0.55, 1.06))
    ax[1].grid(alpha=0.3); ax[1].legend(loc="lower left", fontsize=8)

    fig.tight_layout()
    fig.savefig("visualizations/bishop_gromov_comparison.png")
    plt.close(fig)

    out = {
        "ratio_at_r_005": round(float(bg_ratio[0]), 6),
        "ratio_at_r_pi_half": round(float(np.interp(np.pi / 2.0, r, bg_ratio)), 6),
        "ratio_at_r_pi": round(float(bg_ratio[-1]), 6),
        "monotone_nonincreasing": bool(np.all(np.diff(bg_ratio) <= 1e-6)),
    }
    os.makedirs("results", exist_ok=True)
    with open("results/bishop_gromov_comparison.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))

if __name__ == "__main__":
    run_bishop_gromov_analysis()
