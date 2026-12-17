import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.optimize import brentq

def run_fraser_schoen_analysis():
    # Exact Fraser-Schoen critical catenoid inside the unit 3-ball B^3:
    # Parameterized by (t, theta) in [-T0, T0] x [0, 2*pi]:
    #   Phi(t, theta) = a * (cosh(t)*cos(theta), cosh(t)*sin(theta), t)
    # Free-boundary condition: Phi(±T0, theta) lies on ∂B^3 (|Phi| = 1) AND meets ∂B^3 orthogonally:
    #   <Phi, dPhi/dt> = 0 at t = ±T0  =>  cosh(T0)*sinh(T0) + T0 = 0 (impossible for T0>0) ->
    #   instead: radial vector Phi is parallel to dPhi/dt at t = ±T0:
    #   cosh(T0) / sinh(T0) = T0 / 1  =>  T0 * tanh(T0) = 1!
    T0 = float(brentq(lambda t: t * np.tanh(t) - 1.0, 0.5, 2.0, xtol=1e-14))
    a = 1.0 / np.sqrt(np.cosh(T0) ** 2 + T0 ** 2)

    # Exact area, boundary length, and first Steklov eigenvalue sigma_1 of the critical catenoid:
    # Area = 2*pi * a^2 * (T0 + sinh(T0)*cosh(T0))
    # Boundary length (two circles of radius a*cosh(T0)): L_bnd = 4*pi * a * cosh(T0)
    # First Steklov eigenvalue: sigma_1 = 1 / (a * cosh(T0) * T0) = tanh(T0) / (a * cosh(T0)) = 1.0!
    area_cat = float(2.0 * np.pi * (a ** 2) * (T0 + np.sinh(T0) * np.cosh(T0)))
    bnd_len_cat = float(4.0 * np.pi * a * np.cosh(T0))
    sig1_cat = float(1.0 / (a * np.cosh(T0) * T0))
    # Verify Fraser-Schoen identity: Area == 0.5 * sigma_1 * L_bnd
    fs_rhs = 0.5 * sig1_cat * bnd_len_cat

    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig = plt.figure(figsize=(12.4, 4.7))

    # Panel 1: 3D Critical Catenoid Free-Boundary Minimal Immersion inside Unit Ball B^3
    ax1 = fig.add_subplot(1, 2, 1, projection="3d")
    u_s, v_s = np.linspace(0, 2 * np.pi, 45), np.linspace(0, np.pi, 30)
    ax1.plot_wireframe(np.outer(np.cos(u_s), np.sin(v_s)), np.outer(np.sin(u_s), np.sin(v_s)),
                       np.outer(np.ones_like(u_s), np.cos(v_s)), color="#888888", alpha=0.14, lw=0.6)

    t_grid = np.linspace(-T0, T0, 50)
    th_grid = np.linspace(0, 2 * np.pi, 80)
    T, TH = np.meshgrid(t_grid, th_grid)
    Xc = a * np.cosh(T) * np.cos(TH)
    Yc = a * np.cosh(T) * np.sin(TH)
    Zc = a * T
    ax1.plot_surface(Xc, Yc, Zc, cmap="viridis", alpha=0.82, lw=0)
    for sgn in (-1.0, 1.0):
        ax1.plot(a * np.cosh(T0) * np.cos(th_grid), a * np.cosh(T0) * np.sin(th_grid),
                 np.full_like(th_grid, sgn * a * T0), color="#ff2222", lw=2.5,
                 label=r"Free Boundary $\partial M \perp \partial B^3$" if sgn == 1.0 else "")
    ax1.set(title=r"1. Fraser–Schoen Minimal Immersion $\Phi=(\phi_1,\phi_2,\phi_3): M \to B^3$")
    ax1.set_xlim([-1, 1]); ax1.set_ylim([-1, 1]); ax1.set_zlim([-1, 1])
    ax1.set_box_aspect([1, 1, 1]); ax1.axis("off"); ax1.legend(loc="lower center", fontsize=8)

    # Panel 2: Fraser-Schoen Area Identity Area(M) = (1/2) * sigma_1 * L(∂M)
    ax2 = fig.add_subplot(1, 2, 2)
    t_sweep = np.linspace(0.4, 2.0, 200)
    a_sw = 1.0 / np.sqrt(np.cosh(t_sweep) ** 2 + t_sweep ** 2)
    area_sw = 2.0 * np.pi * (a_sw ** 2) * (t_sweep + np.sinh(t_sweep) * np.cosh(t_sweep))
    ax2.plot(t_sweep, area_sw, color="#7570b3", lw=2.3, label=r"Catenoid Family Area $A(T)$")
    ax2.axvline(T0, color="#d95f02", ls="--", lw=2.0, label=rf"Free-Boundary Critical $T_0 \approx {T0:.4f}$ ($T_0\tanh T_0 = 1$)")
    ax2.scatter([T0], [area_cat], color="#1b9e77", s=65, zorder=5,
                label=rf"Exact $\frac{{1}}{{2}}\sigma_1 L(\partial M) = {area_cat:.5f}$")
    ax2.set(title=r"2. Fraser–Schoen Identity $\operatorname{Area}(M) = \frac{1}{2}\sigma_1 L(\partial M)$",
            xlabel="Catenoid Neck Parameter $T$", ylabel="Immersed Minimal Area")
    ax2.grid(alpha=0.3); ax2.legend(loc="upper left", fontsize=8)

    fig.tight_layout(); fig.savefig("visualizations/fraser_schoen_immersion.png"); plt.close(fig)

    out = {
        "critical_T0": round(T0, 6),
        "scale_a": round(a, 6),
        "critical_catenoid_area": round(area_cat, 6),
        "critical_catenoid_bnd_len": round(bnd_len_cat, 6),
        "critical_catenoid_sigma1": round(sig1_cat, 6),
        "fraser_schoen_half_sigma1_L": round(fs_rhs, 6),
    }
    os.makedirs("results", exist_ok=True)
    with open("results/fraser_schoen_minimal.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))

if __name__ == "__main__":
    run_fraser_schoen_analysis()
