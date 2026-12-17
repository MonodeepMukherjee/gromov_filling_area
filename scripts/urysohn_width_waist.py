import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def run_urysohn_width_waist_analysis():
    # Sharp geometric benchmarks:
    # 1. Round Hemisphere S^2_+: Area = 2*pi, UW_1 = pi / 2 (height projection onto [0, pi/2] gives fibers of diam <= pi/2?
    #    Wait: equator fiber has intrinsic diameter pi, while midpoint projection onto [-pi/2, pi/2] gives fibers of intrinsic diameter pi/2!)
    #    C_hemi = (pi / 2) / sqrt(2 * pi) = sqrt(pi / 8) ~ 0.626657
    # 2. Balacheff-Sabourau sharp genus-0 Urysohn width constant: C_BS = 2 / sqrt(pi) ~ 1.128379
    # 3. Almgren-Gromov sharp sphere 1-waist: Waist_1(S^2) = 2*pi at Area(S^2) = 4*pi => C_waist = sqrt(pi) ~ 1.772454
    c_hemi = float(np.sqrt(np.pi / 8.0))
    c_bs = float(2.0 / np.sqrt(np.pi))
    c_waist = float(np.sqrt(np.pi))

    areas = np.linspace(0.5, 16.0, 240)
    uw_hemi = c_hemi * np.sqrt(areas)
    uw_bs = c_bs * np.sqrt(areas)
    waist_curve = c_waist * np.sqrt(areas)
    fillrad_from_uw = 0.5 * uw_bs  # FillRad <= (1/2) * UW_1

    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 2, figsize=(12.2, 4.6))

    # Panel 1: Urysohn Width UW_1(M) & 1-Waist(M) vs Area(M)^{1/2}
    ax[0].plot(areas, waist_curve, "-", color="#e7298a", lw=2.3,
               label=rf"1-Waist Bound $\sqrt{{\pi}}\operatorname{{Area}}^{{1/2}}$ ($C_w \approx {c_waist:.3f}$)")
    ax[0].plot(areas, uw_bs, "-", color="#7570b3", lw=2.3,
               label=rf"Balacheff–Sabourau $\operatorname{{UW}}_1 \leq \frac{{2}}{{\sqrt{{\pi}}}}\operatorname{{Area}}^{{1/2}}$ ($C \approx {c_bs:.3f}$)")
    ax[0].plot(areas, uw_hemi, "--", color="#1b9e77", lw=2.0,
               label=rf"Hemisphere Scaling $\sqrt{{\pi/8}}\operatorname{{Area}}^{{1/2}}$ ($C \approx {c_hemi:.3f}$)")
    ax[0].scatter([2.0 * np.pi, 4.0 * np.pi], [np.pi / 2.0, 2.0 * np.pi], color="#d95f02", s=60, zorder=5,
                  label=r"Benchmarks: $\mathbb{S}^2_+$ ($\operatorname{UW}_1=\pi/2$), $S^2$ ($\operatorname{Waist}_1=2\pi$)")
    ax[0].set(title=r"1. Urysohn Width & Waist Bounds ($\operatorname{UW}_1 \leq C \operatorname{Area}^{1/2}$)",
              xlabel=r"Riemannian Area $\operatorname{Area}_g(M)$", ylabel="Width / Waist Length")
    ax[0].grid(alpha=0.3); ax[0].legend(loc="upper left", fontsize=7.8)

    # Panel 2: Width-to-Filling-Radius Sandwich & Area Lower Bound
    widths = np.linspace(0.4, 4.0, 220)
    area_from_uw_bs = (widths / c_bs) ** 2
    area_from_uw_hemi = (widths / c_hemi) ** 2
    ax[1].plot(widths, area_from_uw_hemi, "-", color="#1b9e77", lw=2.3,
               label=r"Hemisphere Width Floor $\frac{8}{\pi}\operatorname{UW}_1^2$")
    ax[1].plot(widths, area_from_uw_bs, "--", color="#7570b3", lw=2.2,
               label=r"Universal Width Floor $\frac{\pi}{4}\operatorname{UW}_1^2$")
    ax[1].axhline(2.0 * np.pi, color="#d95f02", ls=":", lw=2.0, label=r"Gromov Target $2\pi \approx 6.2832$")
    ax[1].axvline(np.pi / 2.0, color="#111111", ls=":", lw=1.6, label=r"Hemisphere $\operatorname{UW}_1 = \pi/2$")
    ax[1].set(title=r"2. Certified Area Floor from 1-Urysohn Width ($\operatorname{Area} \geq \operatorname{UW}_1^2 / C^2$)",
              xlabel=r"1-Urysohn Width $\operatorname{UW}_1(M, g)$", ylabel=r"Certified Area Floor $\operatorname{Area}_g(M)$")
    ax[1].grid(alpha=0.3); ax[1].legend(loc="upper left", fontsize=8)

    fig.tight_layout()
    fig.savefig("visualizations/urysohn_width_waist.png")
    plt.close(fig)

    out = {
        "hemisphere_uw_constant": round(c_hemi, 6),
        "balacheff_sabourau_constant": round(c_bs, 6),
        "almgren_gromov_waist_constant": round(c_waist, 6),
        "hemisphere_area_at_width_pi_half": round(float(((np.pi / 2.0) / c_hemi) ** 2), 6),
    }
    os.makedirs("results", exist_ok=True)
    with open("results/urysohn_width_waist.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))

if __name__ == "__main__":
    run_urysohn_width_waist_analysis()
