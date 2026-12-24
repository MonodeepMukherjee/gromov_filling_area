import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def run_urysohn_width_waist_analysis():
    # Sharp geometric benchmarks:
    # 1. Round hemisphere S^2_+: Area = 2*pi and width 2*pi/3 into finite trees
    #    (proved in GromovFillingArea/UrysohnSummary.lean), so C_hemi = (2*pi/3) / sqrt(2*pi) ~ 0.835543
    # 2. Balacheff-Sabourau genus-0 Urysohn width constant, as quoted (not checked here): C_BS = 2 / sqrt(pi) ~ 1.128379
    # 3. Round-sphere 1-waist: Waist_1(S^2) = 2*pi at Area(S^2) = 4*pi => C_waist = sqrt(pi) ~ 1.772454
    c_hemi = float((2.0 * np.pi / 3.0) / np.sqrt(2.0 * np.pi))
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
               label=rf"Round-Sphere 1-Waist $\sqrt{{\pi}}\operatorname{{Area}}^{{1/2}}$ ($C_w \approx {c_waist:.3f}$)")
    ax[0].plot(areas, uw_bs, "-", color="#7570b3", lw=2.3,
               label=rf"Balacheff–Sabourau $\operatorname{{UW}}_1 \leq \frac{{2}}{{\sqrt{{\pi}}}}\operatorname{{Area}}^{{1/2}}$ ($C \approx {c_bs:.3f}$)")
    ax[0].plot(areas, uw_hemi, "--", color="#1b9e77", lw=2.0,
               label=rf"Hemisphere Scaling $\frac{{\sqrt{{2\pi}}}}{{3}}\operatorname{{Area}}^{{1/2}}$ ($C \approx {c_hemi:.3f}$)")
    ax[0].scatter([2.0 * np.pi, 4.0 * np.pi], [2.0 * np.pi / 3.0, 2.0 * np.pi], color="#d95f02", s=60, zorder=5,
                  label=r"Benchmarks: $\mathbb{S}^2_+$ ($\operatorname{UW}_1=2\pi/3$), $S^2$ ($\operatorname{Waist}_1=2\pi$)")
    ax[0].set(title=r"1. Urysohn Width & Waist Scaling ($C \operatorname{Area}^{1/2}$)",
              xlabel=r"Riemannian Area $\operatorname{Area}_g(M)$", ylabel="Width / Waist Length")
    ax[0].grid(alpha=0.3); ax[0].legend(loc="upper left", fontsize=7.8)

    # Panel 2: Width-to-Filling-Radius Sandwich & Area Lower Bound
    widths = np.linspace(0.4, 4.0, 220)
    area_from_uw_bs = (widths / c_bs) ** 2
    area_from_uw_hemi = (widths / c_hemi) ** 2
    ax[1].plot(widths, area_from_uw_hemi, "-", color="#1b9e77", lw=2.3,
               label=r"Hemisphere Scaling $\frac{9}{2\pi}\operatorname{UW}_1^2$ (Not a Bound)")
    ax[1].plot(widths, area_from_uw_bs, "--", color="#7570b3", lw=2.2,
               label=r"Balacheff–Sabourau (Genus 0) $\frac{\pi}{4}\operatorname{UW}_1^2$")
    ax[1].axhline(2.0 * np.pi, color="#d95f02", ls=":", lw=2.0, label=r"Round Hemisphere $2\pi \approx 6.2832$")
    ax[1].axvline(2.0 * np.pi / 3.0, color="#111111", ls=":", lw=1.6, label=r"Hemisphere $\operatorname{UW}_1 = 2\pi/3$")
    ax[1].set(title=r"2. Area From 1-Urysohn Width ($\operatorname{UW}_1^2 / C^2$)",
              xlabel=r"1-Urysohn Width $\operatorname{UW}_1(M, g)$", ylabel=r"$\operatorname{UW}_1^2 / C^2$")
    ax[1].grid(alpha=0.3); ax[1].legend(loc="upper left", fontsize=8)

    fig.tight_layout()
    fig.savefig("visualizations/urysohn_width_waist.png")
    plt.close(fig)

    out = {
        "hemisphere_uw_constant": round(c_hemi, 6),
        "balacheff_sabourau_constant": round(c_bs, 6),
        "almgren_gromov_waist_constant": round(c_waist, 6),
        "hemisphere_area_at_width_two_pi_thirds": round(float(((2.0 * np.pi / 3.0) / c_hemi) ** 2), 6),
    }
    os.makedirs("results", exist_ok=True)
    with open("results/urysohn_width_waist.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))

if __name__ == "__main__":
    run_urysohn_width_waist_analysis()
