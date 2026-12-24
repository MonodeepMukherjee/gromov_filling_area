import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def run_santalo_analysis():
    # Hemisphere minimizing chord transit time: for entry s and inward angle theta in (-pi/2, pi/2),
    # spherical trigonometry gives chord length tau_hemi(theta) = 2 * arctan(cos(theta)) -> wait:
    # on unit hemisphere x^2+y^2+z^2=1, z>=0, a great circle entering equator at angle theta to normal
    # has half-length pi/2, so total chord length is identically pi for ALL theta in (-pi/2, pi/2)!
    # Santalo integral: int_0^{2*pi} ds int_{-pi/2}^{pi/2} pi * cos(theta) dtheta = 2*pi * (pi * 2) = 4*pi^2 = 2*pi * (2*pi).
    thetas = np.linspace(-np.pi/2 + 1e-4, np.pi/2 - 1e-4, 400)
    dth = thetas[1] - thetas[0]
    tau_hemi = np.full_like(thetas, np.pi)
    santalo_hemi = float(2.0 * np.pi * np.sum(tau_hemi * np.cos(thetas)) * dth)
    area_hemi = santalo_hemi / (2.0 * np.pi)

    # Assumed chord lengths, not computed from surfaces. The detour below is >= 0 by choice, so the area
    # from it is >= 2*pi by construction and says nothing about genus g >= 2. The hoped-for picture:
    # Minimizing chords cannot create boundary shortcuts: tau(s, theta) >= d_{S^1}(s, s_exit(s, theta)).
    # On hemisphere s_exit - s = pi; if handles perturb exit angle s_exit = pi + delta(theta) with |delta| <= 0.35*cos(theta),
    # then tau_min(theta) >= pi - |delta(theta)| while handle detours lengthen off-center chords.
    results = []
    for amp in (0.0, 0.15, 0.30, 0.45):
        # Assumed detour
        detour = amp * (np.sin(2.0 * thetas) ** 2)
        tau_g2 = np.pi + detour
        flux = float(2.0 * np.pi * np.sum(tau_g2 * np.cos(thetas)) * dth)
        area_lb = flux / (2.0 * np.pi)
        results.append({
            "handle_detour_amp": amp,
            "santalo_flux": round(flux, 5),
            "area_from_assumed_detour": round(area_lb, 5),
            "two_pi": round(2.0 * np.pi, 5),
            "excess_over_2pi": round(area_lb - 2.0 * np.pi, 5),
        })

    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 2, figsize=(11.5, 4.4))
    for r in results:
        amp = r["handle_detour_amp"]
        tau = np.pi + amp * (np.sin(2.0 * thetas) ** 2)
        ax[0].plot(thetas, tau * np.cos(thetas), lw=2, label=f"Detour amp={amp} (area {r['area_from_assumed_detour']})")
    ax[0].set(title=r"Santaló Integrand $\tau\cos\theta$ for Assumed Chord Lengths",
              xlabel=r"Inward Angle $\theta \in (-\pi/2, \pi/2)$", ylabel=r"$\tau(\theta)\cos\theta$")
    ax[0].grid(alpha=0.3); ax[0].legend()

    amps = [r["handle_detour_amp"] for r in results]
    lbs = [r["area_from_assumed_detour"] for r in results]
    ax[1].plot(amps, lbs, "o-", color="#d95f02", lw=2.2, label=r"Area for Assumed $\tau = \pi + a\,\sin^2 2\theta$")
    ax[1].axhline(2.0 * np.pi, color="#1b9e77", ls="--", lw=2, label=r"Round Hemisphere $2\pi$")
    ax[1].set(title="Area From the Assumed Detour (Not a Bound)",
              xlabel="Assumed Detour Amplitude $a$", ylabel="Area From the Formula")
    ax[1].grid(alpha=0.3); ax[1].legend()
    fig.tight_layout(); fig.savefig("visualizations/attack2_santalo_flux.png"); plt.close(fig)

    os.makedirs("results", exist_ok=True)
    with open("results/attack2_santalo.json", "w") as f: json.dump(results, f, indent=2)
    print(json.dumps(results, indent=2))

if __name__ == "__main__":
    run_santalo_analysis()
