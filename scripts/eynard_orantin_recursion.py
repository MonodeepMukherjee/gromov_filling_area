import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import sympy as sp

def run_eynard_orantin_analysis():
    z0, z, pi = sp.symbols("z0 z pi", real=True)
    # Mirzakhani spectral curve x(z) = z^2, y(z) = sin(2*pi*z) / (2*pi)
    # Recursion kernel K(z0, z) = pi / (4 * z * (z0^2 - z^2) * sin(2*pi*z))
    K_expr = pi / (4 * z * (z0**2 - z**2) * sp.sin(2 * pi * z))
    K_even_check = sp.simplify(K_expr.subs(z, -z) - K_expr)
    assert K_even_check == 0, "Kernel parity check failed"

    # Extract exact rational polynomial coefficients c_{g, k} of V_{g, 1}(L_0) = sum_{k=0}^{3g-2} c_{g, k} pi^{6g-4-2k} L_0^{2k}
    L = sp.Symbol("L", positive=True)
    V11 = sp.Rational(1, 24) * (L**2 + 4 * pi**2)
    V21 = sp.Rational(1, 2211840) * (5 * L**8 + 464 * pi**2 * L**6 + 13344 * pi**4 * L**4
                                     + 129792 * pi**6 * L**2 + 334080 * pi**8)

    coeffs_g1 = {k: str(sp.Poly(V11, L).coeff_monomial(L**(2*k)) / pi**(2 - 2*k)) for k in range(2)}
    coeffs_g2 = {k: str(sp.Poly(V21, L).coeff_monomial(L**(2*k)) / pi**(8 - 2*k)) for k in range(5)}

    # Numerical visualization of K(z0, z) parity & pole structure + polynomial coefficient spectrum
    z_grid = np.linspace(-0.42, 0.42, 400)
    z_grid = z_grid[np.abs(z_grid) > 0.03]
    z0_val = 0.85
    K_vals = np.pi / (4.0 * z_grid * (z0_val**2 - z_grid**2) * np.sin(2.0 * np.pi * z_grid))

    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 2, figsize=(11.8, 4.5))

    ax[0].plot(z_grid, K_vals, color="#7570b3", lw=2.3, label=r"Kernel $K(z_0, z) = \frac{\pi}{4z(z_0^2 - z^2)\sin(2\pi z)}$")
    ax[0].axvline(0.0, color="#d95f02", ls="--", lw=1.8, label="Branch Point $z = 0$ ($\\sigma(z) = -z$)")
    ax[0].set(title="1. Eynard–Orantin Kernel Deck Symmetry $K(z_0, -z) = K(z_0, z)$",
              xlabel="Local Spectral Coordinate $z$", ylabel="Kernel Amplitude $K(z_0, z)$", ylim=(0, 35))
    ax[0].grid(alpha=0.3); ax[0].legend(loc="upper center", fontsize=8.5)

    # Normalized coefficient weights across degree k in [0, 3g-2]
    k1 = np.arange(2)
    c1 = np.array([4/24, 1/24])
    k2 = np.arange(5)
    c2 = np.array([334080, 129792, 13344, 464, 5]) / 2211840.0
    ax[1].semilogy(k1 / 1.0, c1, "o-", color="#1b9e77", lw=2.2, markersize=7, label=r"Genus 1 ($3g-2 = 1$)")
    ax[1].semilogy(k2 / 4.0, c2, "s--", color="#e7298a", lw=2.2, markersize=7, label=r"Genus 2 ($3g-2 = 4$)")
    ax[1].set(title="2. Normalized $\\psi$-Class Coefficient Spectrum $c_{g, k}$",
              xlabel="Normalized Degree $k / (3g - 2)$", ylabel="Exact Rational Coefficient $c_{g, k}$")
    ax[1].grid(alpha=0.3); ax[1].legend(loc="upper right")

    fig.tight_layout(); fig.savefig("visualizations/eynard_orantin_kernel.png"); plt.close(fig)

    out = {
        "kernel_involution_residual": int(K_even_check),
        "genus_1_coeffs_c_1_k": coeffs_g1,
        "genus_2_coeffs_c_2_k": coeffs_g2,
    }
    os.makedirs("results", exist_ok=True)
    with open("results/eynard_orantin_recursion.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))

if __name__ == "__main__":
    run_eynard_orantin_analysis()
