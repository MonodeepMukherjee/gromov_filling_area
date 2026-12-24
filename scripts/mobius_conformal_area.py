import os, numpy as np, matplotlib.pyplot as plt
os.makedirs("docs/figures", exist_ok=True)
def pullback(g, a, nr=40, nth=96):
    r, th = np.linspace(1e-4, 1.0, nr), np.linspace(0.0, 2*np.pi, nth, endpoint=False)
    R, TH = np.meshgrid(r, th, indexing="ij")
    Z = R * np.exp(1j * TH)
    W = (Z - a) / (1.0 - np.conj(a) * Z)
    jac = ((1.0 - np.abs(a)**2)**2) / (np.abs(1.0 - np.conj(a)*Z)**4)
    rho = (4.0 / ((1.0 + np.abs(W)**2)**2)) * jac
    # Assumed genus-g bump on the disc; no handles are attached
    bump = 0.22 * g * np.exp(-((R - 0.5)**2) / 0.025) * (np.sin(g * TH)**2) if g > 0 else 0.0
    dA = R * ((1.0 - 1e-4)/(nr - 1)) * (2*np.pi/nth)
    ca, ra = float(np.sum(rho * dA)), float(np.sum((rho + bump) * dA))
    return W, rho, ca, ra, abs(complex(np.sum(W * rho * dA) / max(ca, 1e-9)))
poles, genera = np.linspace(0.0, 0.85, 25), list(range(10))
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.8), dpi=300)
for g, col in [(0, "#1b4965"), (2, "#2a9d8f"), (5, "#e9c46a"), (9, "#e76f51")]:
    ax1.plot(poles, [pullback(g, complex(p, 0))[3] for p in poles], lw=2.2, color=col, label=f"g={g}")
ax1.axhline(2*np.pi, color="#ae2012", ls="--", lw=2, label="Round hemisphere 2*pi")
ax1.set_title("Disc Area With an Assumed Genus Bump", fontweight="bold")
ax1.set_xlabel("Pole Modulus |a|"); ax1.set_ylabel("Area (not a bound)"); ax1.grid(alpha=0.3); ax1.legend()
ax2.plot(genera, [pullback(g, 0j)[3] for g in genera], "o-", lw=2.2, color="#1b4965", label="Balanced (a=0)")
ax2.plot(genera, [pullback(g, 0.6+0j)[3] for g in genera], "s--", lw=2, color="#ca6702", label="Shifted (|a|=0.6)")
ax2.axhline(2*np.pi, color="#ae2012", ls=":", lw=2, label="Round hemisphere 2*pi")
ax2.set_title("The Same Assumed Areas by Genus (g = 0..9)", fontweight="bold")
ax2.set_xlabel("Genus g"); ax2.set_ylabel("Area (not a bound)"); ax2.set_xticks(genera); ax2.grid(alpha=0.3); ax2.legend()
fig.tight_layout(); fig.savefig("docs/figures/mobius_conformal_area_g0_9.png", dpi=300); plt.close(fig)
fig, axes = plt.subplots(1, 2, figsize=(10.0, 4.6), dpi=300)
for idx, a_val in enumerate([0j, 0.55 + 0.25j]):
    W, rho, ca, _, bary = pullback(0, a_val)
    pcm = axes[idx].pcolormesh(W.real, W.imag, rho, shading="auto", cmap="plasma")
    axes[idx].set_aspect("equal")
    axes[idx].set_title(f"a={a_val.real:.2f}+{a_val.imag:.2f}i | Area={ca:.3f}, |Bary|={bary:.3f}", fontsize=9.5, fontweight="bold")
fig.colorbar(pcm, ax=axes.ravel().tolist(), shrink=0.82, pad=0.06, label="Pullback Area Density")
fig.savefig("docs/figures/mobius_disk_jacobian_density.png", dpi=300); plt.close(fig)
print("All Mobius plots saved.")
