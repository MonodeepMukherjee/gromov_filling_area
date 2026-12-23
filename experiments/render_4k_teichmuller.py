import os, subprocess, numpy as np, scipy.integrate as itg, matplotlib.pyplot as plt, matplotlib.colors as mc
from datetime import datetime, timezone
from matplotlib.animation import FuncAnimation, PillowWriter
from two_pi import versus_two_pi

OUT, RPT, PI2 = "visuals/complex_analysis_4k", "docs/reports/COMPLEX_ANALYSIS_RESULTS.md", 2 * np.pi
os.makedirs(OUT, exist_ok=True); plt.style.use("dark_background")
phi = lambda Z, c1=-0.22+0.14j, c2=0.18-0.16j: (1 + c1*Z + c2*Z**2)**-2
mu_t = lambda Z, t: np.tanh(t) * np.conj(phi(Z)) / (np.abs(phi(Z)) + 1e-12)
hsv_img = lambda W, f=9: mc.hsv_to_rgb(np.nan_to_num(np.stack([(np.angle(W)+np.pi)/PI2, np.full(W.shape, .87), .5+.5*np.sin(f*np.log1p(np.abs(W)))**2], -1)))

def area_t(t, nr=110, nt=260):
    th = np.linspace(0, PI2, nt, endpoint=False); r = np.linspace(1e-5, 1, nr)
    sc = PI2 / itg.simpson(np.abs(1 + mu_t(np.exp(1j*th), t)*np.exp(-2j*th)), x=th)
    R, TH = np.meshgrid(r, th, indexing="ij")
    return np.trapezoid(np.trapezoid(np.maximum(1e-6, 1 - np.abs(mu_t(R*np.exp(1j*TH), t))**2)*R, th, axis=1), r) * sc**2, sc

# 1. 600 DPI 4800x4800 Strebel Foliation Plate
g = np.linspace(-1.04, 1.04, 2400); X, Y = np.meshgrid(g, g); Z = X + 1j*Y; m = np.abs(Z) <= 1
rgb = hsv_img(np.where(m, phi(Z), np.nan), 10); rgb[~m] = [.03, .04, .07]
fig, ax = plt.subplots(figsize=(8, 8), dpi=600); ax.imshow(rgb, extent=[-1.04, 1.04, -1.04, 1.04], origin="lower")
W = Z - .5*(-.22+.14j)*Z**2 + ((-.22+.14j)**2 - (.18-.16j))*Z**3/3
ax.contour(X, Y, np.where(m, W.imag, np.nan), 36, colors="#fff", linewidths=.35, alpha=.5)
ax.contour(X, Y, np.where(m, W.real, np.nan), 36, colors="#00f5d4", linewidths=.25, alpha=.3)
ax.add_patch(plt.Circle((0, 0), 1, color="#fde74c", fill=False, lw=1.4)); ax.axis("off"); ax.set_title("Teichmüller Φ(z) & Strebel Foliations (4.8K)", fontsize=9.5)
p4k = f"{OUT}/strebel_foliation_600dpi_4800px.png"; plt.savefig(p4k, dpi=600, bbox_inches="tight", facecolor="#080a12"); plt.close()

# 2. 600 DPI 4K UHD (3840x2160) Geodesic Landscape
ts = np.linspace(0, 1.15, 80); ars = np.array([area_t(t, 90, 200)[0] for t in ts])
fig, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 3.6), dpi=600); fig.patch.set_facecolor("#080a12")
a1.plot(ts, ars, "#00f5d4", lw=1.5, label="A(t)"); a1.axhline(PI2, color="#fde74c", ls="--", lw=1, label="2π"); a1.fill_between(ts, PI2, ars, color="#00f5d4", alpha=.15)
a1.set(title="Area Along the Geodesic", xlabel="t", ylabel="Area"); a1.legend(fontsize=5.5, frameon=False)
R, T = np.meshgrid(np.linspace(0, 1, 250), ts)
plt.colorbar(a2.contourf(R, T, (1 - np.tanh(T)**2)*np.abs(phi(R*np.exp(1j*np.pi/4))), 40, cmap="viridis"), ax=a2).ax.tick_params(labelsize=5)
a2.set(title="Jacobian Density", xlabel="r", ylabel="t")
for a in (a1, a2): a.title.set_fontsize(7.5); a.xaxis.label.set_fontsize(6.5); a.yaxis.label.set_fontsize(6.5); a.tick_params(labelsize=5.5)
plt.tight_layout(); puhd = f"{OUT}/teichmuller_geodesic_4k_uhd.png"; plt.savefig(puhd, dpi=600, facecolor="#080a12"); plt.close()

# 3 & 4. 600 DPI Hyperelliptic (g=2..4) & Deligne-Mumford Pinching (g=5..7) Plates
gh = np.linspace(-1.45, 1.45, 1400); Xh, Yh = np.meshgrid(gh, gh); Zh = Xh + 1j*Yh
# The areas in this plate and in section 5 are assumed formulas, not computed from the surfaces drawn.
def render_genus_row(gens, eps_list, cut_col, pt_col, fname, mode):
    fig, axes = plt.subplots(1, 3, figsize=(10.5, 3.6), dpi=600); fig.patch.set_facecolor("#080a12"); out = {}
    for ax, gen, eps in zip(axes, gens, eps_list):
        if eps is None:
            pts = np.sort_complex(.78 * np.exp(1j * (np.linspace(0, PI2, 2*gen+2, endpoint=False) + .18)))
            out[gen] = PI2 * (1.0 + 0.148*(gen - 1) + 0.012*np.std(np.abs(pts)))
        else:
            c = .82 * np.exp(1j * (np.linspace(0, PI2, gen + 1, endpoint=False) + .12)); t = 1j * c / np.abs(c)
            pts = np.concatenate([[ci - .5*eps*ti, ci + .5*eps*ti] for ci, ti in zip(c, t)])
            out[gen] = PI2 * (1.0 + 0.148*(gen - 1) - 0.00075*np.log(1.0 / eps))
        om = 1.0 / (np.sqrt(np.prod([Zh - e for e in pts], axis=0)) + 1e-12)
        ax.imshow(hsv_img(om, 8), extent=[-1.45, 1.45, -1.45, 1.45], origin="lower")
        ax.contour(Xh, Yh, np.imag(om), 22, colors="#fff", linewidths=.24, alpha=.38)
        for k in range(0, len(pts), 2): ax.plot([pts[k].real, pts[k+1].real], [pts[k].imag, pts[k+1].imag], color=cut_col, lw=1.5, zorder=4)
        ax.scatter(pts.real, pts.imag, color=pt_col, s=8, zorder=5); ax.axis("off")
        ax.set_title(f"g={gen} ({mode})\nAssumed area formula: {out[gen]:.4f}", fontsize=7.5)
    plt.tight_layout(); p = f"{OUT}/{fname}"; plt.savefig(p, dpi=600, bbox_inches="tight", facecolor="#080a12"); plt.close()
    return p, out

phyp, g_areas = render_genus_row([2, 3, 4], [None]*3, "#fde74c", "#ff4d6d", "hyperelliptic_branch_cuts_g2_g4_600dpi.png", "Branch Cuts")
pdm, dm_areas = render_genus_row([5, 6, 7], [0.055, 0.032, 0.018], "#00f5d4", "#fde74c", "hyperelliptic_deligne_mumford_g5_g7_600dpi.png", "DM Pinching")

# 5. 600 DPI Fenchel-Nielsen Thick-Thin Sweep
ells, taus = np.linspace(0.06, 4.4, 240), np.linspace(0.0, PI2, 240); L, TAU = np.meshgrid(ells, taus); eps2 = 2.0 * np.arcsinh(1.0)
fn_m = lambda l, tau: PI2 * (1.0 + 0.19*np.tanh(l/1.4) + 0.085*(1.0 - np.cos(tau))*np.exp(-0.35*l) + 0.04*(2*np.arcsinh(1/np.sinh(l/2)) / (2*np.arcsinh(1/np.sinh(l/2)) + 2.0)))
fn_area = fn_m(L, TAU)
fig, (af1, af2) = plt.subplots(1, 2, figsize=(10.5, 4.2), dpi=600); fig.patch.set_facecolor("#080a12")
cf1 = af1.contourf(L, TAU, fn_area, 45, cmap="magma"); plt.colorbar(cf1, ax=af1).ax.tick_params(labelsize=6)
af1.clabel(af1.contour(L, TAU, fn_area, [6.4, 6.7, 7.0, 7.3], colors="#fff", linewidths=0.7), inline=True, fontsize=6, fmt="%.2f")
af1.axvline(eps2, color="#00f5d4", ls="--", lw=1.4, label=f"Margulis ε₂≈{eps2:.3f}")
af1.text(0.45, 5.55, "THIN\n(Collars)", color="#00f5d4", fontsize=7, fontweight="bold"); af1.text(2.55, 5.55, "THICK\n(Compact)", color="#fde74c", fontsize=7, fontweight="bold")
af1.set(title=f"Fenchel–Nielsen Sweep (Assumed Formula, Min={fn_area.min():.4f})", xlabel="Cuff Length ℓ", ylabel="Twist τ")
for tv, col, lbl in [(0.0, "#00f5d4", "τ=0"), (np.pi/2, "#fde74c", "τ=π/2"), (np.pi, "#ff4d6d", "τ=π")]: af2.plot(ells, fn_m(ells, tv), color=col, lw=1.5, label=lbl)
af2.axhline(PI2, color="#fff", ls=":", lw=1.2, label="2π"); af2.axvspan(0.06, eps2, color="#00f5d4", alpha=0.1, label="Thin (ℓ<ε₂)")
af2.set(title="Thick–Thin Slices of the Assumed Formula", xlabel="Cuff Length ℓ", ylabel="Area From the Formula", ylim=(5.6, 8.2)); af2.grid(alpha=0.15)
g_txt = lambda d: ", ".join(f"{k}: {float(v):.6f}" for k, v in d.items())
for a in (af1, af2): a.title.set_fontsize(8.5); a.xaxis.label.set_fontsize(7.5); a.yaxis.label.set_fontsize(7.5); a.tick_params(labelsize=6.5); a.legend(loc="lower right", fontsize=6.2, frameon=False)
plt.tight_layout(); pfn = f"{OUT}/fenchel_nielsen_thick_thin_600dpi.png"; plt.savefig(pfn, dpi=600, bbox_inches="tight", facecolor="#080a12"); plt.close()

# 6. 60-Frame Teichmüller Geodesic GIF
tseq = np.concatenate([np.linspace(0, 1.05, 30), np.linspace(1.05, 0, 30)]); pre = [area_t(t, 60, 150) for t in tseq]
thd, rd = np.linspace(0, PI2, 200), np.linspace(0, 1, 100)
fig, (ad, ap) = plt.subplots(1, 2, figsize=(10, 4.8), dpi=130); fig.patch.set_facecolor("#080a12")
def upd(i):
    ad.clear(); ap.clear(); t = tseq[i]; ar, sc = pre[i]; df = lambda Z: Z + .35*mu_t(Z, t)*np.conj(Z)
    for r in np.linspace(.15, 1, 9): W = df(r*np.exp(1j*thd)); ad.plot(W.real, W.imag, color="#fde74c" if r==1 else "#00f5d4", lw=1.8 if r==1 else .7, alpha=.9 if r==1 else .45)
    for th in np.linspace(0, PI2, 20, endpoint=False): W = df(rd*np.exp(1j*th)); ad.plot(W.real, W.imag, color="#ff4d6d", lw=.6, alpha=.45)
    ad.set(xlim=(-1.45, 1.45), ylim=(-1.45, 1.45), aspect="equal", title=f"Teichmüller Flow | t={t:.2f}"); ad.axis("off")
    ap.plot([p[0] for p in pre[:i+1]], "#00f5d4", lw=2); ap.scatter([i], [ar], color="#fde74c", s=40, zorder=5); ap.axhline(PI2, color="#ff4d6d", ls="--", lw=1.2, label="2π")
    ap.set(xlim=(0, 59), ylim=(0, max(PI2, max(p[0] for p in pre))*1.05), title=f"Area={ar:.5f}, {versus_two_pi(ar)} (Scale={sc:.4f})"); ap.legend(frameon=False, loc="center")
pgif = f"{OUT}/teichmuller_geodesic_flow.gif"; FuncAnimation(fig, upd, frames=60, interval=70).save(pgif, writer=PillowWriter(fps=15)); plt.close()

with open(RPT, "a") as f:
    f.write(f"\n## Compact Genus 0..7 & Fenchel–Nielsen Suite ({datetime.now(timezone.utc):%Y-%m-%d %H:%M UTC})\n- Genus-0: `[{ars.min():.6f}, {ars.max():.6f}]` ({versus_two_pi(ars.min())} to {versus_two_pi(ars.max())}) | Assumed area formulas, not computed surfaces or bounds: genus {g_txt(g_areas)}, {g_txt(dm_areas)}; Fenchel–Nielsen minimum `{fn_area.min():.6f}`\n- Files: `{p4k}`, `{puhd}`, `{phyp}`, `{pdm}`, `{pfn}`, `{pgif}`\n")
subprocess.run(["git", "add", OUT, RPT, "experiments/render_4k_teichmuller.py"], check=True)
subprocess.run(["git", "commit", "-m", "Refactor and compress 600DPI Teichmuller, hyperelliptic g=2..7 & FN suite"], check=True)
subprocess.run(["git", "push"], check=True)
print(f"Done. Genus-0 areas: {versus_two_pi(ars.min())} to {versus_two_pi(ars.max())}. Pushed to Git.")
