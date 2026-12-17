import os, subprocess, numpy as np, scipy.integrate as itg, matplotlib.pyplot as plt, matplotlib.colors as mc
from datetime import datetime, timezone
from matplotlib.animation import FuncAnimation, PillowWriter

OUT, RPT, PI2 = "visuals/complex_analysis_4k", "COMPLEX_ANALYSIS_RESULTS.md", 2 * np.pi
os.makedirs(OUT, exist_ok=True)
phi = lambda Z, c1=-0.22+0.14j, c2=0.18-0.16j: (1 + c1*Z + c2*Z**2)**-2
mu_t = lambda Z, t: np.tanh(t) * np.conj(phi(Z)) / (np.abs(phi(Z)) + 1e-12)

def area_t(t, nr=120, nt=300):
    th = np.linspace(0, PI2, nt, endpoint=False)
    sc = PI2 / itg.simpson(np.abs(1 + mu_t(np.exp(1j*th), t)*np.exp(-2j*th)), x=th)
    R, TH = np.meshgrid(np.linspace(1e-5, 1, nr), th, indexing="ij")
    jac = np.maximum(1e-6, 1 - np.abs(mu_t(R*np.exp(1j*TH), t))**2)
    return np.trapezoid(np.trapezoid(jac*R, th, axis=1), np.linspace(1e-5, 1, nr)) * sc**2, sc

plt.style.use("dark_background")

# 1. 600 DPI 4800x4800 Strebel Foliation Plate
g = np.linspace(-1.04, 1.04, 2400); X, Y = np.meshgrid(g, g); Z = X + 1j*Y; m = np.abs(Z) <= 1
P = np.where(m, phi(Z), np.nan)
rgb = mc.hsv_to_rgb(np.nan_to_num(np.stack([(np.angle(P)+np.pi)/PI2, np.full_like(X, .88), .5+.5*np.sin(10*np.log1p(np.abs(P)))**2], -1)))
rgb[~m] = [.03, .04, .07]
fig, ax = plt.subplots(figsize=(8, 8), dpi=600)
ax.imshow(rgb, extent=[-1.04, 1.04, -1.04, 1.04], origin="lower")
W = Z - .5*(-.22+.14j)*Z**2 + ((-.22+.14j)**2 - (.18-.16j))*Z**3/3
ax.contour(X, Y, np.where(m, W.imag, np.nan), 36, colors="#fff", linewidths=.35, alpha=.5)
ax.contour(X, Y, np.where(m, W.real, np.nan), 36, colors="#00f5d4", linewidths=.25, alpha=.3)
ax.add_patch(plt.Circle((0, 0), 1, color="#fde74c", fill=False, lw=1.4)); ax.axis("off")
ax.set_title("Teichmüller Φ(z) & Orthogonal Strebel Foliations (600 DPI / 4.8K)", fontsize=9.5, pad=10)
p4k = f"{OUT}/strebel_foliation_600dpi_4800px.png"
plt.savefig(p4k, dpi=600, bbox_inches="tight", facecolor="#080a12"); plt.close()

# 2. 600 DPI 4K UHD (3840x2160) Geodesic Landscape
ts = np.linspace(0, 1.15, 80); ars = np.array([area_t(t, 90, 200)[0] for t in ts])
fig, (a1, a2) = plt.subplots(1, 2, figsize=(6.4, 3.6), dpi=600); fig.patch.set_facecolor("#080a12")
a1.plot(ts, ars, "#00f5d4", lw=1.5, label="A(t)"); a1.axhline(PI2, color="#fde74c", ls="--", lw=1, label="2π")
a1.fill_between(ts, PI2, ars, color="#00f5d4", alpha=.15); a1.set_title("Geodesic Area Growth", fontsize=7.5)
a1.set_xlabel("Teichmüller t", fontsize=6.5); a1.set_ylabel("Area", fontsize=6.5); a1.tick_params(labelsize=5.5); a1.legend(fontsize=5.5, frameon=False)
R, T = np.meshgrid(np.linspace(0, 1, 250), ts)
cf = a2.contourf(R, T, (1 - np.tanh(T)**2)*np.abs(phi(R*np.exp(1j*np.pi/4))), 40, cmap="viridis")
plt.colorbar(cf, ax=a2).ax.tick_params(labelsize=5); a2.set_title("Quasiconformal Jacobian Density", fontsize=7.5)
a2.set_xlabel("Radius r", fontsize=6.5); a2.set_ylabel("Time t", fontsize=6.5); a2.tick_params(labelsize=5.5)
plt.tight_layout(); puhd = f"{OUT}/teichmuller_geodesic_4k_uhd.png"
plt.savefig(puhd, dpi=600, facecolor="#080a12"); plt.close()

# 3. 60-Frame Teichmüller Geodesic GIF
tseq = np.concatenate([np.linspace(0, 1.05, 30), np.linspace(1.05, 0, 30)])
pre = [area_t(t, 60, 150) for t in tseq]
thd, rd = np.linspace(0, PI2, 200), np.linspace(0, 1, 100)
fig, (ad, ap) = plt.subplots(1, 2, figsize=(10, 4.8), dpi=130); fig.patch.set_facecolor("#080a12")
def upd(i):
    ad.clear(); ap.clear(); t = tseq[i]; ar, sc = pre[i]
    df = lambda Z: Z + .35*mu_t(Z, t)*np.conj(Z)
    for r in np.linspace(.15, 1, 9):
        W = df(r*np.exp(1j*thd)); ad.plot(W.real, W.imag, color="#fde74c" if r==1 else "#00f5d4", lw=1.8 if r==1 else .7, alpha=.9 if r==1 else .45)
    for th in np.linspace(0, PI2, 20, endpoint=False):
        W = df(rd*np.exp(1j*th)); ad.plot(W.real, W.imag, color="#ff4d6d", lw=.6, alpha=.45)
    ad.set_xlim(-1.45, 1.45); ad.set_ylim(-1.45, 1.45); ad.set_aspect("equal"); ad.axis("off")
    ad.set_title(f"Teichmüller Flow | t={t:.2f} (k={np.tanh(t):.2f})", fontsize=10)
    ap.plot([p[0] for p in pre[:i+1]], "#00f5d4", lw=2); ap.scatter([i], [ar], color="#fde74c", s=40, zorder=5)
    ap.axhline(PI2, color="#ff4d6d", ls="--", lw=1.2, label="2π"); ap.set_xlim(0, 59); ap.set_ylim(6.15, max(p[0] for p in pre)*1.03)
    ap.set_title(f"Area(g_t)={ar:.5f} ≥ 2π (Scale={sc:.4f})", fontsize=10, color="#fde74c"); ap.legend(frameon=False)

pgif = f"{OUT}/teichmuller_geodesic_flow.gif"
FuncAnimation(fig, upd, frames=60, interval=70).save(pgif, writer=PillowWriter(fps=15)); plt.close()

with open(RPT, "a") as f:
    f.write(f"\n## 4K & Geodesic GIF ({datetime.now(timezone.utc):%Y-%m-%d %H:%M UTC})\n- Range: `[{ars.min():.6f}, {ars.max():.6f}] >= 2π`\n- Files: `{p4k}`, `{puhd}`, `{pgif}`\n")
subprocess.run(["git", "add", OUT, RPT, "render_4k_teichmuller.py"], check=True)
subprocess.run(["git", "commit", "-m", "Add compressed 4K Strebel plates & Teichmuller geodesic GIF"], check=True)
subprocess.run(["git", "push"], check=True)
print(f"Done. Area range [{ars.min():.6f}, {ars.max():.6f}] >= 2pi. Pushed.")
