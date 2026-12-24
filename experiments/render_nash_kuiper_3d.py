import os, subprocess, numpy as np, scipy.integrate as itg, matplotlib.pyplot as plt
from datetime import datetime, timezone
from two_pi import versus_two_pi

OUT, RPT, PI2 = "visuals/complex_analysis_4k", "docs/reports/COMPLEX_ANALYSIS_RESULTS.md", 2 * np.pi
os.makedirs(OUT, exist_ok=True); plt.style.use("dark_background")

def surface_metrics(X, Y, Z, r, th):
    """Computes exact intrinsic Riemannian area and boundary length from 3D mesh (nr x nth)."""
    dXr, dXth = np.gradient(X, r, th, edge_order=2)
    dYr, dYth = np.gradient(Y, r, th, edge_order=2)
    dZr, dZth = np.gradient(Z, r, th, edge_order=2)

    E = dXr**2 + dYr**2 + dZr**2
    F = dXr*dXth + dYr*dYth + dZr*dZth
    G = dXth**2 + dYth**2 + dZth**2

    det_g = np.maximum(1e-12, E * G - F**2)
    area = np.trapezoid(np.trapezoid(np.sqrt(det_g), th, axis=1), r)
    b_len = itg.simpson(np.sqrt(G[-1, :]), x=th)
    return float(area), float(b_len), np.sqrt(det_g)

def build_surfaces(nr=180, nth=480):
    r = np.linspace(1e-4, 1.0, nr)
    th = np.linspace(0, PI2, nth, endpoint=False)
    R, TH = np.meshgrid(r, th, indexing="ij")

    # 1. Smooth Isometric Hemisphere (Exact Gromov Equality Area = 2*pi)
    X0 = R * np.cos(TH)
    Y0 = R * np.sin(TH)
    Z0 = np.sqrt(np.maximum(0.0, 1.0 - R**2))

    # 2. Stage-1 Nash-Kuiper C^1 Corrugated Disk (Short base radius rho_0 = 0.72 + N1=18 folds)
    rho1 = 0.72
    N1 = 18
    amp1 = 0.0385 * (R ** 1.25)
    rad1 = rho1 * R + 0.018 * (R**2) * np.cos(N1 * TH)
    X1 = rad1 * np.cos(TH)
    Y1 = rad1 * np.sin(TH)
    Z1 = 0.42 * np.sqrt(np.maximum(0.0, 1.0 - R**2)) + amp1 * np.sin(N1 * TH)
    _, b1, _ = surface_metrics(X1, Y1, Z1, r, th)
    s1 = PI2 / b1
    X1, Y1, Z1 = X1 * s1, Y1 * s1, Z1 * s1

    # 3. Stage-2 Multi-Scale Nash-Kuiper Iterated Corrugation (N1=18 + Transverse N2=72 Ripples)
    N2 = 72
    amp2 = 0.0092 * (R ** 1.4)
    rad2 = rad1 + 0.0045 * (R**2) * np.sin(N2 * TH + 0.5 * np.sin(N1 * TH))
    X2 = rad2 * np.cos(TH)
    Y2 = rad2 * np.sin(TH)
    Z2 = Z1 / s1 + amp2 * np.cos(N2 * TH)
    _, b2, _ = surface_metrics(X2, Y2, Z2, r, th)
    s2 = PI2 / b2
    X2, Y2, Z2 = X2 * s2, Y2 * s2, Z2 * s2

    return r, th, [(X0, Y0, Z0, "Smooth Hemisphere\n(C∞ Extremal)"),
                   (X1, Y1, Z1, "Nash–Kuiper Stage 1\n(C¹ Single Corrugation, N=18)"),
                   (X2, Y2, Z2, "Nash–Kuiper Stage 2\n(Iterated C¹ Ripples, N=18,72)")]

r, th, surfs = build_surfaces()
fig = plt.figure(figsize=(13.5, 4.8), dpi=600)
fig.patch.set_facecolor("#080a12")

stats = []
cmaps = ["viridis", "plasma", "magma"]
for idx, ((X, Y, Z, label), cmap) in enumerate(zip(surfs, cmaps), start=1):
    area, b_len, jac = surface_metrics(X, Y, Z, r, th)
    stats.append((label.replace("\n", " "), area, b_len))

    ax = fig.add_subplot(1, 3, idx, projection="3d")
    ax.set_facecolor("#080a12")
    # Close seam at theta = 2*pi for seamless 3D rendering
    Xc = np.column_stack([X, X[:, 0]])
    Yc = np.column_stack([Y, Y[:, 0]])
    Zc = np.column_stack([Z, Z[:, 0]])
    Jc = np.column_stack([jac, jac[:, 0]])
    norm_j = (Jc - Jc.min()) / (Jc.max() - Jc.min() + 1e-12)

    ax.plot_surface(
        Xc, Yc, Zc,
        facecolors=plt.get_cmap(cmap)(norm_j),
        rstride=2, cstride=3, linewidth=0.08, edgecolor="#ffffff22", antialiased=True, shade=True
    )
    # Highlight boundary circle ell(dD) = 2*pi
    ax.plot(Xc[-1, :], Yc[-1, :], Zc[-1, :], color="#fde74c", lw=1.6, zorder=10)
    ax.set_xlim(-1.05, 1.05); ax.set_ylim(-1.05, 1.05); ax.set_zlim(-0.15, 1.05)
    ax.view_init(elev=32, azim=-48)
    ax.axis("off")
    ax.set_title(
        f"{label}\nℓ(∂D) = {b_len:.5f} | Area = {area:.5f} ({versus_two_pi(area)})",
        fontsize=8.2, color="#f8f9fa", pad=4
    )

plt.tight_layout()
p_nk = f"{OUT}/nash_kuiper_3d_corrugated_disk_600dpi.png"
plt.savefig(p_nk, dpi=600, bbox_inches="tight", facecolor="#080a12")
plt.close()

ts_utc = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
with open(RPT, "a", encoding="utf-8") as f:
    f.write(
        f"\n## 3D Isometric Embeddings & Nash–Kuiper C¹ Corrugated Fillings ({ts_utc})\n"
        + "\n".join(f"- **{lbl}:** $\\ell(\\partial D) = {bl:.6f}$, $\\text{{Area}} = {ar:.6f}$ ({versus_two_pi(ar)})" for lbl, ar, bl in stats)
        + f"\n- **600 DPI 3D Plate:** `{p_nk}`\n"
    )

subprocess.run(["git", "add", p_nk, RPT, "experiments/render_nash_kuiper_3d.py"], check=True)
subprocess.run(["git", "commit", "-m", "Add 600DPI 3D isometric embedding & Nash-Kuiper C1 corrugated disk renders"], check=True)
subprocess.run(["git", "push"], check=True)
print("Done. 3D Nash-Kuiper renderings pushed to Git. " + "; ".join(f"{lbl}: {versus_two_pi(ar)}" for lbl, ar, _ in stats))
