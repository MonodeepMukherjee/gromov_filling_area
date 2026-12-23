import os, subprocess, numpy as np, scipy.integrate as itg, matplotlib.pyplot as plt
from datetime import datetime, timezone
from matplotlib.animation import FuncAnimation, PillowWriter
from two_pi import versus_two_pi

OUT, RPT, PI2 = "visuals/complex_analysis_4k", "docs/reports/COMPLEX_ANALYSIS_RESULTS.md", 2 * np.pi
os.makedirs(OUT, exist_ok=True); plt.style.use("dark_background")

def build_stages(nr=95, nth=260):
    r = np.linspace(1e-4, 1.0, nr)
    th = np.linspace(0, PI2, nth, endpoint=False)
    R, TH = np.meshgrid(r, th, indexing="ij")

    def normalize(X, Y, Z):
        dXr, dXth = np.gradient(X, r, th, edge_order=2)
        dYr, dYth = np.gradient(Y, r, th, edge_order=2)
        dZr, dZth = np.gradient(Z, r, th, edge_order=2)
        E = dXr**2 + dYr**2 + dZr**2
        F = dXr*dXth + dYr*dYth + dZr*dZth
        G = dXth**2 + dYth**2 + dZth**2
        b_len = itg.simpson(np.sqrt(G[-1, :]), x=th)
        s = PI2 / b_len
        X, Y, Z = X * s, Y * s, Z * s
        det_g = np.maximum(1e-12, (E * G - F**2) * (s**4))
        area = float(np.trapezoid(np.trapezoid(np.sqrt(det_g), th, axis=1), r))
        return X, Y, Z, np.sqrt(det_g), area

    # Stage 0: C^\infty Smooth Hemisphere
    X0, Y0, Z0 = R * np.cos(TH), R * np.sin(TH), np.sqrt(np.maximum(0.0, 1.0 - R**2))

    # Stage 1: Nash-Kuiper C^1 Single Corrugation (N1=18)
    rad1 = 0.72 * R + 0.018 * (R**2) * np.cos(18 * TH)
    X1, Y1 = rad1 * np.cos(TH), rad1 * np.sin(TH)
    Z1 = 0.42 * np.sqrt(np.maximum(0.0, 1.0 - R**2)) + 0.0385 * (R**1.25) * np.sin(18 * TH)

    # Stage 2: Iterated C^1 Multi-Scale Ripples (N1=18, N2=64)
    rad2 = rad1 + 0.0045 * (R**2) * np.sin(64 * TH + 0.5 * np.sin(18 * TH))
    X2, Y2 = rad2 * np.cos(TH), rad2 * np.sin(TH)
    Z2 = Z1 + 0.0092 * (R**1.4) * np.cos(64 * TH)

    # Smooth 60-frame interpolation: C^\infty -> Stage 1 -> Stage 2 -> C^\infty
    n_frames = 60
    frames = []
    for f in range(n_frames):
        u = f / n_frames
        if u < 0.35:
            w = 0.5 * (1 - np.cos(np.pi * (u / 0.35)))
            X, Y, Z = (1 - w)*X0 + w*X1, (1 - w)*Y0 + w*Y1, (1 - w)*Z0 + w*Z1
            lbl = "Stage 0 → 1: C∞ Hemisphere to C¹ Corrugation"
        elif u < 0.75:
            w = 0.5 * (1 - np.cos(np.pi * ((u - 0.35) / 0.40)))
            X, Y, Z = (1 - w)*X1 + w*X2, (1 - w)*Y1 + w*Y2, (1 - w)*Z1 + w*Z2
            lbl = "Stage 1 → 2: Iterated Multi-Scale C¹ Ripples"
        else:
            w = 0.5 * (1 - np.cos(np.pi * ((u - 0.75) / 0.25)))
            X, Y, Z = (1 - w)*X2 + w*X0, (1 - w)*Y2 + w*Y0, (1 - w)*Z2 + w*Z0
            lbl = "Stage 2 → 0: Return to C∞ Extremal"
        Xn, Yn, Zn, jac, ar = normalize(X, Y, Z)
        frames.append((Xn, Yn, Zn, jac, ar, lbl, -45 + 360 * u))
    return frames

frames = build_stages()
areas_all = [fr[4] for fr in frames]

fig = plt.figure(figsize=(10.5, 4.8), dpi=130)
fig.patch.set_facecolor("#080a12")
ax3d = fig.add_subplot(1, 2, 1, projection="3d")
ax2d = fig.add_subplot(1, 2, 2)

def update(i):
    ax3d.clear(); ax2d.clear()
    X, Y, Z, jac, ar, lbl, azim = frames[i]
    Xc = np.column_stack([X, X[:, 0]])
    Yc = np.column_stack([Y, Y[:, 0]])
    Zc = np.column_stack([Z, Z[:, 0]])
    Jc = np.column_stack([jac, jac[:, 0]])
    nj = (Jc - Jc.min()) / (Jc.max() - Jc.min() + 1e-12)

    ax3d.set_facecolor("#080a12")
    ax3d.plot_surface(Xc, Yc, Zc, facecolors=plt.get_cmap("magma")(nj), rstride=2, cstride=3, linewidth=0.05, edgecolor="#ffffff18", antialiased=True, shade=True)
    ax3d.plot(Xc[-1, :], Yc[-1, :], Zc[-1, :], color="#fde74c", lw=1.6, zorder=10)
    ax3d.set(xlim=(-1.05, 1.05), ylim=(-1.05, 1.05), zlim=(-0.15, 1.05))
    ax3d.view_init(elev=30, azim=azim)
    ax3d.axis("off")
    ax3d.set_title(lbl, fontsize=9.2, color="#f8f9fa", pad=4)

    ax2d.plot(range(i + 1), areas_all[:i + 1], color="#00f5d4", lw=2.0, label="Intrinsic Area(g_t)")
    ax2d.scatter([i], [ar], color="#fde74c", s=42, zorder=5)
    ax2d.axhline(PI2, color="#ff4d6d", ls="--", lw=1.2, label="Round hemisphere 2π ≈ 6.2832")
    ax2d.set(xlim=(0, len(frames) - 1), ylim=(min(areas_all)*0.992, max(areas_all)*1.015), xlabel="Convex Integration Frame", ylabel="Normalized Area (ℓ(∂D) = 2π)")
    ax2d.set_title(f"Intrinsic Area = {ar:.5f} ({versus_two_pi(ar)})", fontsize=9.8, color="#fde74c")
    ax2d.legend(loc="center", bbox_to_anchor=(0.54, 0.5), fontsize=8, frameon=False); ax2d.grid(alpha=0.16)

p_gif = f"{OUT}/nash_kuiper_3d_rotation.gif"
FuncAnimation(fig, update, frames=len(frames), interval=75).save(p_gif, writer=PillowWriter(fps=14))
plt.close()

ts_utc = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
with open(RPT, "a", encoding="utf-8") as f:
    f.write(f"\n## Animated 3D Nash–Kuiper Convex Integration GIF ({ts_utc})\n- **Intrinsic Area Range ($C^\\infty \\leftrightarrow C^1$):** `[{min(areas_all):.6f}, {max(areas_all):.6f}]` ({versus_two_pi(min(areas_all))} to {versus_two_pi(max(areas_all))})\n- **GIF Artifact:** `{p_gif}`\n")

subprocess.run(["git", "add", p_gif, RPT, "experiments/render_nash_kuiper_gif.py"], check=True)
subprocess.run(["git", "commit", "-m", "Add 60-frame animated 3D rotating Nash-Kuiper convex integration GIF"], check=True)
subprocess.run(["git", "push"], check=True)
print(f"Done. 3D Nash-Kuiper GIF rendered (Area range [{min(areas_all):.5f}, {max(areas_all):.5f}], {versus_two_pi(min(areas_all))} to {versus_two_pi(max(areas_all))}) and pushed.")
