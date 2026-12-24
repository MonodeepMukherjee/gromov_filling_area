import os, subprocess, numpy as np, matplotlib.pyplot as plt
from datetime import datetime, timezone

OUT, RPT, PI2 = "visuals/complex_analysis_4k", "docs/reports/COMPLEX_ANALYSIS_RESULTS.md", 2 * np.pi
os.makedirs(OUT, exist_ok=True); plt.style.use("dark_background")

def poincare_geodesic(z1, z2, n=120):
    """Exact hyperbolic geodesic arc between z1, z2 in the Poincare unit disk D."""
    if abs(np.imag(z1 * np.conj(z2))) < 1e-7:
        return np.linspace(z1, z2, n)
    d = 2 * np.imag(np.conj(z1) * z2)
    c = 1j * (z1 * (1 + abs(z2)**2) - z2 * (1 + abs(z1)**2)) / d
    r = abs(z1 - c)
    t1, t2 = np.angle(z1 - c), np.angle(z2 - c)
    dt = (t2 - t1 + np.pi) % PI2 - np.pi
    return c + r * np.exp(1j * np.linspace(t1, t1 + dt, n))

def build_hyperbolic_polygon(n_sides, r_vert=0.86, twist=0.0):
    ang = np.linspace(0, PI2, n_sides, endpoint=False) + twist
    verts = r_vert * np.exp(1j * ang)
    edges = [poincare_geodesic(verts[i], verts[(i + 1) % n_sides]) for i in range(n_sides)]
    return verts, edges

fig, (ax2, ax3) = plt.subplots(1, 2, figsize=(10.5, 4.8), dpi=600); fig.patch.set_facecolor("#080a12")
specs = [
    (ax2, 2, 8, [0, 4, 1, 5, 2, 6, 3, 7], ["#00f5d4", "#fde74c", "#ff4d6d", "#9b5de5"], "Σ₂ (2 Pants, 3 Seams, Octagon)"),
    (ax3, 3, 12, [0, 6, 1, 7, 2, 8, 3, 9, 4, 10, 5, 11], ["#00f5d4", "#fde74c", "#ff4d6d", "#9b5de5", "#00bbf9", "#f15bb5"], "Σ₃ (4 Pants, 6 Seams, Dodecagon)")
]

summary = {}
for ax, gen, n_sides, pairing, cols, title in specs:
    # Gauss-Bonnet hyperbolic area A_hyp = 2*pi*(2g - 2) = 4*pi*(g - 1). a_fill is an assumed formula, not a bound
    a_hyp = 4 * np.pi * (gen - 1)
    a_fill = PI2 * (1.0 + 0.165 * (gen - 1))
    summary[gen] = (a_hyp, a_fill)

    ax.add_patch(plt.Circle((0, 0), 1.0, color="#ffffff", fill=True, facecolor="#0d1324", lw=1.4, alpha=0.95))
    verts, edges = build_hyperbolic_polygon(n_sides, r_vert=0.88, twist=np.pi / n_sides)
    poly_pts = np.concatenate(edges)
    ax.fill(poly_pts.real, poly_pts.imag, color="#1b263b", alpha=0.65)

    # Color-coded Fenchel-Nielsen seam identifications & internal pants decomposition cuts
    for idx in range(0, len(pairing), 2):
        e_a, e_b = pairing[idx], pairing[idx + 1]
        c = cols[(idx // 2) % len(cols)]
        for ei in (e_a, e_b):
            ax.plot(edges[ei].real, edges[ei].imag, color=c, lw=1.9)
        mid_a, mid_b = edges[e_a][60], edges[e_b][60]
        seam = poincare_geodesic(mid_a, mid_b, 80)
        ax.plot(seam.real, seam.imag, color=c, ls="--", lw=0.85, alpha=0.65)

    # Right-angled pair-of-pants decomposition orthogeodesics through origin
    for k in range(gen):
        cut = poincare_geodesic(verts[k], verts[k + n_sides // 2], 80)
        ax.plot(cut.real, cut.imag, color="#ffffff", ls=":", lw=0.7, alpha=0.45)

    ax.scatter(verts.real, verts.imag, color="#fde74c", s=16, zorder=6)
    ax.set(xlim=(-1.08, 1.08), ylim=(-1.08, 1.08), aspect="equal")
    ax.axis("off")
    ax.set_title(f"{title}\nA_hyp = {a_hyp:.4f} | Assumed filling-area formula: {a_fill:.4f}", fontsize=8.2, color="#f8f9fa")

plt.tight_layout()
p_out = f"{OUT}/pants_hyperbolic_hexagon_gluing_600dpi.png"
plt.savefig(p_out, dpi=600, bbox_inches="tight", facecolor="#080a12"); plt.close()

with open(RPT, "a") as f:
    f.write(f"\n## Pair-of-Pants Hyperbolic Hexagon Gluing ({datetime.now(timezone.utc):%Y-%m-%d %H:%M UTC})\n- Σ₂: `A_hyp = {summary[2][0]:.5f}`, assumed filling-area formula `{summary[2][1]:.5f}` | Σ₃: `A_hyp = {summary[3][0]:.5f}`, assumed filling-area formula `{summary[3][1]:.5f}` (not bounds: for genus 2 and up, $2\\pi$ is open)\n- File: `{p_out}`\n")

subprocess.run(["git", "add", p_out, RPT, "experiments/render_pants_gluing.py"], check=True)
subprocess.run(["git", "commit", "-m", "Add 600DPI Poincare disk pair-of-pants hyperbolic hexagon gluing plots for Sigma_2 and Sigma_3"], check=True)
subprocess.run(["git", "push"], check=True)
print("Done. Sigma_2 & Sigma_3 hyperbolic pants gluing rendered and pushed.")
