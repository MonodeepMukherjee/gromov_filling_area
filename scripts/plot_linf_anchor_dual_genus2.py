"""Figures for linf_anchor_dual_genus2.py (400 dpi PNG + vector PDF)."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from mpl_toolkits.mplot3d.art3d import Poly3DCollection  # noqa: E402

RES = Path(sys.argv[1] if len(sys.argv) > 1 else "results/linf_anchor_dual_genus2")
OUT = Path("visualizations/linf_anchor_dual")
OUT.mkdir(parents=True, exist_ok=True)
DPI = 400
plt.rcParams.update({"font.size": 11, "axes.spines.top": False, "axes.spines.right": False,
                     "axes.grid": True, "grid.alpha": 0.25, "savefig.bbox": "tight"})
C0, C2, CH, CR = "#2a6fdb", "#d9480f", "#7a7a7a", "#2b8a3e"
S = json.loads((RES / "summary.json").read_text())
Ns = np.array([r["N"] for r in S])


def save(fig, name):
    fig.savefig(OUT / f"{name}.png", dpi=DPI)
    fig.savefig(OUT / f"{name}.pdf")
    plt.close(fig)


# 1. ceilings and the lift -------------------------------------------------
fig, ax = plt.subplots(1, 2, figsize=(13, 5.2))
a = ax[0]
a.plot(Ns, [r["hemisphere_mu"] for r in S], "s--", c=CH, label="hemisphere image (start)")
a.plot(Ns, [r["genus0"]["mu"] for r in S], "o-", c=C0, lw=2, label="optimal disk (genus 0)")
a.plot(Ns, [r["genus2"]["mu"] for r in S], "D-", c=C2, lw=2, ms=5,
       label="optimal genus-2 surface")
a.axhline(8, c="k", lw=1.2)
a.text(Ns[0], 8.04, "8 = hemisphere ($2\\pi$)", va="bottom")
a.set(xlabel="anchors $N$", ylabel="$\\mu_{H^2}$ in $\\ell^\\infty_N$ (units $4/\\pi$)",
      title="Step 1-3: $\\mu_{H^2}<8$ is automatic for every finite $N$")
a.legend(loc="lower right")
b = ax[1]
for tag, c, m in (("genus0", C0, "o"), ("genus2", C2, "D")):
    b.plot(Ns, [r[tag]["lift_area_over_2pi"] for r in S], m + ":", c=c, alpha=0.6,
           label=f"{tag}: John lift area / $2\\pi$ (boundary stretched)")
    b.plot(Ns, [r[tag]["nonshrink_area_lower_over_2pi"] for r in S], m + "-", c=c, lw=2,
           label=f"{tag}: rescaled to non-shrinking / $2\\pi$ (lower bd)")
b.axhline(1, c="k", lw=1.2)
b.text(Ns[0], 1.01, "$2\\pi$ (conjectured minimum)", va="bottom")
b.set(xlabel="anchors $N$", ylabel="Riemannian area / $2\\pi$",
      title="Step 4: lifting back to a Riemannian filling")
b.legend(fontsize=8.5, loc="upper right")
save(fig, "fig1_ceilings_and_lift")

# 2. gamma_N isometry defect + lift shortcut map ---------------------------
Nmid = 16 if 16 in Ns else int(Ns[len(Ns) // 2])
fig, ax = plt.subplots(1, 3, figsize=(16, 5))
g = np.load(RES / f"gamma_N{Nmid}.npz")
with np.errstate(invalid="ignore", divide="ignore"):
    R = np.where(g["C"] > 1e-9, g["D"] / g["C"], np.nan)
im = ax[0].imshow(R, extent=[0, 2 * np.pi, 2 * np.pi, 0], cmap="magma", vmin=0.6, vmax=1)
fig.colorbar(im, ax=ax[0], shrink=0.85)
ax[0].set(title=f"$\\|\\gamma_{{{Nmid}}}(s)-\\gamma_{{{Nmid}}}(t)\\|_\\infty / d_{{S^1}}(s,t)$",
          xlabel="$s$", ylabel="$t$")
ax[0].grid(False)
ax[1].plot(Ns, [r["gamma_min_linf_over_circle"] for r in S], "o-", c=CR, lw=2)
ax[1].plot(Ns, np.cos(np.pi / (2 * Ns)) * 0 + 1, "k-", lw=1)
ax[1].set(xlabel="$N$", ylabel="min ratio", title="$\\gamma_N$ is not isometric: shortcuts")
d = np.load(RES / f"lift_dist_genus2_N{Nmid}.npz")
with np.errstate(invalid="ignore", divide="ignore"):
    Q = np.where(d["C"] > 1e-9, d["Dg"] / d["C"], np.nan)
im = ax[2].imshow(Q, extent=[0, 2 * np.pi, 2 * np.pi, 0], cmap="viridis")
fig.colorbar(im, ax=ax[2], shrink=0.85)
ax[2].set(title=f"John-lift genus 2, $N={Nmid}$: $d_g/d_{{S^1}}$ on boundary",
          xlabel="$s$", ylabel="$t$")
ax[2].grid(False)
save(fig, "fig2_isometry_defects")


# 3. 3-D PCA views of optimal surfaces --------------------------------------
def pca3(pos):
    X = pos - pos.mean(0)
    _, _, Vt = np.linalg.svd(X, full_matrices=False)
    return X @ Vt[:3].T


for N in [n for n in (16, 32) if n in Ns]:
    fig = plt.figure(figsize=(16, 7.5))
    for j, tag in enumerate(("genus0", "genus2")):
        z = np.load(RES / f"surf_{tag}_N{N}.npz")
        P = pca3(z["pos"])
        F = z["faces"]
        ratio = z["lift"] / np.maximum(z["mu"], 1e-300)
        a = fig.add_subplot(1, 2, j + 1, projection="3d")
        cm = plt.get_cmap("plasma")
        cols = cm((ratio - 1) / (4 / np.pi - 1))
        if tag == "genus2":
            nt = len(F) - (len(np.load(RES / f"surf_genus0_N{N}.npz")["faces"]) - 8)
            cols[-nt:] = (0.1, 0.8, 0.2, 1)
        pc = Poly3DCollection(P[F], facecolors=cols, edgecolor=(0, 0, 0, 0.15), lw=0.15)
        a.add_collection3d(pc)
        lim = np.abs(P).max()
        a.set(xlim=(-lim, lim), ylim=(-lim, lim), zlim=(-lim, lim))
        a.view_init(28, -60)
        r = next(r for r in S if r["N"] == N)[tag]
        a.set_title(f"{tag}, $N={N}$: $\\mu_{{H^2}}={r['mu']:.3f}$"
                    + (" (tubes green)" if tag == "genus2" else ""))
    sm = plt.cm.ScalarMappable(cmap="plasma", norm=plt.Normalize(1, 4 / np.pi))
    fig.colorbar(sm, ax=fig.axes, shrink=0.6, label="face John-lift / Hausdorff ratio")
    save(fig, f"fig3_surfaces_pca_N{N}")

# 4. face-ratio histograms ---------------------------------------------------
fig, a = plt.subplots(figsize=(8, 4.8))
for N, c in zip(Ns, plt.get_cmap("viridis")(np.linspace(0, 0.9, len(Ns)))):
    z = np.load(RES / f"surf_genus2_N{N}.npz")
    a.hist(z["lift"] / np.maximum(z["mu"], 1e-300), bins=80, range=(1, 1.3),
           histtype="step", lw=1.6, color=c, density=True, label=f"N={N}")
a.axvline(4 / np.pi, c="k", ls="--")
a.text(4 / np.pi, a.get_ylim()[1] * 0.9, " $4/\\pi$", ha="left")
a.set(xlabel="John-lift area / Hausdorff area per face", ylabel="density",
      title="Riemannian lift costs 5-27% per face")
a.legend()
save(fig, "fig4_face_ratio_hist")
print("figures ->", OUT)
