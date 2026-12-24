#!/usr/bin/env python3
"""300 DPI four-panel figure for Attack #11 (reads results/schottky_modulus)."""
import json
import math

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import matplotlib.tri as mtri  # noqa: E402
import numpy as np  # noqa: E402
from scipy.special import ellipk  # noqa: E402

import render_mcshane_coarea_ot_visuals as V  # noqa: E402  (style + tube embedding)
import run_mcshane_coarea_ot_attack as R  # noqa: E402
import run_schottky_modulus_attack as S  # noqa: E402

PI = math.pi
CM = plt.get_cmap("magma")
COL = {0: "#ffffff", 1: "#7df9ff", 2: "#ffd166", 3: "#ff6ec7", 4: "#9b5de5"}


def exact_mod(a):
    return ellipk(np.sin(a / 2) ** 2) / ellipk(np.cos(a / 2) ** 2)


def load():
    return [json.loads(x) for x in open(f"{S.OUT}/configs.jsonl")]


def pick(rows, g, ell=0.75, L=1.5, nb=256):
    for r in rows:
        if r["status"] == "ok" and r["g"] == g and r["nb"] == nb and (
                g == 0 or (r["ell"] == ell and r["L"] == L)):
            return r
    return None


def harmonic(Ssurf, alpha):
    e1, e2, ar = R.tri_geometry(Ssurf)
    K = S.stiffness(e1, e2, ar, Ssurf["T"], Ssurf["V"])
    a0, a1 = S.arcs(Ssurf["nb"], alpha)
    m, u = S.solve_modulus(K, a0, a1)
    return m, u, e1, e2, ar


def panel_a(ax):
    Ssurf = R.build_surface(0, 0.0, 0.0, 256)
    alpha = 0.478
    m, u, *_ = harmonic(Ssurf, alpha)
    P = Ssurf["P"]
    Z = P[:, :2] / (1 + P[:, 2:3])                    # stereographic: hemisphere -> unit disk
    tri = mtri.Triangulation(Z[:, 0], Z[:, 1], Ssurf["T"])
    for sgn, lab in ((-1, "$M$"), (1, "$\\tau M$")):
        X = Z.copy()
        X[:, 0] = X[:, 0] + sgn * 1.15
        tr = mtri.Triangulation(X[:, 0], X[:, 1], Ssurf["T"])
        ax.tripcolor(tr, u, cmap=CM, shading="gouraud", rasterized=True)
        ax.tricontour(tr, u, levels=np.linspace(0.05, 0.95, 10), colors="#7df9ff",
                      linewidths=0.6)
        ax.text(sgn * 1.15, -1.18, lab, ha="center", fontsize=10)
    interp = mtri.LinearTriInterpolator(tri, u)
    gx, gy = np.meshgrid(np.linspace(-1, 1, 160), np.linspace(-1, 1, 160))
    du = interp.gradient(gx, gy)
    mask = gx ** 2 + gy ** 2 > 0.98
    for sgn, flip in ((-1, 1), (1, -1)):
        ux = np.ma.array(du[0], mask=mask | np.ma.getmaskarray(du[0]))
        uy = np.ma.array(du[1], mask=mask | np.ma.getmaskarray(du[1]))
        ax.streamplot(gx[0] + sgn * 1.15, gy[:, 0], ux, uy, color="white", linewidth=0.45,
                      density=0.9, arrowsize=0.5)
    th = np.linspace(0, 2 * PI, 400)
    for sgn in (-1, 1):
        ax.plot(sgn * 1.15 + np.cos(th), np.sin(th), color="#9aa0a6", lw=0.8)
        for c, colr in ((0.0, "#ff4d4d"), (PI, "#00f5d4")):
            t = np.linspace(c - alpha / 2, c + alpha / 2, 40)
            ax.plot(sgn * 1.15 + np.cos(t), np.sin(t), color=colr, lw=3)
    ax.set_aspect("equal")
    ax.set_axis_off()
    ax.set_title("A  Schottky double of the hemisphere (conformal disk model):\n"
                 f"harmonic $u$ ($u=0$ red arc, $u=1$ teal arc, $\\alpha=0.478$), "
                 f"$u\\circ\\tau=u$, Mod $={m:.3f}$")


def panel_b(ax, rows):
    a = np.linspace(0.02, PI - 0.02, 400)
    ax.plot(a, exact_mod(a), color="white", lw=2, label="disk exact $K(\\sin\\frac{\\alpha}{2})/"
            "K(\\cos\\frac{\\alpha}{2})$")
    r0 = pick(rows, 0, nb=512)
    ax.plot(r0["alpha"], r0["mod"], "o", color="white", ms=3, label="FEM, genus 0, N=512")
    for g in range(1, 5):
        r = pick(rows, g)
        if r is None:
            continue
        tag = "" if r["admissible"] else " (inadmissible)"
        ax.plot(r["alpha"], r["mod"], "-", color=COL[g], lw=1.1,
                label=f"genus {g}, $\\ell$=0.75, L=1.5{tag}")
        ax.plot(r["alpha"], np.array(r["dual_prod"]), ":", color=COL[g], lw=1.0)
    ax.axhline(1, color="#9aa0a6", lw=0.6, ls=":")
    ax.set_yscale("log")
    ax.set_xlabel("arc angle $\\alpha$")
    ax.set_ylabel("Mod$(\\Gamma(A_0,A_1))$;  dotted: Mod$\\cdot$Mod$^*$")
    ax.set_title("B  conformal modulus vs arc angle; handles break planar duality "
                 "Mod$\\cdot$Mod$^*=1$")
    ax.legend(fontsize=6.5, loc="upper left")


def panel_c(ax):
    Ssurf = R.build_surface(2, 1.5, 1.5, 256)
    m, u, e1, e2, ar = harmonic(Ssurf, 0.478)
    dens = R.grad_norm(e1, e2, u, Ssurf["T"]) ** 2
    X = V.vertex_xyz(Ssurf)
    from mpl_toolkits.mplot3d.art3d import Poly3DCollection
    ld = np.log10(np.maximum(dens, 1e-4))
    nrm = plt.Normalize(np.quantile(ld, 0.02), np.quantile(ld, 0.995))
    ax.add_collection3d(Poly3DCollection(X[Ssurf["T"]], facecolors=CM(nrm(ld)),
                                         edgecolor="none"))
    ax.set_xlim(-1, 1)
    ax.set_ylim(-1, 1)
    ax.set_zlim(-0.1, 1.6)
    ax.set_box_aspect((1, 1, 0.8))
    ax.view_init(elev=38, azim=-60)
    ax.set_axis_off()
    ax.set_title(f"C  Dirichlet energy density $|\\nabla u|^2$ (log), genus 2, $\\ell$=1.5, "
                 f"L=1.5\nMod $={m:.3f}$ (handles drawn schematically)")
    sm = plt.cm.ScalarMappable(norm=nrm, cmap=CM)
    plt.colorbar(sm, ax=ax, shrink=0.55, pad=0.0, label="$\\log_{10}|\\nabla u|^2$")


def panel_d(ax, rows):
    a = np.linspace(0.01, PI - 0.01, 400)
    b = exact_mod(a) * (PI - a) ** 2
    ax.plot(a, b, color="white", lw=2, label=f"hemisphere exact (sup {b.max():.3f})")
    for g in range(1, 5):
        r = pick(rows, g)
        if r is None:
            continue
        tag = "" if r["admissible"] else " (inadmissible)"
        ax.plot(r["alpha"], r["bound"], color=COL[g], lw=1.1,
                label=f"genus {g}: sup {r['best_bound']:.3f}, Area {r['area']:.2f}{tag}")
    ax.axhline(2 * PI, color="#ff4d4d", ls=":", lw=1, label="round hemisphere $2\\pi$")
    ax.axhline(PI ** 2 / 2, color="#9aa0a6", ls="--", lw=0.8,
               label="Attack #10 chord floor $\\pi^2/2$")
    ax.set_xlabel("arc angle $\\alpha$")
    ax.set_ylabel("Mod$\\cdot(\\pi-\\alpha)^2\\ \\leq$ Area")
    ax.set_title("D  length–area lower bound: plateaus near 4, never reaches $2\\pi$")
    ax.legend(fontsize=6.5, loc="upper right")
    ax.set_ylim(0, 7)


def main():
    rows = load()
    fig = plt.figure(figsize=(14, 11))
    panel_a(fig.add_subplot(2, 2, 1))
    panel_b(fig.add_subplot(2, 2, 2), rows)
    panel_c(fig.add_subplot(2, 2, 3, projection="3d"))
    panel_d(fig.add_subplot(2, 2, 4), rows)
    fig.suptitle("Schottky double · extremal length · length–area: "
                 "Area $\\geq$ Mod$\\cdot\\ell^2$ on genus 0–4 fillings", fontsize=12)
    fig.tight_layout()
    fig.savefig("visuals/schottky_conformal_modulus_attack.png", dpi=300)
    print("saved visuals/schottky_conformal_modulus_attack.png")


if __name__ == "__main__":
    main()
