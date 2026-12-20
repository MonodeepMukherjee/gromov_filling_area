#!/usr/bin/env python3
"""Colourful manifold / topology gallery (300 DPI) for the filling-area project.

Writes to visuals/gallery/:
  1. hemisphere_filling_curvature.png  - round hemisphere (area 2pi) filling S^1, coloured by
     distance to the boundary, with antipodal geodesics.
  2. genus_surfaces_gauss_curvature.png - surfaces of genus 0..3 (implicit level sets),
     drawn as overlapping tori, coloured by Gauss curvature (Gauss-Bonnet 2pi(2-2g)).
  3. menger_flow_triangulation.png - Delaunay disk filling, edge-disjoint antipodal-arc flow
     paths (Menger) highlighted over area-coloured triangles.
  4. torus_geodesic_flow.png - geodesics on a torus of revolution (Clairaut), rainbow-coloured.
"""
import math
import os

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib import cm
from matplotlib.collections import LineCollection, PolyCollection
from scipy.integrate import solve_ivp
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow
from scipy.spatial import Delaunay

OUT = "visuals/gallery"
os.makedirs(OUT, exist_ok=True)
plt.rcParams.update({"figure.facecolor": "#0b0b1a", "savefig.facecolor": "#0b0b1a",
                     "text.color": "white", "axes.labelcolor": "white"})


def dark3d(ax):
    ax.set_facecolor("#0b0b1a")
    ax.set_axis_off()


def hemisphere():
    u, v = np.meshgrid(np.linspace(0, 2 * np.pi, 240), np.linspace(0, np.pi / 2, 120))
    x, y, z = np.cos(u) * np.sin(v), np.sin(u) * np.sin(v), np.cos(v)
    fig = plt.figure(figsize=(9, 8))
    ax = fig.add_subplot(projection="3d")
    dark3d(ax)
    ax.plot_surface(x, y, z, facecolors=cm.plasma(v / (np.pi / 2)), rstride=2, cstride=2,
                    linewidth=0, antialiased=True, alpha=0.6)
    t = np.linspace(0, 2 * np.pi, 400)
    ax.plot(np.cos(t), np.sin(t), 0, color="#00f5ff", lw=3, label="boundary S¹ (length 2π)")
    for k, c in zip(range(6), cm.cool(np.linspace(0, 1, 6))):
        th = k * np.pi / 6
        s = np.linspace(0, np.pi, 100)
        ax.plot(1.01 * np.cos(th) * np.cos(s), 1.01 * np.sin(th) * np.cos(s),
                1.01 * np.sin(s), color=c, lw=2.5, zorder=10)
    ax.set_box_aspect((1, 1, 0.5))
    ax.set(xlim=(-1, 1), ylim=(-1, 1), zlim=(0, 1))
    ax.view_init(30, 35)
    ax.set_title("Round hemisphere: filling of S¹ with area 2π\n"
                 "antipodal boundary points at distance π (geodesics shown)", fontsize=13)
    ax.legend(loc="lower left", facecolor="#0b0b1a", labelcolor="white")
    fig.savefig(f"{OUT}/hemisphere_filling_curvature.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def genus_surfaces():
    """Genus g drawn as g overlapping tori in a row, coloured by Gauss curvature."""
    fig = plt.figure(figsize=(16, 12))
    R, r = 0.6, 0.27
    U, W = np.meshgrid(np.linspace(0, 2 * np.pi, 160), np.linspace(0, 2 * np.pi, 160))
    for idx, g in enumerate(range(4)):
        ax = fig.add_subplot(2, 2, idx + 1, projection="3d")
        dark3d(ax)
        if g == 0:
            th, ph = np.meshgrid(np.linspace(0, np.pi, 120), np.linspace(0, 2 * np.pi, 120))
            x, y, z = 1.3 * np.sin(th) * np.cos(ph), np.sin(th) * np.sin(ph), np.cos(th)
            ax.plot_surface(x, y, z, facecolors=cm.RdYlBu_r(0.6 + 0.4 * np.cos(th) ** 2),
                            linewidth=0)
        for c in 1.15 * (np.arange(g) - (g - 1) / 2):
            rho = R + r * np.cos(U)
            x, y, z = c + rho * np.cos(W), rho * np.sin(W), r * np.sin(U)
            K = np.cos(U) / (r * rho)
            keep = np.ones_like(x, bool)
            for c2 in 1.15 * (np.arange(g) - (g - 1) / 2):
                if c2 != c:
                    d = (np.sqrt((x - c2) ** 2 + y**2) - R) ** 2 + z**2
                    keep &= d > r**2 * 1.02
            col = cm.turbo(0.5 + 0.5 * np.clip(K / np.abs(K).max(), -1, 1))
            col[~keep, 3] = 0.0
            ax.plot_surface(np.where(keep, x, np.nan), y, z, facecolors=col, linewidth=0,
                            rstride=1, cstride=1)
        L = 1.35 if g == 0 else 0.6 * g + 0.35
        ax.set(xlim=(-L, L), ylim=(-0.95, 0.95), zlim=(-1, 1) if g == 0 else (-0.4, 0.4))
        ax.set_box_aspect((2 * L, 1.9, 2 if g == 0 else 0.8))
        ax.view_init(38, -60)
        ax.set_title(f"genus {g}:  ∫K dA = 2π·χ = {2*np.pi*(2-2*g):+.2f}", fontsize=13)
    fig.suptitle("Gauss–Bonnet on closed surfaces of genus 0–3\n"
                 "red = positive curvature, blue/purple = negative (saddles around handles)",
                 fontsize=15)
    fig.savefig(f"{OUT}/genus_surfaces_gauss_curvature.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def menger_flow():
    rng = np.random.default_rng(7)
    N, V = 96, 1400
    t = 2 * np.pi * np.arange(N) / N
    r = np.sqrt(rng.uniform(0, 0.97, V - N))
    a = rng.uniform(0, 2 * np.pi, V - N)
    pts = np.vstack([np.c_[np.cos(t), np.sin(t)], np.c_[r * np.cos(a), r * np.sin(a)]])
    tri = Delaunay(pts).simplices
    E = np.vstack([tri[:, [0, 1]], tri[:, [1, 2]], tri[:, [2, 0]]])
    E = np.unique(np.sort(E, 1), axis=0)
    arc = 12
    A = [(k) % N for k in range(-arc // 2, arc // 2)]
    B = [(N // 2 + k) % N for k in range(-arc // 2, arc // 2)]
    rows = np.r_[E[:, 0], E[:, 1], [V] * len(A), B]
    cols = np.r_[E[:, 1], E[:, 0], A, [V + 1] * len(B)]
    cap = np.r_[np.ones(2 * len(E)), np.full(len(A) + len(B), 10**6)].astype(np.int32)
    M = csr_matrix((cap, (rows, cols)), shape=(V + 2, V + 2))
    M.sum_duplicates()
    res = maximum_flow(M, V, V + 1)
    F = res.flow.tocoo()
    used = [(i, j) for i, j, f in zip(F.row, F.col, F.data) if f > 0 and i < V and j < V]
    fig, ax = plt.subplots(figsize=(10, 10))
    ax.set_facecolor("#0b0b1a")
    ang = np.arctan2(pts[tri].mean(1)[:, 1], pts[tri].mean(1)[:, 0])
    ax.add_collection(PolyCollection(pts[tri], facecolors=cm.twilight((ang + np.pi) /
                                     (2 * np.pi)), alpha=0.35,
                                     edgecolors="#ffffff22", linewidths=0.3))
    segs = [pts[[i, j]] for i, j in used]
    ax.add_collection(LineCollection(segs, colors=cm.spring(np.linspace(0, 1, len(segs))),
                                     linewidths=2.2))
    ax.scatter(*pts[A].T, c="#00f5ff", s=40, zorder=5, label="source arc")
    ax.scatter(*pts[B].T, c="#ffea00", s=40, zorder=5, label="antipodal sink arc")
    ax.set_aspect("equal")
    ax.set_axis_off()
    ax.legend(facecolor="#0b0b1a", labelcolor="white", loc="lower right")
    ax.set_title(f"Menger: {int(res.flow_value)} edge-disjoint paths between antipodal arcs\n"
                 "= min edge cut (max-flow / min-cut on a disk triangulation)", fontsize=14)
    fig.savefig(f"{OUT}/menger_flow_triangulation.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def torus_geodesics():
    R, r = 2.0, 0.8

    def rhs(_, y):  # geodesic equations on torus (u: around tube, v: around axis)
        u, v, du, dv = y
        rho = R + r * np.cos(u)
        return [du, dv, -(rho * np.sin(u) / r) * dv**2, 2 * r * np.sin(u) / rho * du * dv]

    fig = plt.figure(figsize=(11, 9))
    ax = fig.add_subplot(projection="3d")
    dark3d(ax)
    U, Vv = np.meshgrid(np.linspace(0, 2 * np.pi, 120), np.linspace(0, 2 * np.pi, 120))
    K = np.cos(U) / (r * (R + r * np.cos(U)))
    ax.plot_surface((R + r * np.cos(U)) * np.cos(Vv), (R + r * np.cos(U)) * np.sin(Vv),
                    r * np.sin(U), facecolors=cm.coolwarm(0.5 + K / (2 * np.abs(K).max())),
                    alpha=0.35, linewidth=0)
    for k, c in enumerate(cm.rainbow(np.linspace(0, 1, 9))):
        th = 0.15 + k * 0.17
        sol = solve_ivp(rhs, (0, 40), [0.3 * k, 0, np.sin(th) / r, np.cos(th) / R],
                        max_step=0.02)
        u, v = sol.y[0], sol.y[1]
        ax.plot((R + r * np.cos(u)) * np.cos(v), (R + r * np.cos(u)) * np.sin(v),
                r * np.sin(u), color=c, lw=1.4)
    ax.set_box_aspect((1, 1, 0.4))
    ax.view_init(40, 20)
    ax.set_title("Geodesics on a torus (genus 1), Clairaut-integrable flow\n"
                 "surface coloured by Gauss curvature K = cos u / (r(R + r cos u))",
                 fontsize=13)
    fig.savefig(f"{OUT}/torus_geodesic_flow.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    for f in (hemisphere, menger_flow, torus_geodesics, genus_surfaces):
        f()
        print("done", f.__name__, flush=True)
