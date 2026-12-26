#!/usr/bin/env python3
"""Geometric figures: open book, SO(3) obstruction, Euler tori, genus gallery, shortcuts."""
import os
import sys

import numpy as np
from matplotlib.cm import ScalarMappable
from matplotlib.colors import Normalize

from core import (L0, R, RES, Steiner, TWO_PI, arc, euler, hemisphere, load_json, loop, normalize,
                  page, quat, surface)
from render import (AQUA, BLUE, CYAN, GOLD, INK, INK2, MAT, ORANGE, PINK, plotter, plt, poly, save,
                    shot, show, smooth, stereo, style, tubeline)

S = np.linspace(0, TWO_PI, 240, endpoint=False)
RIM = tubeline(stereo(loop(S)), .022)


def gimbal(turn=0.):
    a = quat(2 * S, 0., 0.), quat(2 * S, np.pi, 0.)
    return [stereo(q, turn) for q in a]


def add_gimbal(p, turn=0., r=.016):
    for P, col in zip(gimbal(turn), (CYAN, PINK)):
        P = P[np.linalg.norm(P, axis=1) < 9]
        p.add_mesh(tubeline(P, r, closed=True), color=col, **MAT)


def open_book():
    p = plotter((1700, 1150), cam=((4.4, -5.6, 2.3), (.25, 0, .25), (0, 0, 1)), zoom=1.2)
    pages = np.linspace(-np.pi * .84, np.pi * .16, 7)
    cmap = plt.get_cmap("plasma")
    for i, ph in enumerate(pages):
        m = poly(stereo(hemisphere(64, ph)[0]), hemisphere(64, ph)[1])
        m = m.clip(normal=(.62, -.79, 0), origin=(.02, -.02, 0))
        p.add_mesh(m, color=cmap(.1 + .85 * i / 6)[:3], **dict(MAT, ambient=.32))
    p.add_mesh(RIM, color=GOLD, **MAT)
    add_gimbal(p)
    im = shot(p)
    fig, ax = plt.subplots(figsize=(13, 9))
    show(ax, im, "Great hemispheres of SU(2) bounded by the lifted Euler loop",
         "Gold: the loop α ∈ [0, 4π), β = π/2, γ = 0.  Cyan and pink: gimbal lock, β = 0 and "
         "β = π.  Each of the seven pages has area exactly 2π (unit S³).\n"
         "Stereographic projection, front half cut away. Both gimbal circles pierce every page.")
    save(fig, "01_open_book")


def so3_obstruction():
    fig = plt.figure(figsize=(14, 5.8))
    gs = fig.add_gridspec(1, 2, width_ratios=[1, 1.15], wspace=.12)
    p = plotter((1000, 900), cam=((8.5, -9.5, 5.5), (0, 0, 0), (0, 0, 1)), zoom=1.1)
    import pyvista as pv
    p.add_mesh(pv.Sphere(radius=np.pi, theta_resolution=80, phi_resolution=80), color="#5a6be0",
               opacity=.16, smooth_shading=True)
    for b, col in ((0., CYAN), (np.pi / 4, GOLD), (np.pi / 2, PINK)):
        q = quat(np.linspace(0, TWO_PI, 700), b, 0.)
        q = q * np.where(q[:, :1] < 0, -1, 1)
        ang = 2 * np.arccos(np.clip(q[:, 0], -1, 1))
        ax_ = q[:, 1:] / np.maximum(np.linalg.norm(q[:, 1:], axis=1, keepdims=True), 1e-9)
        P = ax_ * ang[:, None]
        cut = np.where(np.linalg.norm(np.diff(P, axis=0), axis=1) > 1)[0]
        for seg in np.split(P, cut + 1):
            if len(seg) > 3:
                p.add_mesh(tubeline(seg, .05, closed=False), color=col, **MAT)
        for e in cut:
            for z in (P[e], P[e + 1]):
                p.add_mesh(pv.Sphere(radius=.14, center=z), color=col, **MAT)
    ax = fig.add_subplot(gs[0])
    show(ax, shot(p), "The loop in SO(3) leaves the ball once",
         "Ball of radius π, opposite boundary points identified (dots).\n"
         "β₀ = 0 (cyan), π/4 (gold), π/2 (pink): one exit each, so none is contractible.")
    ax = fig.add_subplot(gs[1])
    t = np.linspace(0, 2 * TWO_PI, 500)
    ax.plot(t, np.cos(t / 2), color=BLUE)
    ax.axvspan(0, TWO_PI, color=ORANGE, alpha=.13, lw=0)
    ax.plot([TWO_PI, 2 * TWO_PI], [-1, 1], "o", ms=9, color=GOLD, mec=ax.get_facecolor(), mew=2,
            zorder=5)
    ax.annotate("one turn in SO(3): the lift ends at −q\nclass 1 in H₁(SO(3); ℤ/2) = ℤ/2:\n"
                "no surface at all bounds the loop", (TWO_PI, -1), (TWO_PI, -1.12), color=INK, ha="center", va="top",
                fontsize=10.5)
    ax.annotate("two turns: the lift closes\nin SU(2) = S³, great circle", (2 * TWO_PI, 1),
                (4 * np.pi + .3, 1.12), color=INK, fontsize=10.5, ha="right", va="bottom")
    ax.set_xticks([0, np.pi, TWO_PI, 3 * np.pi, 2 * TWO_PI], ["0", "π", "2π", "3π", "4π"])
    ax.set_xlabel("α")
    ax.set_ylabel("⟨q(α), q(0)⟩ on the unit S³")
    ax.set_ylim(-1.75, 1.5)
    ax.set_yticks([-1, 0, 1])
    ax.set_title("Why the search has to move to the double cover")
    save(fig, "02_so3_obstruction")


def tori():
    ex = load_json("exact")
    fig = plt.figure(figsize=(14.5, 5.6))
    gs = fig.add_gridspec(1, 3, width_ratios=[1.35, 1, 1], wspace=.3)
    p = plotter((1050, 900), cam=((5.6, -6.2, 5.2), (0, 0, 0), (0, 0, 1)), zoom=1.2)
    cmap = plt.get_cmap("plasma")
    # rotate the picture so that beta = 0 is the unit circle and the tori are round
    def st(q):
        w, x, y, z = np.moveaxis(q, -1, 0)
        return np.stack([w, z, x], -1) / (1.0001 - y)[..., None]
    n = 120
    bs = np.array([.12, .3, .5, .72, .95])
    for i, b in enumerate(bs * np.pi / 2 * 1.05):
        u = np.linspace(0, TWO_PI * .72, n)          # leave a wedge open
        v = np.linspace(0, TWO_PI, n)
        A, C = np.meshgrid(u, v, indexing="ij")
        P = st(quat(A + C, b, A - C))
        idx = np.arange(n * n).reshape(n, n)
        a_, b_, c_, d_ = idx[:-1, :-1], idx[1:, :-1], idx[1:, 1:], idx[:-1, 1:]
        F = np.concatenate([np.stack([a_, b_, c_], -1).reshape(-1, 3),
                            np.stack([a_, c_, d_], -1).reshape(-1, 3)])
        p.add_mesh(poly(P.reshape(-1, 3), F), color=cmap(b / np.pi * 1.7)[:3], **MAT)
    p.add_mesh(tubeline(st(quat(2 * S, 0., 0.)), .03), color=CYAN, **MAT)
    P = st(loop(S))
    p.add_mesh(tubeline(P, .03), color=GOLD, **MAT)
    ax = fig.add_subplot(gs[0])
    show(ax, shot(p), "Tori β = β₀ closing down on gimbal lock",
         "Cyan: β = 0.  Gold: the boundary loop,\na (1, 1) curve on the torus β₀ = π/2.")
    ax = fig.add_subplot(gs[1])
    T = ex["tori"]
    ax.plot([t["beta0"] for t in T], [t["exact"] for t in T], color=BLUE, label="2π² sin β₀")
    ax.plot([t["beta0"] for t in T], [t["area"] for t in T], "o", ms=6, color=ORANGE,
            label="triangulated torus")
    ax.axhline(TWO_PI, color=INK2, lw=1)
    ax.text(np.pi / 2, TWO_PI + .4, "hemisphere 2π", ha="center", color=INK2, fontsize=10)
    ax.set_xticks([0, np.pi / 2, np.pi], ["0", "π/2", "π"])
    ax.set_xlabel("β₀")
    ax.set_ylim(0, 23)
    ax.set_title("Torus area")
    ax.legend(loc="upper center", ncol=1, fontsize=9.5)
    ax = fig.add_subplot(gs[2])
    ax.semilogy(ex["condition"]["beta"], ex["condition"]["cond"], color=BLUE)
    ax.set_xticks([0, np.pi / 2, np.pi], ["0", "π/2", "π"])
    ax.set_xlabel("β")
    ax.set_title("Condition number of the Euler metric")
    save(fig, "03_euler_tori")


def load_mesh(name):
    z = np.load(os.path.join(RES, "meshes", name + ".npz"))
    return normalize(z["V"].astype(float)), z["F"], z["rim"], z["lam"]


def draw(V, F, rim, size=(760, 640), times=2, zoom=1.3, turn=0.):
    V, F, rim = smooth(V, F, rim, times)
    p = plotter(size, cam=((2.6, -3.4, 2.5), (0, 0, .42), (0, 0, 1)), zoom=zoom)
    m = poly(stereo(V, turn), F)
    m["b"] = euler(V)[1]
    p.add_mesh(m, scalars="b", cmap="plasma", clim=(0, np.pi), show_scalar_bar=False,
               **dict(MAT, smooth_shading=True))
    p.add_mesh(RIM, color=GOLD, **MAT)
    return shot(p)


def genus_gallery():
    names = [("handle1", "One handle, genus 1"), ("handle2", "Two handles, genus 2"),
             ("handle3", "Three handles, genus 3"), ("torus1", "Euler torus, genus 1")]
    res = {(r["kind"], r["metric"]): r for r in load_json("optimize")}
    fig, ax = plt.subplots(2, 4, figsize=(17, 7.6), gridspec_kw=dict(wspace=.04, hspace=.02))
    for j, (k, lab) in enumerate(names):
        r = res[(k, "round")]
        V, F, rim = surface(k, 12)
        z = .95 if k != "torus1" else .5
        kw = dict(times=2, zoom=z)
        show(ax[0, j], draw(V, F, rim, **kw), lab,
             f"start: area = {r['start']['area'] / TWO_PI:.3f} × 2π")
        V, F, rim, _ = load_mesh(f"{k}_round")
        show(ax[1, j], draw(V, F, rim, times=2, zoom=.95), "",
             f"after descent: {r['final']['area'] / TWO_PI:.4f} × 2π")
    cb = fig.colorbar(ScalarMappable(Normalize(0, np.pi), "plasma"), ax=ax, shrink=.6, pad=.015)
    cb.set_ticks([0, np.pi / 2, np.pi], labels=["0", "π/2", "π"])
    cb.set_label("Euler angle β", color=INK2)
    fig.suptitle("In the round metric, descent shrinks every handle back towards the hemisphere",
                 fontsize=16, fontweight="bold", y=.98)
    save(fig, "04_genus_gallery")


def shortcuts():
    """The hemisphere in a squashed metric looks cheaper than 2 pi, but antipodes get closer."""
    from core import evaluate
    fig, ax = plt.subplots(1, 3, figsize=(16, 5), gridspec_kw=dict(wspace=.04))
    cases = [((1, 1, 1), "Round metric λ = (1, 1, 1)"), ((1, .7, 1), "Squashed λ = (1, 0.7, 1)"),
             ((1, .5, .5), "Squashed λ = (1, 0.5, 0.5)")]
    for a, (lam, lab) in zip(ax, cases):
        V, F, rim = hemisphere(32, 0.)
        St = Steiner(V, F, 3)
        lam = np.array(lam, float)
        d, pred = St.distances(V, lam, rim[::8], pred=True)
        n = len(rim)
        p = plotter((900, 800), cam=((2.4, -3.2, 2.9), (0, 0, .38), (0, 0, 1)), zoom=1.18)
        m = poly(stereo(V), F)
        m["d"] = d[0][:len(V)] / np.pi
        p.add_mesh(m, scalars="d", cmap="viridis", clim=(0, 1), show_scalar_bar=False, **MAT)
        p.add_mesh(RIM, color=GOLD, **MAT)
        P = V[F]
        for i in range(0, n // 16):
            i0 = i
            tgt = rim[(i0 * 8 + n // 2) % n]
            if d[i0, tgt] > np.pi * .97:
                continue
            ed = St.path_edges(pred[i0], rim[i0 * 8], tgt)
            mid = np.einsum("nc,nci->ni", (St.D[ed] * 0 + 1 / 3), P[St.T[ed]])
            pts = stereo(normalize(np.r_[V[rim[i0 * 8]][None], mid[::-1], V[tgt][None]]))
            sm = pts
            for _ in range(60):          # draw the zig-zag through triangle centres smoothly
                sm = np.r_[sm[:1], (sm[:-2] + 2 * sm[1:-1] + sm[2:]) / 4, sm[-1:]]
            p.add_mesh(tubeline(normalize(sm) * 1.004, .011, closed=False), color=ORANGE, **MAT)
        e = evaluate(V, F, rim, lam, times=0, k=3)
        show(a, shot(p), lab, f"area = {e['area'] / TWO_PI:.3f} × 2π\n"
             f"shortest rim distance ratio m = {e['m']:.3f}\nρ = area / (2π m²) = {e['rho']:.3f}")
    cb = fig.colorbar(ScalarMappable(Normalize(0, 1), "viridis"), ax=ax, shrink=.7, pad=.015)
    cb.set_label("distance from one rim point / π", color=INK2)
    fig.suptitle("Squashing makes the hemisphere cheaper, and opens shortcuts (orange) that "
                 "cost more than it saves", fontsize=15, fontweight="bold", y=1.0)
    save(fig, "05_shortcuts")


def crofton():
    ex = load_json("exact")["crofton"]
    fig = plt.figure(figsize=(14.5, 5.8))
    gs = fig.add_gridspec(1, 2, width_ratios=[1, 1.1], wspace=.12)
    V, F, rim = smooth(*surface("handle2", 12), 2)
    p = plotter((1050, 900), cam=((2.9, -3.4, 2.2), (0, 0, .4), (0, 0, 1)), zoom=1.05)
    m = poly(stereo(V), F)
    m["b"] = euler(V)[1]
    p.add_mesh(m, scalars="b", cmap="plasma", clim=(0, np.pi), show_scalar_bar=False, **MAT)
    p.add_mesh(RIM, color=GOLD, **MAT)
    rng = np.random.default_rng(5)
    k = 0
    while k < 9:
        q = np.linalg.qr(rng.normal(size=(4, 2)))[0].T
        P = stereo(np.cos(S)[:, None] * q[0] + np.sin(S)[:, None] * q[1])
        if np.linalg.norm(P, axis=1).max() < 3.2:
            p.add_mesh(tubeline(P, .012), color=[CYAN, PINK, "#7dff9b"][k % 3], **MAT)
            k += 1
    show(fig.add_subplot(gs[0]), shot(p), "Great circles all link the rim",
         "Genus-2 filling with nine random great circles of S³.")
    ax = fig.add_subplot(gs[1])
    lab = {"disk": "hemisphere", "handle2": "two handles", "torus1": "# Euler torus"}
    for i, (kd, col) in enumerate(zip(lab, (BLUE, ORANGE, AQUA))):
        c = np.array(ex[kd]["counts"] + [0] * 10)[:10] / 3000
        x = np.arange(10)
        ax.bar(x + (i - 1) * .27, c, .24, color=col, label=f"{lab[kd]}: mean "
               f"{ex[kd]['mean']:.3f}, area {ex[kd]['area_over_2pi']:.3f} × 2π")
    ax.set_xticks(range(10))
    ax.set_xlabel("intersections of a random great circle with the filling")
    ax.set_ylabel("share of 3,000 circles")
    ax.set_title("Always odd, so at least 1, so area ≥ 2π")
    ax.grid(axis="x", visible=False)
    ax.legend(loc="upper right")
    save(fig, "06_crofton")


ALL = dict(open_book=open_book, so3=so3_obstruction, tori=tori, gallery=genus_gallery,
           shortcuts=shortcuts, crofton=crofton)

if __name__ == "__main__":
    style()
    for name in sys.argv[1:] or ALL:
        ALL[name]()
