"""Figures, 3D models and results.json for visualizations/systolic_core."""

import json
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.colors import LightSource, LinearSegmentedColormap
from mpl_toolkits.mplot3d.art3d import Poly3DCollection
from skimage.measure import marching_cubes

sys.path.insert(0, str(Path(__file__).parent))
import core as C  # noqa: E402

OUT = Path(__file__).resolve().parents[2] / "visualizations" / "systolic_core"
BLUE, ORANGE, AQUA, YELLOW, MAGENTA = "#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4"
VIOLET, RED, INK, MUTED, SURF = "#4a3aa7", "#e34948", "#0b0b0b", "#52514e", "#fcfcfb"
plt.rcParams.update({
    "figure.facecolor": SURF, "axes.facecolor": SURF, "savefig.facecolor": SURF,
    "text.color": INK, "axes.labelcolor": MUTED, "xtick.color": MUTED, "ytick.color": MUTED,
    "axes.edgecolor": "#c9c8c3", "axes.spines.top": False, "axes.spines.right": False,
    "font.size": 12, "axes.titlesize": 14, "axes.titleweight": "bold", "savefig.dpi": 240,
})


def save(fig, name):
    fig.savefig(OUT / name, bbox_inches="tight")
    plt.close(fig)


def fig_ratios():
    rows = [("Hebda / Burago–Zalgaller: every closed surface, g≥1", C.SIGMA_HEBDA, BLUE),
            ("Gromov: every aspherical surface", C.SIGMA_GROMOV, BLUE),
            ("Loewner √3/2: torus, and all K≤0 surfaces", C.SIGMA_LOEWNER, AQUA),
            ("Bavard 2√2/π: Klein bottle (non-orientable)", 2 * np.sqrt(2) / np.pi, AQUA),
            ("needed to break the 2.789 budget", C.sigma_needed(2.789), RED),
            ("M(3): best hyperbolic genus 3 (example)", C.SIGMA_M3, VIOLET),
            ("Klein quartic, hyperbolic (example)", C.SIGMA_KLEIN_QUARTIC, VIOLET)]
    fig, ax = plt.subplots(figsize=(11, 5))
    y = np.arange(len(rows))[::-1]
    ax.barh(y, [r[1] for r in rows], height=0.6, color=[r[2] for r in rows])
    for yi, r in zip(y, rows):
        ax.text(r[1] + 0.02, yi, f"{r[1]:.3f}", va="center", fontsize=11)
    ax.set_yticks(y, [r[0] for r in rows])
    ax.set_xlabel("systolic area  σ = Area / sys²")
    ax.set_title("Lower bounds (blue, green) sit below the σ the obstruction needs (red)")
    ax.set_xlim(0, 1.85)
    save(fig, "01_systolic_ratios.png")


def fig_budget():
    L = np.linspace(0, 2 * np.pi, 400)
    fig, axes = plt.subplots(1, 2, figsize=(14, 5.6), sharey=True)
    series = [("hyperbolic M(3), σ=1.584", C.SIGMA_M3, VIOLET),
              ("Loewner, σ=0.866 (if K≤0)", C.SIGMA_LOEWNER, AQUA),
              ("Gromov, σ=0.75", C.SIGMA_GROMOV, BLUE)]
    for ax, cap, title in [(axes[0], "flat_naive", "As pasted: flat cap, systole assumed kept"),
                           (axes[1], "hemisphere", "Repaired: hemisphere cap (keeps systole)")]:
        for lab, s, col in series:
            ax.plot(L, C.core_area_bound(s, length=L, cap=cap), color=col, lw=2.5, label=lab)
        ax.axhline(2.789, color=RED, lw=1.5, ls="--")
        ax.text(0.05, 2.86, "quoted budget 2.789", color=INK, fontsize=10)
        ax.axhline(C.budget_hemisphere_collar(), color=ORANGE, lw=1.5, ls=":")
        ax.text(0.05, 1.07, "budget 0.996", fontsize=10)
        ax.axvline(C.L_INNER, color="#c9c8c3", lw=1)
        ax.text(C.L_INNER + 0.07, 5.1, "L = 2π cos 1", fontsize=10, color=MUTED)
        ax.set_title(title)
        ax.set_xlabel("waist length L")
        ax.set_ylim(0, 5.5)
    axes[0].set_ylabel("lower bound on core area  (c = 1/2)")
    axes[0].legend(frameon=False, loc="upper left", bbox_to_anchor=(0, 0.92))
    save(fig, "02_area_budget.png")


def fig_heatmap():
    c = np.linspace(0.2, 0.8, 400)
    s = np.linspace(0.5, 1.7, 400)
    cc, ss = np.meshgrid(c, s)
    cmap = LinearSegmentedColormap.from_list("v", ["#eef4fc", "#2a78d6", "#4a3aa7", "#1a0f4d"])
    fig, axes = plt.subplots(1, 2, figsize=(14, 5.4), sharey=True, layout="constrained")
    for ax, cap, title in [(axes[0], "flat_naive", "Pasted bound"),
                           (axes[1], "hemisphere", "Repaired bound")]:
        a = C.core_area_bound(ss, c=cc, cap=cap)
        im = ax.pcolormesh(cc, ss, a, cmap=cmap, vmin=0, vmax=8, shading="auto", rasterized=True)
        cs = ax.contour(cc, ss, a, levels=[C.budget_hemisphere_collar(), 2.789],
                        colors=[YELLOW, RED], linewidths=2.5)
        ax.clabel(cs, fmt={cs.levels[0]: "0.996", cs.levels[1]: "2.789"}, fontsize=10)
        for val, lab in [(C.SIGMA_LOEWNER, "σ = √3/2"), (C.SIGMA_M3, "σ = 1.584")]:
            ax.axhline(val, color="white", lw=1, ls="--")
            ax.text(0.205, val + 0.015, lab, color=INK, fontsize=10)
        ax.axvline(0.5, color="white", lw=1)
        ax.set_title(title)
        ax.set_xlabel("routing constant c  (sys ≥ c·L)")
    axes[0].set_ylabel("systolic area σ")
    fig.colorbar(im, ax=axes, label="forced core area", shrink=0.9)
    save(fig, "03_c_sigma_map.png")


def fig_rays():
    fig = plt.figure(figsize=(15, 7))
    am = C.alpha_max()
    alphas = np.radians(np.arange(-80, 81, 8))
    colors = plt.cm.turbo(np.linspace(0.05, 0.95, len(alphas)))
    ax = fig.add_subplot(121)
    ax.add_patch(plt.Circle((0, 0), 1, fill=False, color=INK, lw=2))
    ax.add_patch(plt.Circle((0, 0), C.COS1, color=VIOLET, alpha=0.25))
    p = np.array([-1.0, 0.0])
    for al, col in zip(alphas, colors):
        d = np.array([np.cos(al), np.sin(al)])
        hit = abs(al) <= am
        t = (np.cos(al) - np.sqrt(C.COS1**2 - np.sin(al)**2)) if hit else 2 * np.cos(al)
        q = p + t * d
        ax.plot(*zip(p, q), color=col, lw=2.4 if not hit else 1.6)
        ax.plot(*q, "o", color=col, ms=5)
    ax.text(0, 0, "handle core\nr = cos 1", ha="center", va="center", fontsize=12)
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_title("Flat collar: chords past 32.7° are shortcuts")
    ax = fig.add_subplot(122, projection="3d", computed_zorder=False)
    u, v = np.meshgrid(np.linspace(0, 2 * np.pi, 90), np.linspace(0, np.pi / 2, 30))
    X, Y, Z = np.cos(u) * np.sin(v), np.sin(u) * np.sin(v), np.cos(v)
    fc = np.where((np.sin(v) < C.COS1)[..., None], [0.29, 0.23, 0.65, 0.55], [0.8, 0.88, 0.97, .5])
    ax.plot_surface(X, Y, Z, facecolors=fc, rstride=1, cstride=1, linewidth=0, shade=False)
    for al, col in zip(alphas, colors):
        t = np.linspace(0, np.pi, 300)
        if abs(al) <= am:
            r = np.hypot(np.cos(t), np.sin(t) * np.sin(al))
            t = t[:np.argmax(r <= C.COS1) + 1]
        ax.plot(-np.cos(t), np.sin(t) * np.sin(al), np.sin(t) * np.cos(al), color=col, lw=2.2)
    ax.view_init(42, -68)
    ax.set_box_aspect((2, 2, 1), zoom=1.35)
    ax.axis("off")
    ax.set_title("Spherical collar: rays missing the core have length exactly π")
    save(fig, "04_collar_rays.png")


def fig_defect():
    a = np.linspace(0, np.pi / 2, 500)
    am = C.alpha_max()
    fig, ax = plt.subplots(figsize=(11, 5.4))
    deg = np.degrees(a)
    ax.plot(deg, C.boundary_distance(a), color=BLUE, lw=2.5,
            label="distance along the rim  π − 2α")
    ax.plot(deg, C.flat_chord(a), color=ORANGE, lw=2.5, label="flat chord  2 cos α")
    m = a >= am
    ax.fill_between(deg[m], C.flat_chord(a[m]), C.boundary_distance(a[m]), color=RED, alpha=0.3,
                    label="shortcut no core can see")
    ax.axvline(np.degrees(am), color=VIOLET, ls="--")
    ax.text(np.degrees(am) + 1, 2.6, f"core reaches rays up to α = {np.degrees(am):.1f}°")
    ax.set_xlabel("entry angle α from the inward normal (degrees)")
    ax.set_ylabel("length")
    ax.set_title("A flat collar shortcuts on its own: 2 sin β < 2β")
    ax.legend(frameon=False, loc="lower left", fontsize=10)
    ax.set_ylim(0, 3.3)
    save(fig, "05_shortcut_defect.png")


def fig_hex():
    fig, ax = plt.subplots(figsize=(9, 7))
    a, b = np.array([1, 0]), np.array([0.5, np.sqrt(3) / 2])
    cols = [BLUE, AQUA, YELLOW, MAGENTA]
    for i in range(-1, 3):
        for j in range(-1, 3):
            o = i * a + j * b
            ax.add_patch(plt.Polygon([o, o + a, o + a + b, o + b], fc=cols[(i + 2 * j) % 4],
                                     alpha=0.55, ec=SURF, lw=2))
            ax.plot(*o, "o", color=INK, ms=4)
    for v, col, lab in [(a, RED, "a"), (b, VIOLET, "b"), (b - a, ORANGE, "b − a")]:
        s = a if lab == "b − a" else np.zeros(2)
        ax.annotate("", s + v, s, arrowprops=dict(arrowstyle="->", color=col, lw=3.5))
        ax.text(*(s + 0.55 * v + [0.03, 0.04]), lab, fontsize=14, weight="bold")
    ax.set_aspect("equal")
    ax.autoscale()
    ax.axis("off")
    ax.set_title("Flat hexagonal torus: K = 0 and Area/sys² = 0.866 < 1")
    save(fig, "06_hexagonal_torus.png")


def genus3_mesh(n=220):
    """Unit hemisphere with three handle arches: genus 3, one boundary circle (the equator)."""
    lo, hi = -1.25, 1.25
    h = (hi - lo) / (n - 1)
    x = np.linspace(lo, hi, n)
    z = np.arange(0, 1.55, h)
    X, Y, Z = np.meshgrid(x, x, z, indexing="ij")
    f = np.sqrt(X**2 + Y**2 + Z**2) - 1.0
    for k in range(3):
        phi = 2 * np.pi * k / 3 + np.pi / 2
        ct, st = np.cos(0.48), np.sin(0.48)                       # tilt of the handle's foot
        nrm = np.array([st * np.cos(phi), st * np.sin(phi), ct])
        e1 = np.array([ct * np.cos(phi), ct * np.sin(phi), -st])
        e2 = np.cross(nrm, e1)
        P = np.stack([X, Y, Z], -1) - 0.99 * nrm
        u, w, v = P @ e1, P @ nrm, P @ e2
        tor = np.sqrt((np.hypot(u, w) - 0.23)**2 + v**2) - 0.065
        f = np.minimum(f, tor)
    V, F, _, _ = marching_cubes(f, 0.0, spacing=(h, h, h))
    return V + [lo, lo, 0.0], F


def topology(V, F):
    E = np.sort(np.concatenate([F[:, [0, 1]], F[:, [1, 2]], F[:, [2, 0]]]), axis=1)
    E, count = np.unique(E, axis=0, return_counts=True)
    bnd = E[count == 1]
    parent = {}

    def find(i):
        while parent.setdefault(i, i) != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for i, j in bnd:
        parent[find(i)] = find(j)
    loops = len({find(i) for i in bnd.ravel()})
    used = len(np.unique(F))
    chi = used - len(E) + len(F)
    area = 0.5 * np.linalg.norm(np.cross(V[F[:, 1]] - V[F[:, 0]], V[F[:, 2]] - V[F[:, 0]]),
                                axis=1).sum()
    return {"vertices": used, "faces": len(F), "euler": int(chi), "boundary_loops": loops,
            "genus": int((2 - chi - loops) // 2), "area": float(area),
            "boundary_length": float(np.linalg.norm(V[bnd[:, 0]] - V[bnd[:, 1]], axis=1).sum())}


def vertex_colors(V):
    r = np.linalg.norm(V, axis=1)
    out = np.tile(matplotlib.colors.to_rgb(BLUE), (len(V), 1))
    out[(V[:, 2] > np.sin(1.0))] = matplotlib.colors.to_rgb(AQUA)
    out[r > 1.008] = matplotlib.colors.to_rgb(ORANGE)
    out[V[:, 2] < 0.06] = matplotlib.colors.to_rgb(MAGENTA)
    return out


def write_models(V, F):
    col = (vertex_colors(V) * 255).astype(np.uint8)
    head = (f"ply\nformat binary_little_endian 1.0\nelement vertex {len(V)}\n"
            "property float x\nproperty float y\nproperty float z\n"
            "property uchar red\nproperty uchar green\nproperty uchar blue\n"
            f"element face {len(F)}\nproperty list uchar int vertex_indices\nend_header\n")
    vt = np.empty(len(V), dtype=[("p", "<f4", 3), ("c", "u1", 3)])
    vt["p"], vt["c"] = V, col
    ft = np.empty(len(F), dtype=[("n", "u1"), ("i", "<i4", 3)])
    ft["n"], ft["i"] = 3, F
    (OUT / "models" / "genus3_filling.ply").write_bytes(head.encode() + vt.tobytes() + ft.tobytes())
    st = np.zeros(len(F), dtype=[("n", "<f4", 3), ("v", "<f4", (3, 3)), ("a", "<u2")])
    st["v"] = V[F]
    (OUT / "models" / "genus3_filling.stl").write_bytes(
        b"\0" * 80 + np.uint32(len(F)).tobytes() + st.tobytes())


def fig_model(V, F):
    cols = vertex_colors(V)[F].mean(axis=1)
    nrm = np.cross(V[F[:, 1]] - V[F[:, 0]], V[F[:, 2]] - V[F[:, 0]])
    nrm /= np.linalg.norm(nrm, axis=1)[:, None] + 1e-15
    lit = LightSource(azdeg=315, altdeg=45).shade_normals(nrm, fraction=1.0)
    lit = 0.45 + 0.65 * (lit - lit.min()) / np.ptp(lit)
    fc = np.clip(cols * lit[:, None], 0, 1)
    fig = plt.figure(figsize=(16, 7.5), facecolor="#12122a")
    for i, (el, az) in enumerate([(32, -60), (89, -90)]):
        ax = fig.add_subplot(1, 2, i + 1, projection="3d", facecolor="#12122a")
        ax.add_collection3d(Poly3DCollection(V[F], facecolors=fc, edgecolors=fc, linewidths=0.15))
        ax.set_xlim(-1.1, 1.1)
        ax.set_ylim(-1.1, 1.1)
        ax.set_zlim(0, 1.4)
        ax.set_box_aspect((2.2, 2.2, 1.4), zoom=1.45 if i == 0 else 1.25)
        ax.view_init(el, az)
        ax.axis("off")
    fig.subplots_adjust(0, 0, 1, 0.93, 0, 0)
    fig.suptitle("A genus-3 filling of the circle: rim · collar · cap · three handles "
                 "(illustrative shape, not a counterexample)", color="white", fontsize=15)
    fig.savefig(OUT / "00_genus3_model.png", dpi=240, facecolor=fig.get_facecolor())
    plt.close(fig)


def main():
    (OUT / "models").mkdir(parents=True, exist_ok=True)
    C.self_check()
    V, F = genus3_mesh(150)
    topo = topology(V, F)
    assert topo["genus"] == 3 and topo["boundary_loops"] == 1, topo
    assert topo["area"] > 2 * np.pi
    write_models(V, F)
    fig_model(V, F)
    fig_ratios()
    fig_budget()
    fig_heatmap()
    fig_rays()
    fig_defect()
    fig_hex()
    res = {**C.results(), "mesh": topo}
    (OUT / "results.json").write_text(json.dumps(res, indent=2) + "\n")
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
