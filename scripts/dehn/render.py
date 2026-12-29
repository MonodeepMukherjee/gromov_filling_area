"""Figures for visualizations/dehn. Usage: render.py [phase|dehn|domes|landscape|lp|polygons|gif ...]"""
import json
import os
import sys

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import PolyCollection
from matplotlib.colors import LinearSegmentedColormap

HERE = os.path.dirname(os.path.abspath(__file__))
RES, VIS = (os.path.join(HERE, "..", "..", d, "dehn") for d in ("results", "visualizations"))
J = json.load(open(os.path.join(RES, "dehn_data.json")))
D = np.load(os.path.join(RES, "dehn_data.npz"))
SHARP, PROVED, EUCLID = (J["constants"][k] for k in ("sharp", "proved_any_genus", "euclid"))
BG, INK, DIM, GRID = "#12131a", "#f0f0f2", "#a5a7b4", "#2b2d3a"
BLUE, ORANGE, AQUA = "#338ced", "#e76624", "#00a888"
SEQ = LinearSegmentedColormap.from_list("blue", ["#143a6b", "#1b64be", "#519ced", "#cce3fd"])
plt.rcParams.update({
    "figure.facecolor": BG, "axes.facecolor": BG, "savefig.facecolor": BG, "text.color": INK,
    "axes.labelcolor": INK, "xtick.color": DIM, "ytick.color": DIM, "axes.edgecolor": GRID,
    "font.size": 13, "axes.spines.top": False, "axes.spines.right": False, "axes.titlesize": 16,
    "axes.titlelocation": "left", "legend.frameon": False})


def save(fig, name):
    fig.savefig(os.path.join(VIS, name), dpi=300)
    plt.close(fig)
    print("wrote", name, flush=True)


def phase():
    fig, ax = plt.subplots(figsize=(16, 10.5), constrained_layout=True)
    C = np.linspace(0, .27, 1200)
    top = 1.045
    conj = np.minimum(np.sqrt(C / SHARP), top)
    prov = np.minimum(np.sqrt(C / PROVED), top)
    ax.fill_between(C, np.minimum(prov, 1), top, color="#7a2230", alpha=.55, lw=0)
    ax.fill_between(C, np.minimum(conj, 1), np.minimum(prov, 1), color="#f2c14e", lw=0)
    R = D["random"]
    eff = R[:, 1] ** 2 * SHARP / R[:, 0]
    o = np.argsort(eff)
    keep = o[R[o, 0] < .27]
    sc = ax.scatter(R[keep, 0], R[keep, 1], c=eff[keep], cmap=SEQ, s=9, alpha=.75, lw=0, vmin=0, vmax=1)
    fam = {k: np.array([r[1:] for r in J["families"] if r[0] == k]) for k in ("sphere", "hyperbolic", "cone")}
    for k, col, lab in (("sphere", ORANGE, "round spherical caps"), ("hyperbolic", AQUA, "hyperbolic discs"),
                        ("cone", "#e24d8b", "flat cones")):
        f = fam[k]
        f = f[(f[:, 1] < .27)]
        ax.plot(f[:, 1], f[:, 2], color=col, lw=3.2, label=lab, solid_capstyle="round")
    ax.plot(C[C <= SHARP], np.sqrt(C[C <= SHARP] / SHARP), color=INK, lw=2.4,
            label=r"$C=\delta^2/2\pi$: sharp for discs, conjectured for every genus")
    L = np.array([[s["area"] / (4 * np.pi**2), s["delta"]] for s in J["lp"]])
    ax.scatter(L[:, 0], L[:, 1], s=60, color=INK, edgecolor=BG, lw=1.5, zorder=5,
               label="linear programme: cheapest rotational disc")
    ax.axvline(EUCLID, color=DIM, lw=1.2, ls=(0, (5, 4)))
    ax.text(EUCLID + .0015, .03, "$1/4\\pi$: below this at large scale,\nthe space is hyperbolic (Wenger)", color=DIM)
    for x, y, t, dx, dy in ((EUCLID, 2 / np.pi, "flat disc", .012, -.075), (SHARP, 1, "round hemisphere", .012, .022)):
        ax.scatter([x], [y], s=170, color="#ffd866", edgecolor=BG, lw=2, zorder=6)
        ax.annotate(t, (x, y), (x + dx, y + dy), color=INK, fontsize=15,
                    arrowprops=dict(arrowstyle="-", color=DIM))
    ax.text(.012, .80, "FORBIDDEN IN EVERY GENUS\n$C<0.1527\\,\\delta^2$, proved in Lean\nfor oriented surfaces", fontsize=16)
    i = .9
    ax.annotate("open for genus ≥ 2:\nonly this sliver is left", (i**2 * (SHARP + PROVED) / 2, i), (.165, .70),
                fontsize=15, color="#f2c14e", arrowprops=dict(arrowstyle="-", color="#f2c14e", lw=1.5))
    ax.set(xlim=(0, .27), ylim=(0, top), xlabel=r"Dehn constant  $C$ = area / length²",
           ylabel=r"shortcut factor  $\delta=\min\ d(a,b)\,/\,d_{\rm loop}(a,b)$")
    ax.set_title("How cheaply can a loop be filled if its shortcuts save at most a factor δ?", fontsize=21, pad=14)
    ax.grid(color=GRID, lw=.6)
    ax.set_axisbelow(True)
    ax.legend(loc="lower right", fontsize=13)
    cb = fig.colorbar(sc, ax=ax, pad=.01, fraction=.03)
    cb.set_label(r"6,000 random rotational discs: share of the bound reached, $\delta^2/2\pi C$")
    cb.solids.set_alpha(1)
    cb.outline.set_visible(False)
    save(fig, "01_phase_diagram.png")


def dehn():
    fig, (a, b) = plt.subplots(1, 2, figsize=(18, 8.5), constrained_layout=True, width_ratios=(1.35, 1))
    l = np.linspace(.02, 5 * np.pi, 800)
    s = 2 * np.pi * np.sin(np.linspace(.01, np.pi / 2, 600))
    a.plot(l / np.pi, np.full_like(l, EUCLID), color=BLUE, lw=3.5)
    a.plot(s / np.pi, (2 * np.pi - np.sqrt(4 * np.pi**2 - s**2)) / s**2, color=ORANGE, lw=3.5)
    a.plot(l / np.pi, (np.sqrt(4 * np.pi**2 + l**2) - 2 * np.pi) / l**2, color=AQUA, lw=3.5)
    a.fill_between(l / np.pi, PROVED, SHARP, color="#f2c14e", alpha=.8, lw=0)
    a.fill_between(l / np.pi, SHARP, .19, color="#1f5a50", alpha=.55, lw=0)
    a.text(2.25, .171, "length-ℓ loops without shortcuts are possible here", fontsize=14)
    a.text(2.25, .1465, "below 0.1527 every loop has a shortcut, any genus", fontsize=14)
    a.text(5.05, (PROVED + SHARP) / 2, "open for\ngenus ≥ 2", color="#f2c14e", va="center")
    a.text(5.05, EUCLID, "plane", va="center")
    a.text(5.05, (np.sqrt(29) - 2) / 25 / np.pi, "hyperbolic\nplane", va="center")
    a.text(1.05, .098, "round sphere\nof radius 1", ha="right")
    a.scatter([2], [SHARP], s=150, color="#ffd866", edgecolor=BG, lw=2, zorder=5)
    a.annotate("great circle: no shortcuts,\nequality", (2, SHARP), (.35, .167), arrowprops=dict(arrowstyle="-", color=DIM))
    a.set(xlim=(0, 5.0), ylim=(0, .19), xlabel="length of the loop ℓ, in units of π", ylabel="Dehn function(ℓ) / ℓ²")
    a.set_title("Dehn functions against the shortcut threshold", fontsize=18)
    T = [t for t in J["lattice"] if t["n"] <= 7]     # the floor is proved up to n = 7
    n = np.array([t["n"] for t in T])
    b.bar(n - .2, [t["isometric_floor"] for t in T], .36, color=ORANGE, label="needed by a cycle without shortcuts, n(n−1)/2")
    b.bar(n + .2, [t["max_area"] for t in T], .36, color=BLUE, label="Dehn function of ℤ², ⌊n²/4⌋")
    for t in T:
        b.text(t["n"] - .2, t["isometric_floor"] + .4, t["isometric_floor"], ha="center")
        b.text(t["n"] + .2, t["max_area"] + .4, t["max_area"], ha="center")
    b.set(xlabel="half the cycle length n", ylabel="unit squares", xticks=n)
    b.set_title("The same test in the group ℤ²", fontsize=18)
    b.legend(loc="upper left")
    for x in (a, b):
        x.grid(axis="y", color=GRID, lw=.6)
        x.set_axisbelow(True)
    save(fig, "02_dehn_functions.png")


def dome(delta, m=22, width=.16, nr=150, nt=2400):
    """Hemisphere of radius delta with a frilled collar whose rim has length 2 pi (illustration)."""
    import pyvista as pv
    th = np.linspace(0, 2 * np.pi, nt + 1)
    ph = np.linspace(0, np.pi / 2, nr)
    X = [np.outer(delta * np.sin(ph), np.cos(th))]
    Y = [np.outer(delta * np.sin(ph), np.sin(th))]
    Z = [np.outer(delta * np.cos(ph), np.ones_like(th))]
    amps = np.linspace(0, 2, 4000)
    t = np.linspace(0, 2 * np.pi, 721)
    ln = np.array([np.mean(np.sqrt(delta**2 + (q * m * np.cos(m * t)) ** 2)) for q in amps])
    A = np.interp(1, ln, amps)
    s = np.linspace(0, 1, 46)[1:]
    r = delta + 0 * s
    X.append(np.outer(r, np.cos(th)) + np.outer(A * s, np.sin(m * th) * np.cos(th)))
    Y.append(np.outer(r, np.sin(th)) + np.outer(A * s, np.sin(m * th) * np.sin(th)))
    Z.append(np.outer(-width * s, np.ones_like(th)))
    g = pv.StructuredGrid(*(np.vstack(q) for q in (X, Y, Z)))
    d = np.concatenate([delta * ph, delta * np.pi / 2 + width * s])
    g["d"] = np.repeat(d[None], nt + 1, 0).ravel()
    lines = []
    for p in np.arange(0, 2 * np.pi, np.pi / 6):
        lines.append(np.c_[1.004 * delta * np.sin(ph) * np.cos(p), 1.004 * delta * np.sin(ph) * np.sin(p),
                           1.004 * delta * np.cos(ph)])
    for k in range(1, 6):
        q = k * np.pi / 12
        lines.append(1.004 * delta * np.c_[np.sin(q) * np.cos(t), np.sin(q) * np.sin(t), np.cos(q) + 0 * t])
    rim = np.c_[X[1][-1], Y[1][-1], Z[1][-1]]
    return g, lines, rim


def add_dome(p, delta):
    import pyvista as pv
    g, lines, rim = dome(delta)
    p.add_mesh(g, scalars="d", cmap="plasma", smooth_shading=True, show_scalar_bar=False, specular=.5,
               specular_power=25, clim=(0, np.pi / 2 + .16))
    for q in lines:
        p.add_mesh(pv.lines_from_points(q).tube(radius=.0035), color="white", opacity=.55)
    p.add_mesh(pv.lines_from_points(rim).tube(radius=.009), color="#ffd866", smooth_shading=True)


def domes():
    import pyvista as pv
    ds = (1.0, .85, .7, .55, .4, .25)
    ims = []
    for d in ds:
        p = pv.Plotter(off_screen=True, window_size=(1700, 1300))
        p.set_background(BG)
        add_dome(p, d)
        p.enable_anti_aliasing("ssaa")
        p.camera_position = [(0, -4.6, 2.3), (0, 0, .27), (0, 0, 1)]
        p.camera.zoom(1.38)
        ims.append(p.screenshot(return_img=True))
        p.close()
    fig, ax = plt.subplots(2, 3, figsize=(18, 11.4))
    fig.subplots_adjust(0, .07, 1, .88, 0, .09)
    for x, im, d in zip(ax.flat, ims, ds):
        x.imshow(im[60:])
        x.axis("off")
        x.text(.5, -.03, f"δ = {d:.2f}    area → {2*np.pi*d*d:.3f}    C → {d*d*SHARP:.4f}", transform=x.transAxes,
               ha="center", fontsize=16)
    fig.suptitle("Cheapest discs whose rim (yellow, always of length 2π) has no shortcut below the factor δ", fontsize=22, y=.96)
    fig.text(.5, .015, "A hemisphere of radius δ with a thin collar. Colour: distance from the pole. The frill is drawn wide "
             "to be visible; the area is the limit for a collar of width 0.", ha="center", color=DIM, fontsize=14)
    save(fig, "03_extremal_domes.png")


def gif():
    import pyvista as pv
    from PIL import Image, ImageDraw, ImageFont
    font = ImageFont.truetype(os.path.join(matplotlib.get_data_path(), "fonts/ttf/DejaVuSans.ttf"), 26)
    u = np.linspace(0, 1, 24)
    ds = 1 - .75 * u
    frames = []
    for i, d in enumerate(np.concatenate([ds, ds[::-1]])):
        p = pv.Plotter(off_screen=True, window_size=(960, 720))
        p.set_background(BG)
        add_dome(p, d)
        a = i / 48 * np.pi / 3
        p.camera_position = [(3.6 * np.sin(a), -3.6 * np.cos(a), 2.0), (0, 0, .2), (0, 0, 1)]
        p.camera.zoom(1.25)
        im = Image.fromarray(p.screenshot(return_img=True))
        p.close()
        ImageDraw.Draw(im).text((30, 24), f"δ = {d:.2f}     C = δ²/2π = {d*d*SHARP:.4f}", font=font, fill=INK)
        frames.append(im.quantize(128))
    frames[0].save(os.path.join(VIS, "00_delta_sweep.gif"), save_all=True, append_images=frames[1:], duration=80, loop=0)
    print("wrote 00_delta_sweep.gif", flush=True)


def landscape():
    """d(phi)/phi on constant-curvature discs, rim normalised to length 2 pi."""
    ph = np.linspace(.004, np.pi, 260)
    k = np.linspace(-3.5, 1, 260)      # curvature of the disc with rim length 2 pi
    P, K = np.meshgrid(ph, k)
    s = np.sin(P / 2)
    q = np.sqrt(np.abs(K))
    with np.errstate(all="ignore"):
        R = np.where(K > 1e-4, 2 * np.arcsin(np.clip(q * s, 0, 1)) / q, np.where(K < -1e-4, 2 * np.arcsinh(q * s) / q, 2 * s)) / P
    fig = plt.figure(figsize=(16, 11))
    ax = fig.add_axes([-.12, -.08, 1.2, 1.1], projection="3d", computed_zorder=False)
    cm = plt.get_cmap("magma")
    lo = R.min()
    ax.plot_surface(K, P, R, facecolors=cm(.12 + .85 * (R - lo) / (1 - lo)), rstride=1, cstride=1, lw=0, antialiased=False,
                    shade=False, zorder=1)
    for lev in np.arange(.5, 1, .05):
        cs = plt.figure().gca().contour(K, P, R, [lev])
        for seg in cs.allsegs[0]:
            ax.plot(seg[:, 0], seg[:, 1], lev + .001, color="white", lw=.8, alpha=.6, zorder=2)
        plt.close()
    ax.plot(k, np.full_like(k, np.pi), R[:, -1], color="#38e0c0", lw=4, zorder=4, label="opposite points: this is the shortcut factor δ")
    C = 1 / (2 * np.pi * (1 + np.sqrt(np.maximum(1 - k, 0))))
    ax.plot(k, np.full_like(k, np.pi), np.sqrt(C / SHARP), color="#ffd866", lw=3, ls="--", zorder=4,
            label=r"ceiling from the Dehn constant, $\sqrt{2\pi C}$")
    ax.scatter([1], [np.pi], [1], s=150, color="white", zorder=6)
    fig.text(.03, .67, "hemisphere:\nthe two curves meet", fontsize=14)
    ax.set_xlabel("curvature of the disc", labelpad=14)
    ax.set_ylabel("rim angle between the points", labelpad=14)
    ax.set_zlabel("distance / rim distance", labelpad=10)
    ax.view_init(24, 128)
    for pane in (ax.xaxis, ax.yaxis, ax.zaxis):
        pane.set_pane_color((.09, .095, .13, 1))
        pane._axinfo["grid"]["color"] = GRID
    ax.legend(loc="upper left", bbox_to_anchor=(.03, .915), fontsize=14, bbox_transform=fig.transFigure)
    fig.text(.03, .945, "Shortcut landscape of constant-curvature discs with rim length 2π", fontsize=21)
    save(fig, "04_shortcut_landscape.png")


def lpfig():
    fig, (a, b) = plt.subplots(1, 2, figsize=(18, 8.5), constrained_layout=True)
    ds = [s["delta"] for s in J["lp"]]
    cm = plt.get_cmap("plasma")
    norm = plt.Normalize(.1, 1.05)
    for d in ds:
        f, w = D[f"f_{d}"], D[f"w_{d}"]
        r = np.concatenate([[0], np.cumsum(w * np.diff(f))])
        a.plot(r, f, color=cm(norm(d)), lw=2.6)
        c, y = D[f"c_{d}"], D[f"y_{d}"][:-1]
        o = np.argsort(c)
        b.plot(c[o], np.cumsum(y[o]), color=cm(norm(d)), lw=2.6)
    x = np.linspace(0, np.pi / 2, 200)
    a.plot(x, np.sin(x), color=INK, lw=1.3, ls="--")
    a.annotate("hemisphere", (1.2, np.sin(1.2)), (.75, .97), arrowprops=dict(arrowstyle="-", color=DIM))
    a.set(xlabel="distance from the centre", ylabel="radius of the level circle", xlim=(0, 1.62), ylim=(0, 1.03))
    a.set_title("Cheapest profiles: a hemisphere of radius δ, then a jump to the rim", fontsize=17)
    b.set(xlabel="Clairaut constant c of the geodesic", ylabel="total multiplier up to c", xlim=(0, 1))
    b.text(.5, .12, "slope 2 up to c = δ, then nothing", fontsize=14)
    b.set_title("The certificate: how much weight each geodesic carries", fontsize=17)
    for q in (a, b):
        q.grid(color=GRID, lw=.6)
    cb = fig.colorbar(plt.cm.ScalarMappable(norm, cm), ax=(a, b), pad=.01, fraction=.025, boundaries=np.linspace(.2, .99, 200))
    cb.set_label("shortcut factor δ")
    cb.set_ticks(np.arange(.2, 1, .1))
    cb.outline.set_visible(False)
    save(fig, "05_linear_programme.png")


def polygons():
    sys.path.insert(0, HERE)
    from dehn_data import lattice_polygons
    out, _, paths = lattice_polygons(7)
    items = sorted(zip(out[7], paths[7]), key=lambda t: (-t[0][1], -t[0][0]))
    vals = np.round([t[0][1] for t in items], 6)
    cols = 42
    fig, ax = plt.subplots(figsize=(21, 9.8))
    fig.subplots_adjust(.01, .01, .99, .9)
    names = {.428571: ("3/7", ORANGE), .333333: ("1/3", BLUE), .2: ("1/5", AQUA), .142857: ("1/7", "#9887ef")}
    y, areas = 0, []
    for v in sorted(set(vals), reverse=True):
        lab, col = names[float(v)]
        grp = [t for t, u in zip(items, vals) if u == v]
        ax.text(-5, y, f"shortcut factor {lab}\n{len(grp)} polygons", ha="right", va="center", fontsize=16)
        V, shade = [], []
        for i, ((area, _), p) in enumerate(grp):
            P = np.array(p, float)
            V.append(P - (P.max(0) + P.min(0)) / 2 + [6.6 * (i % cols), y - 6.6 * (i // cols)])
            shade.append(.45 + .55 * (area - 6) / 6)     # brighter: more squares inside
        rgb = np.array(matplotlib.colors.to_rgb(col))
        bg = np.array(matplotlib.colors.to_rgb(BG))
        ax.add_collection(PolyCollection(V, facecolors=[bg + a * (rgb - bg) for a in shade], edgecolors="none"))
        y -= 6.6 * -(-len(grp) // cols) + 3
    ax.set_xlim(-44, 6.6 * cols)
    ax.set_ylim(y + 2, 6)
    ax.set_aspect("equal")
    ax.axis("off")
    fig.text(.015, .945, "Every lattice polygon of length 14 has a shortcut in ℤ². A cycle without one would need 21 squares; "
             "ℤ² never needs more than 12.", fontsize=19)
    fig.text(.015, .912, "Brighter: more squares inside (6 to 12)", fontsize=14, color=DIM)
    save(fig, "06_lattice_polygons.png")


ALL = dict(phase=phase, dehn=dehn, domes=domes, landscape=landscape, lp=lpfig, polygons=polygons, gif=gif)
if __name__ == "__main__":
    os.makedirs(VIS, exist_ok=True)
    for name in sys.argv[1:] or ALL:
        ALL[name]()
