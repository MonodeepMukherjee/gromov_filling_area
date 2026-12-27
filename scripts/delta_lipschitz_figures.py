"""Figures for visualizations/delta_lipschitz. Run after scripts/delta_lipschitz_search.py."""
import json
import math
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.animation import FuncAnimation, PillowWriter
from matplotlib.colors import LightSource, LinearSegmentedColormap
from mpl_toolkits.mplot3d.art3d import Poly3DCollection

sys.path.insert(0, "scripts")
import delta_lipschitz_search as D  # noqa: E402

OUT = "visualizations/delta_lipschitz/"
BG, INK, SUB, GRID = "#191919", "#efefef", "#9c9c9c", "#383838"
BLUE, ORANGE, AQUA, YELLOW = "#338ced", "#e76624", "#00a888", "#d28e05"
plt.rcParams.update({
    "figure.facecolor": BG, "axes.facecolor": BG, "savefig.facecolor": BG, "text.color": INK,
    "axes.labelcolor": SUB, "xtick.color": SUB, "ytick.color": SUB, "axes.edgecolor": GRID,
    "grid.color": GRID, "axes.spines.top": False, "axes.spines.right": False, "font.size": 11,
    "axes.titlecolor": INK, "axes.titlesize": 12, "axes.titlelocation": "left",
    "legend.frameon": False})
NEON = LinearSegmentedColormap.from_list("neon", [
    "#2b0a78", "#6a1fd0", "#d11fa8", "#ff4d5e", "#ff9f1c", "#ffe74a", "#5cf2a5", "#19c9ff"])
PI = math.pi


# ------------------------------------------------------------- ruffled collar
def rim_length(r, A, n):
    t = np.linspace(0, 2 * PI, 200 * n + 1)
    p = np.array([r * np.cos(t), r * np.sin(t), A * np.sin(n * t)])
    return np.linalg.norm(np.diff(p, axis=1), axis=0).sum()


def ruffle(delta, n, flare):
    """Hemisphere of radius delta, then a frill whose outer edge has length 2 pi."""
    r1 = delta + flare * (1 - delta)
    lo, hi = 0.0, 5.0
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if rim_length(r1, mid, n) < 2 * PI else (lo, mid)
    A = lo
    t = np.linspace(0, 2 * PI, 40 * n + 1)
    p = np.linspace(0, PI / 2, 40)
    s = np.linspace(0, 1, 26)[1:]
    r = np.concatenate([delta * np.sin(p), delta + (r1 - delta) * s])
    z = np.concatenate([delta * np.cos(p), 0 * s])
    amp = np.concatenate([0 * p, A * s ** 1.6])
    T, R = np.meshgrid(t, r)
    Z = z[:, None] + amp[:, None] * np.sin(n * T)
    q = np.concatenate([p / (PI / 2), 1 + 0 * s])[:, None]
    fade = np.concatenate([0 * p + 1, 1 - s])[:, None]
    c = np.concatenate([0.2 + 0.42 * p / (PI / 2), 0.62 + 0.36 * s])[:, None] + \
        0.13 * fade * np.sin(6 * T + 7 * q) * np.sqrt(np.sin(PI / 2 * q))
    return R * np.cos(T), R * np.sin(T), Z, c


def draw_ruffle(ax, delta, n=18, az=30):
    X, Y, Z, c = ruffle(delta, n, 0.3)
    col = LightSource(315, 50).shade_rgb(NEON(np.clip(c, 0, 1))[..., :3], Z,
                                         vert_exag=1.5, blend_mode="soft", fraction=0.9)
    ax.plot_surface(X, Y, Z, facecolors=col, rstride=1, cstride=2, linewidth=0,
                    antialiased=False, shade=False)
    # hide the part of the rim behind the dome: the ray to the viewer meets the sphere above z = 0
    e, a = math.radians(30), math.radians(az)
    v = np.array([math.cos(e) * math.cos(a), math.cos(e) * math.sin(a), math.sin(e)])
    P = np.array([X[-1], Y[-1], Z[-1]])
    b = v @ P
    q = b * b - (P ** 2).sum(0) + delta ** 2
    hit = P[2] + v[2] * (-b + np.sqrt(np.maximum(q, 0)))
    P = np.where((q > 1e-9) & (-b > 1e-6) & (hit > 0), np.nan, P)
    ax.plot(*P, color="white", lw=1.6, zorder=10)
    ax.set(xlim=(-1, 1), ylim=(-1, 1), zlim=(-.35, 1))
    ax.set_box_aspect((2, 2, 1.35), zoom=1.45)
    ax.view_init(30, az)
    ax.set_axis_off()


def fig_ruffles():
    fig = plt.figure(figsize=(16, 10))
    for i, d in enumerate((1.0, 0.85, 0.7, 0.55, 0.4, 0.25)):
        ax = fig.add_subplot(2, 3, i + 1, projection="3d")
        draw_ruffle(ax, d)
        ax.set_title(f"δ = {d:.2f}    area → {d * d:.4g} × 2π", loc="center", y=0.97,
                     fontsize=15, color=INK)
    fig.suptitle("Every white rim has length 2π. Allow shortcuts by a factor δ, and the area drops "
                 "like δ²", fontsize=19, y=0.985)
    fig.text(0.5, 0.02, "A hemisphere of radius δ with a frill. The proof uses a smooth collar "
             "defined by its metric; the frill only pictures it.\nThe narrower the collar, the "
             "closer the area comes to 2πδ².", ha="center", color=SUB, fontsize=12)
    fig.subplots_adjust(0, 0.07, 1, 0.93, 0, 0.04)
    fig.savefig(OUT + "01_ruffled_hemispheres.png", dpi=150)
    plt.close(fig)


def anim():
    fig = plt.figure(figsize=(6.4, 5.4))
    ax = fig.add_subplot(projection="3d")
    fig.subplots_adjust(0, 0, 1, 0.93)
    N = 36

    def step(i):
        ax.clear()
        d = 0.65 + 0.35 * math.cos(2 * PI * i / N)
        draw_ruffle(ax, d, az=30 + 60 * i / N)
        ax.set_title(f"rim length 2π    δ = {d:.2f}    area → {d * d:.2f} × 2π", loc="center",
                     fontsize=13)
    # a 60 degree turn is a symmetry of the picture, so the loop closes
    FuncAnimation(fig, step, frames=N).save(OUT + "00_delta_sweep.gif",
                                            writer=PillowWriter(fps=12), dpi=90)
    plt.close(fig)


# ------------------------------------------------------------- bounds
def fig_bounds():
    d = np.linspace(0.02, 1, 300)
    add = np.where(d > .5, PI / 4 * (PI * (2 * d - 1)) ** 2 / 2, 0)
    rows = [("conjecture, and best possible: 2πδ²", 2 * PI * d ** 2, INK, "--"),
            ("6.0289 δ²  (Lean, oriented, every genus)", 6.0289 * d ** 2, BLUE, "-"),
            ("(π³/6) δ²  (Lean, every genus)", PI ** 3 / 6 * d ** 2, AQUA, "-"),
            ("(√3π²/4) δ³  (published)", math.sqrt(3) * PI ** 2 / 4 * d ** 3, ORANGE, "-"),
            ("earlier additive bound (Lean)", add, YELLOW, "-")]
    fig, ax = plt.subplots(1, 3, figsize=(17, 5.6))
    for lab, y, c, ls in rows:
        ax[0].plot(d, y, color=c, ls=ls, lw=2, label=lab)
        ax[1].plot(d, 100 * y / (2 * PI * d ** 2), color=c, ls=ls, lw=2)
    ax[0].fill_between(d, rows[1][1], rows[0][1], color=BLUE, alpha=.25, lw=0)
    ax[0].set(xlabel="δ: shortcuts save at most this factor", ylabel="area", xlim=(0, 1),
              ylim=(0, 6.6), title="Lower bounds for the area")
    ax[0].legend(loc="upper left", fontsize=9.5)
    ax[1].set(xlabel="δ", ylabel="% of 2πδ²", xlim=(0, 1), ylim=(0, 106),
              title="The same bounds as a share of 2πδ²")
    for y, t in ((97, "95.95%"), (83.5, "82.2%")):
        ax[1].text(.02, y - 4.5, t, color=INK, fontsize=10)
    a = np.linspace(.02, PI - .35, 400)
    dl = np.where(a < PI / 2, 2 * a / (PI * np.sin(a)), 1)
    Q = (1 - np.cos(a)) / np.sin(a) ** 2 / dl ** 2
    ax[2].plot(np.degrees(a), Q, color=BLUE, lw=2)
    ax[2].axhline(1, color=INK, ls="--", lw=1.2)
    ax[2].plot([90], [1], "o", ms=9, color=ORANGE, mec=BG, mew=2)
    ax[2].annotate("hemisphere: 1", (90, 1), (72, .86), color=INK)
    ax[2].annotate("flat disk: π²/8 = 1.234", (1, PI ** 2 / 8), (12, 1.32), color=INK)
    ax[2].set(xlabel="angle of the spherical cap (degrees)", ylabel="Q = area / (2πδ²)",
              ylim=(.8, 2.2), title="Spherical caps: only the hemisphere reaches Q = 1")
    for x in ax:
        x.grid(lw=.6, alpha=.7)
        x.set_axisbelow(True)
    fig.tight_layout()
    fig.savefig(OUT + "02_bounds.png", dpi=150)
    plt.close(fig)


# ------------------------------------------------------------- repair on the flat disk
def disk_profile(P, theta, a, delta):
    """profile of the points P (n x 2) of the unit disk at the rim angle a."""
    d0 = np.abs((theta - a + PI) % (2 * PI) - PI)
    out = np.full(len(P), np.inf)
    for t, c in zip(theta, d0):
        out = np.minimum(out, c + np.hypot(P[:, 0] - math.cos(t), P[:, 1] - math.sin(t)) / delta)
    return out


def fig_repair():
    delta, n = 2 / PI, 401
    g = np.linspace(-1, 1, n)
    X, Y = np.meshgrid(g, g)
    ins = X ** 2 + Y ** 2 <= 1
    P = np.column_stack([X[ins], Y[ins]])
    th = np.linspace(0, 2 * PI, 721)[:-1]
    F0, F1 = np.full(X.shape, np.nan), np.full(X.shape, np.nan)
    F0[ins] = np.hypot(P[:, 0] - 1, P[:, 1])
    F1[ins] = disk_profile(P, th, 0.0, delta)
    fig, ax = plt.subplots(1, 3, figsize=(17, 6), gridspec_kw={"width_ratios": [1, 1, 1.05]})
    for x, F, t in ((ax[0], F0, "Before: distance to the rim point a"),
                    (ax[1], F1, "After: repaired distance to a")):
        im = x.contourf(X, Y, F, levels=np.linspace(0, PI, 60), cmap=NEON)
        x.contour(X, Y, F, levels=np.arange(1, 12) * PI / 12, colors="white", linewidths=.7,
                  alpha=.8)
        x.plot(np.cos(th), np.sin(th), color="white", lw=1.5)
        x.plot([1], [0], "o", color="white", ms=9, mec=BG, clip_on=False)
        x.text(1.06, 0, "a", fontsize=14, va="center")
        x.set_aspect("equal")
        x.set_axis_off()
        x.set_title(t)
        cb = fig.colorbar(im, ax=x, shrink=.75, ticks=[0, 1, 2, 3])
        cb.outline.set_visible(False)
    t = np.linspace(0, PI, 200)
    rim = np.column_stack([np.cos(t), np.sin(t)])
    ax[2].plot(t, disk_profile(rim, th, 0.0, delta), color=BLUE, lw=2)
    ax[2].plot(t, 2 * np.sin(t / 2), color=ORANGE, lw=2)
    ax[2].plot(t, delta * t, color=SUB, lw=1.2, ls="--")
    ax[2].text(1.95, 2.25, "repaired = arc length", ha="right")
    ax[2].text(2.35, 2.08, "flat disk: chords", ha="left")
    ax[2].text(1.75, .95, "δ × arc length, δ = 2/π", color=SUB)
    ax[2].set(xlabel="arc length from a", ylabel="distance to a", xlim=(0, PI), ylim=(0, PI),
              title="On the rim the shortcuts disappear")
    ax[2].grid(lw=.6, alpha=.7)
    fig.suptitle("The repair map on the flat disk: distances grow by at most the factor 1/δ",
                 fontsize=16, x=.01, ha="left")
    fig.tight_layout()
    fig.savefig(OUT + "03_repair_map.png", dpi=150)
    plt.close(fig)


# ------------------------------------------------------------- search
def fig_search(res):
    cols = [BLUE, ORANGE, AQUA, YELLOW]
    fig, ax = plt.subplots(1, 2, figsize=(16, 6))
    for r in res:
        h = np.minimum.accumulate(np.convolve(r["hist"], np.ones(3) / 3, "valid"))
        ax[0].plot(h, color=cols[r["genus"]], lw=1.3, alpha=.85)
        ax[1].plot(r["delta"], r["area"] / 2 / PI, "o^sD"[r["genus"]], ms=9,
                   color=cols[r["genus"]], mec=BG, mew=1.2)
    ax[0].axhline(1, color=INK, ls="--", lw=1.2)
    ax[0].set(xlabel="descent step", ylabel="best Q so far (coarse graph)", yscale="log",
              title="Descent of Q = area / (2πδ²), no constraint on shortcuts")
    ax[0].set_yticks([1, 1.5, 2, 3, 5, 10], ["1", "1.5", "2", "3", "5", "10"])
    d = np.linspace(.2, 1, 100)
    ax[1].plot(d, d ** 2, color=INK, ls="--", lw=1.4)
    ax[1].fill_between(d, 0, d ** 2, color="#d11fa8", alpha=.22, lw=0)
    ax[1].text(.72, .22, "a surface in here would\nrefute the conjecture", color=INK)
    ax[1].text(.46, .1, "dashed: area = 2πδ²", color=INK)
    ax[1].set(xlabel="δ of the final surface (fine graph)", ylabel="area / 2π", xlim=(.2, 1.02),
              ylim=(0, None), title="Final surfaces")
    for g in range(4):
        ax[1].plot([], [], "o^sD"[g], color=cols[g], label=f"genus {g}", ms=8)
    ax[1].legend(loc="upper left")
    for x in ax:
        x.grid(lw=.6, alpha=.7)
        x.set_axisbelow(True)
    fig.tight_layout()
    fig.savefig(OUT + "04_search.png", dpi=150)
    plt.close(fig)


def tube(p0, n0, p1, n1, r0=.09, k=60, q=26):
    """A handle from p0 to p1, leaving along the outer normals."""
    h = .3 + .3 * np.linalg.norm(p1 - p0)
    s = np.linspace(0, 1, k)[:, None]
    b = [(1 - s) ** 3, 3 * s * (1 - s) ** 2, 3 * s ** 2 * (1 - s), s ** 3]
    C = b[0] * p0 + b[1] * (p0 + h * n0) + b[2] * (p1 + h * n1) + b[3] * p1
    T = np.gradient(C, axis=0)
    T /= np.linalg.norm(T, axis=1)[:, None]
    e = np.cross(T[0], [.3, .2, 1])
    a = np.linspace(0, 2 * PI, q)
    out = []
    for c, t in zip(C, T):
        e = e - (e @ t) * t
        e /= np.linalg.norm(e)
        f = np.cross(t, e)
        out.append(c + r0 * (np.cos(a)[:, None] * e + np.sin(a)[:, None] * f))
    return np.array(out)


def draw_surface(ax, r, label, value):
    S = D.Surface(r["m"], PI / 2, D.handle_layout(r["m"], r["genus"], r["kind"], r["seed"]),
                  r["throat"])
    x = np.array(r["x"])
    a, b, c = (x[S.te[:, k]] for k in range(3))
    A = np.sqrt(np.maximum(2 * (a * b + b * c + c * a) - a * a - b * b - c * c, 0)) / 4
    T = S.xyz[S.tri_pos]
    A0 = np.linalg.norm(np.cross(T[:, 1] - T[:, 0], T[:, 2] - T[:, 0]), axis=1) / 2
    v = np.log2(A / r["delta"] ** 2 / A0)
    col = NEON(np.clip((v + 2.5) / 5, 0, 1))
    ax.add_collection3d(Poly3DCollection(T, facecolors=col, edgecolors=(0, 0, 0, .35),
                                         linewidths=.4))
    for la, lb in S.links:
        p, q = S.xyz[la].mean(0), S.xyz[lb].mean(0)
        rad = np.linalg.norm(S.xyz[la] - p, axis=1).mean()
        X = tube(p, p / np.linalg.norm(p), q, q / np.linalg.norm(q), max(rad, .025))
        t = np.linspace(0, 1, X.shape[0])[:, None] * np.ones((1, X.shape[1]))
        cc = LightSource(315, 50).shade_rgb(plt.cm.cool(t)[..., :3], X[..., 2], vert_exag=1,
                                            blend_mode="soft")
        ax.plot_surface(X[..., 0], X[..., 1], X[..., 2], facecolors=cc, rstride=1,
                        cstride=1, linewidth=0, shade=False, antialiased=False, zorder=5)
    ax.set(xlim=(-1, 1), ylim=(-1, 1), zlim=(-.1, 1.45))
    ax.set_box_aspect((2, 2, 1.55), zoom=1.3)
    ax.view_init(42, -60)
    ax.set_axis_off()
    ax.set_title(f"genus {r['genus']}, {label}Q = {value:.3f}",
                 loc="center", fontsize=14)


def area_scale(fig, box):
    cax = fig.add_axes(box)
    cb = fig.colorbar(plt.cm.ScalarMappable(plt.Normalize(-2.5, 2.5), NEON), cax=cax,
                      orientation="horizontal", ticks=[-2, 0, 2])
    cb.ax.set_xticklabels(["¼", "same area as on the hemisphere", "4×"])
    cb.outline.set_visible(False)


def fig_polished(ref, pol):
    """The finest runs: the four surfaces, and Q on graphs that the descent did not use."""
    cols = [BLUE, ORANGE, AQUA, YELLOW]
    fig = plt.figure(figsize=(18, 12))
    for j, r in enumerate(pol):
        ax = fig.add_axes([.25 * j, .56, .25, .36], projection="3d", computed_zorder=False)
        draw_surface(ax, r, "", r["Q"]["16"])
    area_scale(fig, [.36, .545, .28, .012])
    ax = [fig.add_axes([.055, .06, .41, .385]), fig.add_axes([.55, .06, .41, .385])]
    ms = sorted({r["m"] for r in ref})
    for g, c in enumerate(cols):
        mk = "o^sD"[g]
        ax[0].plot(ms, [next(r["Q"]["6"] for r in ref if r["genus"] == g and r["m"] == m)
                        for m in ms], color=c, marker=mk, ms=9, mec=BG, lw=2, label=f"genus {g}")
        q = next(r["Q"] for r in pol if r["genus"] == g)
        ax[1].plot([int(k) for k in q], list(q.values()), color=c, marker=mk, ms=9, mec=BG, lw=2,
                   label=f"genus {g}")
        ax[1].text(16.3, q["16"], f"{q['16']:.3f}", color=INK, va="center")
    ax[0].set(xlabel="mesh size m (6m rim edges)", ylabel="Q on the graph with 6 points per edge",
              xticks=ms, title="Finer meshes lower Q, but not below 1 (before polishing)")
    ax[1].axvspan(1.5, 4.25, color=INK, alpha=.07, lw=0)
    ax[1].text(1.65, 1.0235, "graphs up to the\none used in the descent", color=SUB, va="top")
    ax[1].set(xlabel="points per edge of the graph that measures distance", ylabel="Q",
              xlim=(1.5, 17.6), xticks=[2, 4, 6, 8, 12, 16],
              title="Polished runs, m = 12: finer graphs push Q up")
    for x in ax:
        x.axhline(1, color=INK, ls="--", lw=1.2)
        x.grid(lw=.6, alpha=.7)
        x.set_axisbelow(True)
    ax[0].legend(loc="upper right")
    ax[1].legend(loc="lower right")
    fig.suptitle("The strongest search: Q < 1 would refute the conjecture", fontsize=17, y=.975)
    fig.savefig(OUT + "06_polished.png", dpi=150)
    plt.close(fig)


def fig_surfaces(res):
    fig = plt.figure(figsize=(17, 10.5))
    pick = []
    for g in (1, 2, 3):
        rs = sorted([r for r in res if r["genus"] == g], key=lambda r: r["Q"]["6"])
        pick += [(i, r) for i, r in enumerate((rs[0], next(r for r in rs[1:]
                                                          if r["kind"] != rs[0]["kind"])))]
    for j, (row, r) in enumerate(pick):
        ax = fig.add_subplot(2, 3, 3 * row + j // 2 + 1, projection="3d", computed_zorder=False)
        draw_surface(ax, r, f"{r['kind']} handles:  ", r["Q"]["6"])
    area_scale(fig, [.36, .045, .28, .016])
    fig.suptitle("Where the optimised metrics put their area (tubes: vertices glued in pairs)",
                 fontsize=17)
    fig.subplots_adjust(0, .08, 1, .92, 0, .05)
    fig.savefig(OUT + "05_optimised_handles.png", dpi=150)
    plt.close(fig)


if __name__ == "__main__":
    which = sys.argv[1:] or ["ruffles", "anim", "bounds", "repair", "search", "polished"]
    if "ruffles" in which:
        fig_ruffles()
    if "bounds" in which:
        fig_bounds()
    if "repair" in which:
        fig_repair()
    if "search" in which:
        res = json.load(open("results/delta_lipschitz/search.json"))
        fig_search(res)
        fig_surfaces(res)
    if "polished" in which:
        fig_polished(*(json.load(open(f"results/delta_lipschitz/search_{k}.json"))
                       for k in ("refine", "polish")))
    if "anim" in which:
        anim()
