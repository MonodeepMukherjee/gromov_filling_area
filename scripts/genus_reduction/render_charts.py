"""Charts for visualizations/genus_reduction (7680 x 4320 each)."""
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from matplotlib.colors import LinearSegmentedColormap  # noqa: E402
from matplotlib.patches import Circle, FancyBboxPatch, Polygon, Rectangle  # noqa: E402

import model as m  # noqa: E402

VIS = Path(__file__).resolve().parents[2] / "visualizations/genus_reduction"
INK, SEC, GRID = "#191919", "#666666", "#e4e4e4"
BLUE, ORANGE, AQUA = "#257de0", "#f47230", "#00b894"
SEQ = LinearSegmentedColormap.from_list("blue", ["#cce3fd", "#6aabf1", "#257de0", "#0e3d7e"])
PI = np.pi
plt.rcParams.update({
    "font.size": 15, "font.family": "DejaVu Sans", "text.color": INK, "axes.labelcolor": SEC,
    "xtick.color": SEC, "ytick.color": SEC, "axes.edgecolor": "#bdbdbd",
    "axes.spines.top": False, "axes.spines.right": False, "axes.titlelocation": "left",
    "axes.titlesize": 17, "axes.titlepad": 14, "lines.linewidth": 2.5,
})


def figure(title, sub):
    f = plt.figure(figsize=(19.2, 10.8), facecolor="white")
    f.text(0.04, 0.945, title, fontsize=27, weight="bold", va="center")
    f.text(0.04, 0.895, sub, fontsize=17, color=SEC, va="center")
    return f


def save(f, name):
    f.savefig(VIS / name, dpi=400 * SCALE)
    plt.close(f)


def blueprint():
    f = figure("Strategy D, step by step: three steps hold, the last one is the open problem itself",
               "Fixed rim of length 2π. B(g) is the least area in genus g once opposite rim points "
               "are glued. Paper proofs in the README.")
    ax = f.add_axes([0.04, 0.05, 0.92, 0.80])
    ax.set(xlim=(0, 100), ylim=(0, 100))
    ax.axis("off")
    rows = [
        ("1", "Induction on genus", "A thin handle costs almost nothing, so B(g) ≤ B(g − 1); "
         "B(1) = 2π (Bangert–Croke–Ivanov–Katz).", "✓", "holds", "#0aac23"),
        ("2", "Surgery threshold", "Hemisphere caps make no shortcut. Every essential two-sided "
         "loop has length² ≥ π (B(g − 1) − area).", "✓", "holds", "#0aac23"),
        ("3", "An optimal surface exists", "Pinching is impossible, so B(g) is attained, but only "
         "by a square-integrable density.\nSmoothness and the flat-strip picture are not "
         "established.", "✓", "holds, repaired", "#0aac23"),
        ("4", "Negative second variation", "Its hypothesis (no short loop) always holds, and a "
         "minimum has no downhill direction.\nSo this step says exactly that B(g) = B(g − 1). "
         "This work found no argument for it.", "✕", "open", "#dc3c3d"),
    ]
    for i, (n, head, body, icon, word, c) in enumerate(rows):
        y = 78 - 25.5 * i
        ax.add_patch(FancyBboxPatch((0.5, y), 99, 21, boxstyle="round,pad=0,rounding_size=1",
                                    fc="#f9f9f9", ec="#d9d9d9", lw=1.5))
        ax.text(4, y + 10.5, n, fontsize=38, weight="bold", va="center", ha="center", color=SEC)
        ax.text(8, y + 15.5, head, fontsize=21, weight="bold", va="center")
        ax.text(8, y + 7, body, fontsize=16.5, va="center", color=INK, linespacing=1.45)
        ax.text(83.5, y + 10.5, icon, fontsize=32, va="center", ha="center", color=c)
        ax.text(86, y + 10.5, word, fontsize=18, va="center", weight="bold")
    save(f, "01_blueprint.png")


def threshold():
    f = figure("How short must a loop be before surgery proves anything?",
               "Left: why the caps must be hemispheres. Right: the surgery threshold, which "
               "vanishes as the area approaches 2π.")
    a = f.add_axes([0.06, 0.11, 0.40, 0.68])
    s = np.linspace(0, 0.5, 300)
    a.plot(s, s, color=BLUE, label="hemisphere cap (same as the arc)")
    a.plot(s, m.flat_chord(s), color=ORANGE, label="flat cap")
    a.fill_between(s, m.flat_chord(s), s, color=ORANGE, alpha=0.12, lw=0)
    a.annotate("shortcut: up to 36% shorter", (0.42, 0.36), (0.12, 0.42), fontsize=15,
               arrowprops=dict(arrowstyle="-", color=SEC))
    a.set(title="Distance across the cap, loop length 1", xlabel="arc between the two points",
          ylabel="distance through the cap", xlim=(0, 0.5), ylim=(0, 0.52))
    a.legend(frameon=False, loc="lower right")
    b = f.add_axes([0.56, 0.11, 0.40, 0.68])
    A = np.linspace(4.8, 2 * PI, 600)
    b.axvspan(m.KNOWN, 2 * PI, color=AQUA, alpha=0.16, lw=0)
    b.plot(A, m.loop_floor(A), color=BLUE)
    b.plot([m.KNOWN], [m.loop_floor(m.KNOWN)], "o", ms=11, color=BLUE, mec="white", mew=2)
    b.annotate("0.894 at area 6.0289", (m.KNOWN, m.loop_floor(m.KNOWN)), (5.25, 0.55),
               fontsize=15, arrowprops=dict(arrowstyle="-", color=SEC))
    b.text(4.9, 1.2, "loops this short are impossible\nif lower genus needs 2π", fontsize=15, color=SEC)
    b.text(m.KNOWN - 0.03, 2.13, "areas not yet excluded\nfor oriented fillings", fontsize=15,
           ha="right", va="top")
    b.set(title="Least possible loop length on a counterexample", xlabel="area of the filling",
          ylabel="loop length ℓ = √(π(2π − area))", xlim=(4.8, 2 * PI + 0.03), ylim=(0, 2.2))
    b.set_xticks([5, 5.5, 6, 2 * PI], ["5", "5.5", "6", "2π"])
    for q in (a, b):
        q.grid(color=GRID, lw=0.8)
        q.set_axisbelow(True)
    save(f, "02_threshold.png")


def handle_helps():
    f = figure("For another rim, a handle does make the filling cheaper",
               "So no argument that ignores the roundness of the rim, or uses only the surgery "
               "threshold, can show that handles never help.")
    a = f.add_axes([0.05, 0.10, 0.36, 0.70])
    e = 0.12
    lo, hi = 0.5 - e / 2, 0.5 + e / 2
    a.add_patch(Rectangle((lo, 0), e, 1, fc="#9dc8f7", ec="none"))
    a.add_patch(Rectangle((0, lo), 1, e, fc="#9dc8f7", ec="none"))
    for p, q in ((0, lo), (hi, 1)):
        for c in (lo, hi):
            a.plot([p, q], [c, c], color=INK, lw=3.5)
            a.plot([c, c], [p, q], color=INK, lw=3.5)
    for x in (0, 1):
        a.plot([x, x], [0, 1], color="#bdbdbd", lw=1.2, ls=(0, (4, 4)), zorder=0)
        a.plot([0, 1], [x, x], color="#bdbdbd", lw=1.2, ls=(0, (4, 4)), zorder=0)
        a.plot([x, x], [lo, hi], color=ORANGE, lw=6)
        a.plot([lo, hi], [x, x], color=AQUA, lw=6)
        a.text(0.5, -0.045 if x == 0 else 1.045, "a glued to a", ha="center", va="center",
               fontsize=14)
        a.text(-0.045 if x == 0 else 1.045, 0.5, "b glued to b", ha="center", va="center",
               rotation=90, fontsize=14)
        for y in (0, 1):
            a.text(0.22 + 0.56 * x, 0.22 + 0.56 * y, "hole", ha="center", va="center",
                   fontsize=19, color=SEC)
    a.text(0.22, 0.90, "one hole, seen as\nfour corners", ha="center", va="center", fontsize=14,
           color=SEC)
    a.text(0.78, 0.90, "its black edge is one\nclosed rim: a b a⁻¹ b⁻¹", ha="center",
           va="center", fontsize=14)
    a.annotate("", (lo, 0.30), (hi, 0.30), arrowprops=dict(arrowstyle="<->", color=INK, lw=1.5))
    a.text(hi + 0.03, 0.30, "ε", va="center", fontsize=19)
    a.set(xlim=(-0.09, 1.09), ylim=(-0.09, 1.09), aspect="equal",
          title="Genus 1 filling: a flat torus with a square hole")
    a.axis("off")
    b = f.add_axes([0.53, 0.11, 0.42, 0.68])
    t = np.logspace(-4, np.log10(0.3), 400)
    b.loglog(t, m.torus_area(t), color=BLUE, label="genus 1: exact area, 2ε − ε²")
    b.loglog(t, m.disc_floor(t), color=ORANGE,
             label="genus 0: every disc has at least this area, (1 − ε)²/36")
    x = 1 - np.sqrt(36 / 37)
    b.axvline(x, color=SEC, lw=1.2, ls=(0, (4, 4)))
    b.text(x * 0.9, 3e-4, "left of ε = 0.0136\nthe handle is proved cheaper", ha="right",
           fontsize=15)
    b.set(title="Area needed for the same rim", xlabel="strip width ε", ylabel="area",
          xlim=(1e-4, 0.3), ylim=(1e-4, 1))
    b.grid(color=GRID, lw=0.8)
    b.set_axisbelow(True)
    b.legend(frameon=False, loc="upper left")
    save(f, "03_handle_helps.png")


def webs():
    f = figure("Webs of shortest loops need not be flat, and flat ones need not be unstable",
               "On both optimal surfaces every point lies on shortest loops whose directions balance. "
               "Right: the area landscape round the torus.")
    a = f.add_axes([0.0, 0.10, 0.34, 0.70], projection="3d")
    u, v = np.meshgrid(np.linspace(0, 2 * PI, 90), np.linspace(0, PI / 2, 40))
    a.plot_surface(np.cos(u) * np.sin(v), np.sin(u) * np.sin(v), np.cos(v), color="#cce3fd",
                   alpha=0.45, lw=0, rasterized=True)
    th = np.linspace(0, PI, 200)
    for lon in np.arange(8) * PI / 8:
        for tilt in (PI / 2, PI / 4):
            d, n = np.array([np.cos(lon), np.sin(lon), 0]), np.array([-np.sin(lon), np.cos(lon), 0])
            for s in ((1,) if tilt == PI / 2 else (1, -1)):
                w = s * np.cos(tilt) * n + np.sin(tilt) * np.array([0, 0, 1])
                c = np.outer(np.cos(th), d) + np.outer(np.sin(th), w)
                a.plot(*c.T, color=BLUE, lw=1.3)
    a.plot(np.cos(2 * th), np.sin(2 * th), 0, color=INK, lw=3)
    a.set_box_aspect((2, 2, 1.05), zoom=1.55)
    a.view_init(32, -60)
    a.axis("off")
    f.text(0.045, 0.80, "Hemisphere: curved everywhere", fontsize=17)
    b = f.add_axes([0.36, 0.11, 0.25, 0.66])
    e1, e2 = np.array([1, 0]), np.array([0.5, np.sqrt(3) / 2])
    clip = Polygon([0 * e1, e1, e1 + e2, e2], fc="#f2f7fe", ec=INK, lw=2.5)
    b.add_patch(clip)
    for vec, c in ((e1, BLUE), (e2, ORANGE), (e2 - e1, AQUA)):
        nrm = np.array([-vec[1], vec[0]])
        for k in np.arange(-3, 3.01, 1 / 8) * np.sqrt(3) / 2:
            p = nrm * k
            ln, = b.plot(*np.c_[p - 4 * vec, p + 4 * vec], color=c, lw=1.6)
            ln.set_clip_path(clip)
    b.set(xlim=(-0.05, 1.55), ylim=(-0.05, 0.92), aspect="equal")
    b.axis("off")
    f.text(0.365, 0.80, "Hexagonal torus: three flat bands", fontsize=17)
    c = f.add_axes([0.69, 0.13, 0.25, 0.62])
    x, y = np.meshgrid(np.linspace(0, 1, 500), np.linspace(0.55, 1.45, 500))
    z = m.torus_min_area(x, y)
    im = c.contourf(x, y, z, levels=np.linspace(0.86, 1.46, 25), cmap=SEQ, extend="max")
    c.plot([0.5], [np.sqrt(3) / 2], "o", ms=13, color=ORANGE, mec="white", mew=2)
    c.annotate("hexagonal torus:\nstrict minimum", (0.5, np.sqrt(3) / 2), (0.27, 0.63),
               fontsize=14, arrowprops=dict(arrowstyle="-", color=INK),
               bbox=dict(fc="white", ec="none", alpha=0.85))
    c.set(xlabel="twist x", ylabel="height y")
    c.set_title("Least area with shortest loop 1", fontsize=17)
    k = f.colorbar(im, ax=c, fraction=0.05, pad=0.03, ticks=[0.9, 1.0, 1.1, 1.2, 1.3, 1.4])
    k.outline.set_visible(False)
    f.text(0.04, 0.055, "Sliding the strips (moving x or y) raises the area in every direction: "
           "having flat strips and no short loop does not force a way down.", fontsize=16)
    save(f, "04_webs.png")


if __name__ == "__main__":
    SCALE = float(sys.argv[1]) if len(sys.argv) > 1 else 1.0
    if len(sys.argv) > 2:
        VIS = Path(sys.argv[2])
    for fn in (blueprint, threshold, handle_helps, webs):
        fn()
