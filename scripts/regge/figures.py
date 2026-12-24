"""All figures of the Regge study, drawn from results/regge (nothing is recomputed silently).

    python3 scripts/regge/figures.py [name ...]
"""

from __future__ import annotations

import json
import sys
from collections import deque
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.collections import PolyCollection
from matplotlib.colors import LinearSegmentedColormap, Normalize
from mpl_toolkits.mplot3d.art3d import Poly3DCollection

from campaign import OUT, load
from edge_graph import rhombic_tiling
from surface import fermat, hurwitz

VIS = OUT.parents[1] / "visualizations" / "regge"
BG, INK, SOFT, GRID = "#0b0b14", "#f2f2f7", "#a6a6b8", "#26263a"
HUE = ["#338ced", "#e76624", "#00a888", "#d28e05", "#e24d8b"]      # fixed categorical order
TWO_PI = 2 * np.pi
LIM = 0.3                                    # colour range of the angle defect
FIRE = LinearSegmentedColormap.from_list("fire", ["#1b0b3b", "#5b1a8b", "#c22a7e", "#ff6b3d",
                                                  "#ffc94a", "#fff6c8"])
SPLIT = LinearSegmentedColormap.from_list("split", ["#19e0ff", "#1f7bff", "#55557a", "#ff5a36",
                                                    "#ffd23e"])
plt.rcParams.update({
    "figure.facecolor": BG, "axes.facecolor": BG, "savefig.facecolor": BG, "text.color": INK,
    "axes.edgecolor": "#47475e", "axes.labelcolor": SOFT, "xtick.color": SOFT,
    "ytick.color": SOFT, "grid.color": GRID, "axes.spines.top": False,
    "axes.spines.right": False, "font.family": "DejaVu Sans", "font.size": 12,
    "axes.titlesize": 14, "axes.titleweight": "bold", "axes.titlelocation": "left",
    "legend.frameon": False, "mathtext.fontset": "dejavusans"})


def runs():
    return {p.stem: json.loads(p.read_text()) for p in sorted((OUT / "runs").glob("*.json"))}


def save(fig, name):
    VIS.mkdir(parents=True, exist_ok=True)
    fig.savefig(VIS / name, dpi=170, bbox_inches="tight", pad_inches=0.3)
    plt.close(fig)
    print("wrote", name)


def family(r):
    return {"sphere": "hemisphere + handles", "F3": "Fermat cubic (g = 1)",
            "F4": "Dyck / Fermat quartic (g = 3)", "Klein": "Klein quartic (g = 3)",
            "F5": "Fermat quintic (g = 6)", "Macbeath": "Macbeath (g = 7)"}[r["kind"]]


# --------------------------------------------------------------------------- 1. surfaces in R^3

def draw_surface(ax, name, view=(24, -60)):
    d = np.load(OUT / "runs" / f"{name}_r3.npz")
    q, faces, defect = d["q"], d["faces"], d["defect"]
    tri = q[faces]
    n = np.cross(tri[:, 1] - tri[:, 0], tri[:, 2] - tri[:, 0])
    n /= np.linalg.norm(n, axis=1, keepdims=True) + 1e-12
    light = np.array([0.35, -0.55, 0.75])
    shade = 0.62 + 0.38 * np.abs(n @ light)
    v = defect[faces].mean(1)
    col = SPLIT(Normalize(-LIM, LIM)(np.clip(v, -LIM, LIM)))
    col[:, :3] = np.clip(col[:, :3] * shade[:, None], 0, 1)
    ax.add_collection3d(Poly3DCollection(tri, facecolors=col, edgecolors=(1, 1, 1, 0.28),
                                         linewidths=0.45))
    r = np.vstack([q[d["rim"]], q[d["rim"][:1]]])
    ax.plot(*r.T, color="#ffffff", lw=2.2)
    m = 0.82
    ax.set(xlim=(-m, m), ylim=(-m, m), zlim=(-0.45, 2 * m - 0.45))
    ax.set_box_aspect((1, 1, 1), zoom=1.22)
    ax.view_init(*view)
    ax.set_axis_off()
    ax.patch.set_alpha(0)


def surfaces():
    R = runs()
    ids = [k for k in ("sphere_N24_g0_s0", "sphere_N16_g2_s0", "sphere_N16_g3_s0",
                       "sphere_N16_g4_s0", "F4_l1_s0", "Klein_l1_s0") if (OUT / "runs" /
                                                                 f"{k}_r3.npz").exists()]
    fig = plt.figure(figsize=(17, 11.6))
    for i, k in enumerate(ids):
        r = R[k]
        ax = fig.add_axes([0.01 + 0.33 * (i % 3), 0.47 - 0.455 * (i // 3), 0.32, 0.46],
                          projection="3d")
        draw_surface(ax, k)
        x0, y0 = 0.17 + 0.33 * (i % 3), 0.50 - 0.455 * (i // 3)
        start = "round hemisphere" if k.endswith("g0_s0") else \
            family(r).split(" (")[0] if r["kind"] != "sphere" else f"hemisphere + {r['genus']} "\
            "handles"
        fig.text(x0, y0, f"genus {r['genus']}  ·  {start}", ha="center", size=14, weight="bold")
        fig.text(x0, y0 - 0.026, f"N = {r['N']},  area {r['start']:.2f} → {r['final']:.3f}  "
                 f"({r['final'] / TWO_PI:.3f} × 2π)", ha="center", size=12, color=SOFT)
    fig.text(0.02, 0.965, "What the optimiser finds: surfaces drawn from their optimised edge "
             "lengths", size=21, weight="bold")
    fig.text(0.02, 0.93, "Best-fit pictures in R³ of intrinsic metrics (edge lengths are fitted, "
             "not exact). White: the boundary circle.", size=13, color=SOFT)
    cax = fig.add_axes([0.70, 0.91, 0.27, 0.012])
    cb = fig.colorbar(plt.cm.ScalarMappable(Normalize(-LIM, LIM), SPLIT), cax=cax,
                      orientation="horizontal", extend="both")
    cb.outline.set_visible(False)
    cax.set_title("curvature per vertex (angle defect, radians)", size=11, color=SOFT,
                  weight="normal", loc="center")
    save(fig, "01_surfaces.png")


# ------------------------------------------------------------------- 2. zero-area edge graphs

def edge_graph():
    data = json.loads((OUT / "edge_graph.json").read_text())
    fig = plt.figure(figsize=(17, 8.2))
    ax = fig.add_axes([0.0, 0.03, 0.46, 0.82])
    n = 18
    cells, rim = rhombic_tiling(n, seed=5)
    ang = np.pi * (np.arange(n) + 0.5) / n

    def pt(mask):
        on = [k for k in range(n) if mask >> k & 1]
        return np.array([np.cos(ang[on]).sum(), np.sin(ang[on]).sum()])
    polys = [[pt(v) for v in c] for c in cells]
    gap = []
    for c in cells:
        a = [(c[1] ^ c[0]).bit_length() - 1, (c[3] ^ c[0]).bit_length() - 1]
        gap.append(np.sin(abs(ang[a[0]] - ang[a[1]])))
    ax.add_collection(PolyCollection(polys, array=np.array(gap), cmap=FIRE, edgecolors=BG,
                                     linewidths=1.4, clim=(0, 1)))
    r = np.array([pt(v) for v in rim + rim[:1]])
    ax.plot(*r.T, color="white", lw=2.6)
    ax.set_aspect("equal")
    ax.autoscale()
    ax.set_axis_off()
    fig.text(0.02, 0.945, "Edge paths alone do not define the problem: their infimum is 0 in "
             "every genus", size=21, weight="bold")
    fig.text(0.02, 0.902, f"Left: a rhombic tiling of a {2 * n}-gon with {len(cells)} tiles. Cut "
             "each tile into triangles (1, 1, 2): no graph shortcut, and total area 0. "
             "(Colour: drawn tile area.)", size=13, color=SOFT)
    for i, g in enumerate((0, 3)):
        ax = fig.add_axes([0.53 + 0.24 * i, 0.13, 0.205, 0.66])
        rows = [q for q in data["sweep"] if q["genus"] == g]
        e = [q["eps"] for q in rows]
        ax.loglog(e, [q["geodesic"]["score"] for q in rows], "-o", color=HUE[1], lw=2, ms=6)
        ax.loglog(e, [q["edge_graph"]["score"] for q in rows], "-o", color=HUE[0], lw=2, ms=6)
        ax.axhline(TWO_PI, color=INK, lw=1.2, ls=(0, (5, 4)))
        ax.text(9e-4, TWO_PI * 1.1, "2π", size=13)
        ax.text(1.3e-2, 95, "true surface distance", size=12, ha="left")
        ax.text(1.3e-2, 0.62, "edge paths only", size=12, ha="left")
        ax.set_title(f"genus {g}")
        ax.set_xlabel("ε  (cut diagonal has length 2 − ε)")
        ax.set_ylim(0.2, 400)
        ax.grid(True, which="major", lw=0.6)
        if i == 0:
            ax.set_ylabel("area, rescaled to satisfy the constraint")
        else:
            ax.set_yticklabels([])
    save(fig, "02_edge_graph_zero.png")


# ------------------------------------------------------------------------------- 3. descents

def descent():
    R = runs()
    picks = ["sphere_N24_g0_s0", "sphere_N16_g3_s0", "F4_l1_s0", "Klein_l1_s0", "sphere_N16_g4_s0"]
    labels = ["hemisphere, genus 0", "3 handles, genus 3", "Dyck / F4, genus 3",
              "Klein quartic, genus 3", "4 handles, genus 4"]
    fig, ax = plt.subplots(figsize=(13, 7.4))
    for c, k, lab in zip(HUE, picks, labels):
        if k not in R:
            continue
        r = R[k]
        y = [q["score"] for q in r["history"]] + [q["best"] for q in r["anneal_log"]]
        y = np.minimum.accumulate(y) / TWO_PI
        t = np.arange(1, len(y) + 1)
        cut = len(r["history"])
        ax.plot(t[:cut], y[:cut], color=c, lw=2.4, label=f"{lab}  (N = {r['N']}): "
                f"{r['final'] / TWO_PI:.4f} × 2π")
        ax.plot(t[cut - 1:], y[cut - 1:], color=c, lw=2.4, alpha=0.55)
        ax.plot(t[cut - 1], y[cut - 1], "o", color=c, ms=9, mec=BG, mew=2)
    ax.axhline(1, color=INK, lw=1.3, ls=(0, (5, 4)))
    ax.set(xscale="log", yscale="log")
    ax.set_yticks([1, 1.5, 2, 3, 5, 10, 20], ["1", "1.5", "2", "3", "5", "10", "20"])
    ax.minorticks_off()
    ax.set_ylabel("area / 2π, all distance constraints satisfied")
    ax.set_xlabel("step  (dot: end of descent; after it, one step = one flip-annealing move)")
    ax.grid(True, lw=0.6)
    ax.legend(loc="upper right", fontsize=12)
    ax.set_title("Five descents: a fast fall, then a stall just above the 2π line", size=20, pad=16)
    save(fig, "03_descent.png")


# ------------------------------------------------------------------------- 4. final scoreboard

def scoreboard():
    R = [r for k, r in runs().items() if "floor" not in k]
    R.sort(key=lambda r: (r["genus"], r["kind"] != "sphere", r["kind"], r["N"], r["seed"]))
    fig, ax = plt.subplots(figsize=(14, 0.36 * len(R) + 2))
    names = {"sphere": "hemisphere + handles", "F3": "Fermat cubic", "F4": "Dyck / F4",
             "Klein": "Klein quartic", "F5": "Fermat quintic", "Macbeath": "Macbeath"}
    y, ticks, prev = 0.0, [], None
    for r in R:
        if prev is not None and r["genus"] != prev:
            y += 0.8
            ax.axhline(y - 0.9, color=GRID, lw=1)
        prev = r["genus"]
        a, b = r["final"] / TWO_PI, r["fine"]["score"] / TWO_PI
        ax.plot([a, b], [y, y], color="#5a5a78", lw=2, zorder=1)
        ax.plot(a, y, "o", color=HUE[0], ms=9, mec=BG, mew=1.5, zorder=3)
        ax.plot(b, y, "o", color=HUE[1], ms=9, mec=BG, mew=1.5, zorder=2)
        ax.text(max(a, b) * 1.012, y, f"{a:.3f} / {b:.3f}", va="center", size=9.5, color=SOFT)
        kind = "hemisphere" if r["kind"] == "sphere" and not r["genus"] else names[r["kind"]]
        ticks.append((y, f"g = {r['genus']}   {kind}, N = {r['N']}"
                      + (" (seed 2)" if r["seed"] else "")))
        y += 1
    ax.axvline(1, color=INK, lw=1.4, ls=(0, (5, 4)))
    ax.set_yticks([t for t, _ in ticks], [s for _, s in ticks], size=10.5)
    ax.set_ylim(y, -1)
    ax.set_xscale("log")
    top = max(max(r["final"], r["fine"]["score"]) for r in R) / TWO_PI
    ax.set_xlim(0.82, top * 1.35)
    tk = [t for t in (0.85, 1, 1.1, 1.25, 1.5, 2, 3, 4, 6, 8) if t < top * 1.1]
    ax.set_xticks(tk, [str(t) for t in tk])
    ax.minorticks_off()
    ax.grid(True, axis="x", lw=0.6)
    ax.set_xlabel("area / 2π", loc="right")
    ax.plot([], [], "o", color=HUE[0], ms=9, label="constraint at the N rim vertices")
    ax.plot([], [], "o", color=HUE[1], ms=9, label="same metric, constraint at 4N rim points")
    ax.legend(loc="lower center", bbox_to_anchor=(0.4, -0.11), ncol=2, fontsize=12)
    ax.set_title("Checked on a fine rim, nothing falls below 2π", size=19, pad=16)
    save(fig, "04_scoreboard.png")


# ------------------------------------------------------------------------------ 5. convergence

def convergence():
    R = runs()
    fig, ax = plt.subplots(figsize=(11.5, 7))
    rows = sorted((r for k, r in R.items() if r["kind"] == "sphere" and r["genus"] == 0),
                  key=lambda r: r["N"])
    N = [r["N"] for r in rows]
    ax.axhline(1, color=INK, lw=1.3, ls=(0, (5, 4)))
    ax.text(39.8, 1.0025, "2π (proved minimum)", ha="right", size=12)
    for c, key, lab in ((HUE[1], lambda r: r["fine"]["score"], "checked at 4N rim points"),
                        (HUE[0], lambda r: r["final"], "checked at the N rim vertices")):
        y = np.array([key(r) for r in rows]) / TWO_PI
        ax.plot(N, y, "-o", color=c, lw=2.4, ms=10, mec=BG, mew=1.5, label=lab)
        for n, v in zip(N, y):
            up = c == HUE[1]
            ax.annotate(f"{v:.3f}", (n, v), xytext=(0, 11 if up else -20),
                        textcoords="offset points", ha="center", size=11, color=SOFT)
    ax.set_xticks(N)
    ax.set_xlim(6.5, 40)
    ax.margins(y=0.12)
    ax.set_xlabel("rim edges N")
    ax.set_ylabel("area / 2π")
    ax.grid(True, axis="y", lw=0.6)
    ax.legend(loc="upper right", fontsize=13)
    ax.set_title("Solved case, genus 0: both checks come down to 2π",
                 size=16, pad=14)
    save(fig, "05_convergence.png")


# ---------------------------------------------------------------------- 6. landscape slice

def landscape():
    d = np.load(OUT / "landscape.npz")
    fig, ax = plt.subplots(figsize=(11.5, 9))
    a, st = d["area"] / TWO_PI, d["stretch"]
    ok = np.isfinite(a)
    A = np.where(ok, a, np.nan)
    im = ax.pcolormesh(d["u"], d["v"], A.T, cmap=FIRE, shading="gouraud",
                       vmin=np.nanmin(A), vmax=np.nanquantile(A, 0.97))
    ax.contour(d["u"], d["v"], A.T, levels=14, colors="white", linewidths=0.6, alpha=0.5)
    S = np.where(np.isfinite(st), st, 9.0)
    ax.contourf(d["u"], d["v"], S.T, levels=[1.001, 99], colors=[BG], alpha=0.62)
    ax.contour(d["u"], d["v"], S.T, levels=[1.001], colors=["#19e0ff"], linewidths=3)
    ax.plot(0, 0, "*", ms=26, color="white", mec=BG, mew=1.5)
    ax.annotate("optimised metric", (0, 0), xytext=(-20, 0), textcoords="offset points",
                size=13, ha="right", va="center", weight="bold")
    cb = fig.colorbar(im, ax=ax, fraction=0.04, pad=0.02)
    cb.outline.set_visible(False)
    cb.set_label("area / 2π")
    ax.set_xlabel("direction A (random, feasible)")
    ax.set_ylabel("direction B (random)")
    ax.set_title("A slice of metric space (Dyck surface, genus 3)", size=18, pad=40)
    ax.text(0, 1.02, "Inside the cyan curve every distance constraint holds. The region is "
            "convex and the area is concave,\nso minima sit on its boundary. "
            "Left of the coloured part, some triangle inequality fails.",
            transform=ax.transAxes, color=SOFT, size=12)
    save(fig, "06_landscape.png")


# ----------------------------------------------------------------- 7. symmetric starting surfaces

def disk_layout(faces, p, q_out=0):
    """Develop a regular {3, p} surface into the Poincare disk, one copy of each face."""
    side = 2 * np.arccosh(np.cos(np.pi / 3) / np.sin(np.pi / p))
    look = {}
    for f, t in enumerate(faces):
        for i in range(3):
            look[(t[i], t[(i + 1) % 3])] = f

    def third(a, b):
        """Apex to the left of a -> b of the equilateral triangle on ab."""
        w = (b - a) / (1 - np.conj(a) * b)
        z = w / abs(w) * np.exp(1j * 2 * np.pi / p) * np.tanh(side / 2)
        return (z + a) / (1 + np.conj(a) * z)
    star = [f for f, t in enumerate(faces) if q_out in t]
    r, place, todo = np.tanh(side / 2), {}, deque()
    f = star[0]
    for k in range(len(star)):
        t = faces[f]
        i = t.index(q_out)
        z = {t[i]: 0j, t[(i + 1) % 3]: r * np.exp(2j * np.pi * k / p),
             t[(i + 2) % 3]: r * np.exp(2j * np.pi * (k + 1) / p)}
        place[f] = [z[v] for v in t]
        todo.append((f, 0))
        f = look[(t[i], t[(i + 2) % 3])] if (t[i], t[(i + 2) % 3]) in look else f
    depth = {f: 0 for f in place}
    while todo:
        f, d = todo.popleft()
        t, z = faces[f], place[f]
        for i in range(3):
            g = look[(t[(i + 1) % 3], t[i])]
            if g in place:
                continue
            tg = faces[g]
            j = tg.index(t[(i + 1) % 3])
            w = [0j] * 3
            w[j], w[(j + 1) % 3] = z[(i + 1) % 3], z[i]
            w[(j + 2) % 3] = third(w[j], w[(j + 1) % 3])
            place[g], depth[g] = w, d + 1
            todo.append((g, d + 1))
    return place, depth


def hyper_edge(a, b, m=14):
    w = (b - a) / (1 - np.conj(a) * b)
    t = np.tanh(np.arctanh(min(abs(w), 1 - 1e-12)) * np.linspace(0, 1, m)) * w / abs(w)
    return (t + a) / (1 + np.conj(a) * t)


def symmetric_starts():
    fig = plt.figure(figsize=(18, 7.6))
    items = [("Klein quartic", hurwitz(7), 7, 3), ("Dyck / Fermat quartic", fermat(4), 8, 3),
             ("Macbeath surface", hurwitz(8), 7, 7)]
    for k, (name, faces, p, g) in enumerate(items):
        ax = fig.add_axes([0.01 + 0.33 * k, 0.02, 0.32, 0.76])
        place, depth = disk_layout(faces, p)
        assert len(place) == len(faces)
        top = max(depth.values())
        for f, z in place.items():
            e = np.concatenate([hyper_edge(z[i], z[(i + 1) % 3]) for i in range(3)])
            c = "#ffffff" if depth[f] == 0 else FIRE(0.95 - 0.78 * (depth[f] - 1)
                                                      / max(top - 1, 1))
            ax.fill(e.real, e.imag, facecolor=c, edgecolor=c if depth[f] == 0 else BG,
                    lw=0.9)
        t = np.linspace(0, 2 * np.pi, 400)
        ax.plot(np.cos(t), np.sin(t), color="#47475e", lw=1.2)
        ax.text(0, 0, "removed\nstar", ha="center", va="center", color=BG, size=11,
                weight="bold")
        ax.set(xlim=(-1.02, 1.02), ylim=(-1.02, 1.02), aspect="equal")
        ax.set_axis_off()
        fig.text(0.17 + 0.33 * k, 0.80, f"{name}  ·  genus {g}  ·  {len(faces)} triangles",
                 ha="center", size=14, weight="bold")
    fig.text(0.02, 0.945, "Symmetric starting triangulations, unrolled in the hyperbolic disk",
             size=21, weight="bold")
    fig.text(0.02, 0.892, "Each triangle appears once. Removing the white star opens the "
             "boundary circle; colour runs from bright to dark with distance from it, in "
             "triangle steps.", size=13, color=SOFT)
    save(fig, "07_symmetric_starts.png")


ALL = dict(surfaces=surfaces, edge_graph=edge_graph, descent=descent, scoreboard=scoreboard,
           convergence=convergence, landscape=landscape, symmetric=symmetric_starts)

if __name__ == "__main__":
    for name in sys.argv[1:] or ALL:
        ALL[name]()
