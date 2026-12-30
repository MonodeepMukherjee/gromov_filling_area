"""4K figures (3840 x 2160) for visualizations/equivariant_flux.  Usage: flux_render.py [name ...]"""
import glob
import json
import os
import sys

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.cm import ScalarMappable
from matplotlib.colors import LinearSegmentedColormap, Normalize
from mpl_toolkits.mplot3d.art3d import Line3DCollection, Poly3DCollection

import flux_claims
from flux_core import PI, hemisphere_density, rim_w, skew, w_to_g
from flux_field import Field, pairing
from flux_lower import OUT
from flux_upper import disc, hemisphere_w

VIS = os.path.join(OUT, "../../visualizations/equivariant_flux")
BG, INK, DIM, GRID = "#12131a", "#f4f4f6", "#b3b5c2", "#2f3142"
BLUE, ORANGE, AQUA, YELLOW, MAGENTA = "#338ced", "#e76624", "#00a888", "#d28e05", "#e24d8b"
GOOD, BAD, WARN = "#0aac23", "#dc3c3d", "#fbb315"
HEAT = LinearSegmentedColormap.from_list(
    "heat", ["#2a0f5c", "#7b1fa2", "#e24d8b", "#ff8a3c", "#ffe27a"])
plt.rcParams.update({
    "figure.facecolor": BG, "axes.facecolor": BG, "savefig.facecolor": BG, "text.color": INK,
    "axes.labelcolor": INK, "xtick.color": DIM, "ytick.color": DIM, "axes.edgecolor": GRID,
    "font.size": 13, "axes.spines.top": False, "axes.spines.right": False,
    "legend.frameon": False})


def load(pattern):
    return [json.load(open(f)) for f in glob.glob(os.path.join(OUT, pattern))]


def best():
    lo, up = {}, {}
    for d in load("lower_*.json"):
        lo[d["n"]] = max(lo.get(d["n"], 0), d["value"])
    for d in load("upper_*.json"):
        up[d["n"]] = min(up.get(d["n"], 9), d["value"])
    # the smooth hemisphere can beat a coarse mesh
    for c in claims_data()["ceilings"]:
        if c["n"] in up:
            up[c["n"]] = min(up[c["n"]], c["ceiling"])
    return lo, up


def page(title, sub):
    fig = plt.figure(figsize=(16, 9))
    fig.text(.035, .935, title, fontsize=25, weight="bold")
    fig.text(.035, .893, sub, fontsize=14.5, color=DIM)
    return fig


def save(fig, name):
    fig.savefig(os.path.join(VIS, name), dpi=240)
    plt.close(fig)
    print("wrote", name, flush=True)


def cube(ax, lim=1.0):
    for i in range(3):
        for s in ((-1, -1), (-1, 1), (1, -1), (1, 1)):
            e = np.insert(np.array([s, s], float), i, [-1, 1], axis=1)
            ax.plot(*e.T, color="#6a6d85", lw=1.1)
    H = rim_w(3, PI / 3 * np.arange(7))
    ax.plot(*H.T, color="#ffffff", lw=3.5, zorder=10)
    ax.scatter(*H[:6].T, color="#ffffff", s=60, depthshade=False, zorder=11)
    ax.set(xlim=(-lim, lim), ylim=(-lim, lim), zlim=(-lim, lim))
    ax.set_box_aspect((1, 1, 1), zoom=1.0)
    ax.view_init(20, 28)
    ax.axis("off")


def finest(n):
    return max(load(f"lower_n{n}_*.json"), key=lambda d: d["value"])


def field(n):
    d = finest(n)
    return Field(f"lower_n{n}_N{d['N']}_{d['kind']}")


def surfaces():
    F = field(3)
    lo, up = best()
    ceil = {c["n"]: c["ceiling"] for c in claims_data()["ceilings"]}
    P, T, _ = disc(3, 32)
    fig = page("With three axes, the hemisphere is not the cheapest filling",
               "The cube of all possible values of Φ (n = 3). White: the image of the boundary "
               "circle. Colour: flux density of the best closed form, relative to area.")
    nm = Normalize(.85, 1)
    low = np.load(os.path.join(OUT, "upper_n3_m32.npz"))["w"]
    for k, (w, t, a) in enumerate((
            (low, "Least-area surface found", up[3]),
            (hemisphere_w(3, P), "Image of the round hemisphere", ceil[3]))):
        ax = fig.add_axes([-.01 + .46 * k, .06, .47, .76], projection="3d", computed_zorder=False)
        v, s = pairing(F, w, T, 4)
        ax.add_collection3d(Poly3DCollection(w[T], facecolors=HEAT(nm(v / s)), lw=0,
                                             antialiased=False))
        cube(ax)
        first = 1 + 6 * np.arange(32) * np.arange(1, 33) // 2
        for j in range(4, 33, 4):                    # rings and spokes show the shape
            q = np.r_[first[j - 1]:first[j - 1] + 6 * j, first[j - 1]]
            ax.plot(*w[q].T, color="#12131a", lw=.9, alpha=.55)
        for q in range(12):
            z = [first[j - 1] + (q * j) // 2 for j in range(2, 33, 2)]
            ax.plot(*w[[0, *z]].T, color="#12131a", lw=.9, alpha=.55)
        fig.text(.225 + .46 * k, .085, t, ha="center", fontsize=18, weight="bold")
        fig.text(.225 + .46 * k, .045, f"area {a:.4f},  flux {lo[3]:.4f}", ha="center",
                 fontsize=15, color=DIM)
        print(t, v.sum(), s.sum(), (v / s).min())
    cb = fig.colorbar(ScalarMappable(nm, HEAT), cax=fig.add_axes([.93, .2, .014, .55]),
                      extend="min")
    cb.outline.set_visible(False)
    cb.set_label("flux / area   (1 = calibrated)", fontsize=14)
    save(fig, "01_surfaces.png")


def flux():
    F = field(3)
    fig = page("The best flux through the hexagon",
               "Streamlines of the divergence-free field B, the closed form ω written as a "
               "vector field (n = 3). Its flux through any surface on the white hexagon is "
               f"{F.value:.4f}.")
    M = w_to_g(np.eye(3)) - w_to_g(np.zeros(3))          # dg/dw, rows w

    def B(w):
        W = np.einsum("ai,mij,bj->mab", M, skew(F(w), 3), M)
        return np.stack([W[:, 1, 2], W[:, 2, 0], W[:, 0, 1]], -1)
    w0 = np.load(os.path.join(OUT, "upper_n3_m8.npz"))["w"]
    P8, T8, _ = disc(3, 8)
    seed = w0[(P8[:, 0] < PI / 2 - .01)] * .985
    paths = []
    for s in (1, -1):
        x = seed.copy()
        tr = [x]
        for _ in range(170):
            v = B(x)
            v /= np.linalg.norm(v, axis=1)[:, None]
            y = B(x + s * .008 * v)
            y /= np.linalg.norm(y, axis=1)[:, None]
            x = np.clip(x + s * .016 * y, -1, 1)
            tr.append(x)
        paths.append(np.array(tr))
    Q = np.concatenate([paths[1][::-1], paths[0][1:]])
    sp = np.linalg.norm(B(Q.reshape(-1, 3)), axis=1).reshape(Q.shape[:2])
    nm = Normalize(np.quantile(sp, .03), np.quantile(sp, .97))
    for k, view in enumerate(((4, 40), (26, 68))):
        ax = fig.add_axes([-.01 + .46 * k, .08, .47, .79], projection="3d", computed_zorder=False)
        seg = np.stack([Q[:-1], Q[1:]], 2).transpose(1, 0, 2, 3).reshape(-1, 2, 3)
        mv = np.linalg.norm(seg[:, 1] - seg[:, 0], axis=1) > 2e-3
        col = sp[:-1].T.ravel()
        ax.add_collection3d(Line3DCollection(seg[mv], colors=HEAT(nm(col[mv])), lw=1.5, alpha=.9))
        ax.add_collection3d(Poly3DCollection(w0[T8], facecolors="#338ced40", edgecolors="#7fbcff60",
                                             lw=.4))
        cube(ax)
        ax.view_init(*view)
        fig.text(.225 + .46 * k, .05, ("Side view", "Turned and raised")[k],
                 ha="center", fontsize=15, color=DIM)
    cb = fig.colorbar(ScalarMappable(nm, HEAT), cax=fig.add_axes([.93, .2, .014, .55]))
    cb.outline.set_visible(False)
    cb.set_label("|B| in cube coordinates", fontsize=14)
    save(fig, "02_flux.png")


def product():
    """Best certified values already in the repository (product-type weights)."""
    out = {}
    for f in glob.glob(os.path.join(OUT, "../directions/torus_n*_m*.json")):
        d = json.load(open(f))
        out[d["n"]] = max(out.get(d["n"], 0), d["certified"])
    out.update({17: 5.97779, 19: 6.00671, 21: 6.02899})
    return out


def claims_data():
    return json.load(open(os.path.join(OUT, "claims.json")))


def bounds():
    lo, up = best()
    C = [(c["n"], c["ceiling"]) for c in claims_data()["ceilings"] if c["n"] <= 32]
    pr = product()
    for n, v in lo.items():
        pr[n] = max(v, pr.get(n, 0))
    fig = page("How far Strategy B can reach with n axes",
               "Largest genus-independent bound Vₙ. It lies between the orange and blue "
               "curves for n ≤ 8, and below 2π for every finite n.")
    ax = fig.add_axes([.07, .1, .74, .74])
    x, y = np.array(C).T
    a = np.array(sorted(up.items()))
    b = np.array(sorted(pr.items()))
    ax.axhline(2 * PI, color=INK, lw=2, ls=(0, (6, 3)))
    ax.plot(x, y, "o-", color=AQUA, lw=2.4, ms=9, mec=BG, mew=1.5)
    ax.plot(*a.T, "s-", color=ORANGE, lw=2.4, ms=10, mec=BG, mew=1.5)
    ax.plot(*b.T, "o-", color=BLUE, lw=2.4, ms=9, mec=BG, mew=1.5)
    q = [n for n in a[:, 0] if n in pr]
    ax.fill_between(q, [pr[n] for n in q], [up[n] for n in q], color=ORANGE, alpha=.22, lw=0)
    ax.set_xscale("log", base=2)
    tk = [2, 3, 4, 5, 6, 8, 12, 16, 21, 32]
    ax.set_xticks(tk, tk)
    ax.minorticks_off()
    ax.set(xlim=(1.9, 34), ylim=(4.85, 6.36), xlabel="n   (number of antipodal pairs of "
           "boundary points)", ylabel="Riemannian area")
    ax.grid(axis="y", color=GRID)
    ax.tick_params(length=0)
    ax.text(2, 2 * PI + .015, "2π = 6.2832, the conjecture", fontsize=14)
    ax.text(33.5, y[-1], "hemisphere image\n(ceiling, no form\ncan do better)", va="center",
            fontsize=13.5)
    ax.annotate("cheaper surfaces found\n(better ceiling)", (6, up[6]), (3.3, 6.0), fontsize=13.5,
                arrowprops=dict(arrowstyle="-", color=DIM))
    ax.text(21.8, pr[21] - .01, "proved in Lean: 6.0289\n(n = 21, earlier work)", va="center",
            fontsize=13.5)
    ax.annotate("closed forms\n(lower bounds)", (7, pr[7]), (7.4, 5.55), fontsize=13.5,
                arrowprops=dict(arrowstyle="-", color=DIM))
    ax.annotate(f"n = 3:  {pr[3]:.4f} ≤ V₃ ≤ {up[3]:.4f}", (3, pr[3]), (3.25, 5.2), fontsize=16,
                weight="bold", arrowprops=dict(arrowstyle="-", color=DIM))
    ax.annotate("n = 2:  V₂ = π²/2 exactly", (2, PI**2 / 2), (2.2, 4.91), fontsize=14)
    save(fig, "03_bounds.png")


def convergence():
    fig = page("Both sides close in on the value for n = 3 and n = 4",
               "Blue: certified flux of a closed form on a mesh of the cube. Orange: area of an "
               "explicit surface. The true maximum lies between them.")
    lo, up = best()
    ceil = {c["n"]: c["ceiling"] for c in claims_data()["ceilings"]}
    for k, n in enumerate((3, 4)):
        ax = fig.add_axes([.07 + .47 * k, .12, .4, .66])
        a = sorted((d["cells"], d["value"]) for d in load(f"lower_n{n}_*.json"))
        b = sorted((d["triangles"], d["value"]) for d in load(f"upper_n{n}_*.json"))
        ax.axhspan(max(lo[n], product()[n]), up[n], color=MAGENTA, alpha=.35, lw=0)
        ax.axhline(ceil[n], color=AQUA, lw=2.4)
        ax.plot(*zip(*b), "s-", color=ORANGE, lw=2.4, ms=10, mec=BG, mew=1.5)
        ax.plot(*zip(*a), "o-", color=BLUE, lw=2.4, ms=10, mec=BG, mew=1.5)
        ax.set_xscale("log")
        ax.set(xlabel="cells in the mesh")
        ax.margins(y=.12)
        ax.grid(axis="y", color=GRID)
        ax.tick_params(length=0)
        fig.text(.07 + .47 * k, .81, f"n = {n}:  {max(lo[n], product()[n]):.4f} ≤ V ≤ {up[n]:.4f}",
                 fontsize=18, weight="bold")
        ax.text(20 if n == 3 else 40, ceil[n] + .008, f"round hemisphere {ceil[n]:.4f}")
        ax.annotate("surfaces", b[-2], (0, 16), textcoords="offset points", ha="center")
        ax.annotate("closed forms", a[1], (14, -18), textcoords="offset points")
    save(fig, "04_convergence.png")


def origin():
    d = claims_data()["missing_origin"]
    assert d["lipschitz_margin"] > 0 > d["phi2_on_bump_rim_max"]
    fig = page("Φ need not hit the origin",
               "Seen from above, n = 3. Each curve is where one coordinate of Φ vanishes. "
               "Φ = 0 only where all three meet.")
    k = 700
    t = np.linspace(-1, 1, k)
    X, Y = np.meshgrid(t, t)
    R = np.hypot(X, Y)
    x = flux_claims.unit(R.clip(0, 1) * PI / 2, np.arctan2(Y, X)).reshape(-1, 3)
    g = [(d_ := np.arccos(np.clip(x @ flux_claims.unit(np.array(PI / 2), np.array(j * PI / 3)), -1, 1)))
         * 2 - PI for j in range(3)]
    flat = np.stack(g, -1).reshape(k, k, 3)
    bump = flux_claims.phi_bump(x)[0].reshape(k, k, 3)
    nm = Normalize(0, 2.0)
    CM = LinearSegmentedColormap.from_list("night", ["#ffe27a", "#e24d8b", "#5b2a9d", "#1b1640"])
    for j, (F, title, z) in enumerate((
            (flat, "Round hemisphere: the curves meet, Φ(pole) = 0", 0),
            (bump, "With a bump: no common point, Φ ≠ 0 everywhere", 1))):
        ax = fig.add_axes([.025 + .455 * j, .07, .45, .74])
        for a, lim in ((ax, 1.18), (None, .13)):
            if a is None:
                a = ax.inset_axes([1.17, .3, .8, .8], transform=ax.transData)
                a.set_xticks([]), a.set_yticks([])
                for s in a.spines.values():
                    s.set(visible=True, color=INK, lw=1.6)
            m = np.ma.masked_where(R > 1, np.abs(F).max(-1))
            a.imshow(m, extent=(-1, 1, -1, 1), origin="lower", cmap=CM, norm=nm,
                     interpolation="bilinear")
            for q, c in enumerate(("#ffffff", "#5fb0ff", "#4fe3c1")):
                a.contour(X, Y, np.ma.masked_where(R > 1, F[..., q]), [0], colors=c,
                          linewidths=3.2)
            if j:
                th = np.linspace(0, 2 * PI, 300)
                e = np.cos(d["bump_radius"]) * flux_claims.C0 + np.sin(d["bump_radius"]) * (
                    np.cos(th)[:, None] * np.cross([0, 1., 0], flux_claims.C0)
                    + np.sin(th)[:, None] * np.array([0, 1., 0]))
                r = np.arccos(e[:, 2]) * 2 / PI
                a.plot(r * np.cos(np.arctan2(e[:, 1], e[:, 0])),
                       r * np.sin(np.arctan2(e[:, 1], e[:, 0])), color=ORANGE, lw=3)
            a.set(xlim=(-lim, lim), ylim=(-lim, lim), aspect="equal")
        ax.set(xlim=(-1.18, 2))
        ax.add_patch(plt.Rectangle((-.13, -.13), .26, .26, fill=False, ec=INK, lw=1.4))
        ax.axis("off")
        for q in range(3):
            for s in (0, 1):
                a = q * PI / 3 + s * PI
                ax.plot(np.cos(a), np.sin(a), "o", ms=11, color=INK, mec=BG)
                ax.text(1.09 * np.cos(a), 1.09 * np.sin(a), f"p{'₁₂₃'[q]}" + ("′" if s else ""),
                        ha="center", va="center", fontsize=15)
        fig.text(.035 + .455 * j, .835, title, fontsize=16, weight="bold")
    h = [plt.Line2D([], [], color=c, lw=3.2) for c in ("#ffffff", "#5fb0ff", "#4fe3c1", ORANGE)]
    fig.legend(h, ["Φ₁ = 0", "Φ₂ = 0", "Φ₃ = 0", "bump: lengths × 1.6"], ncol=4,
               loc="lower center", bbox_to_anchor=(.46, .012), fontsize=14)
    cb = fig.colorbar(ScalarMappable(nm, CM), cax=fig.add_axes([.935, .2, .013, .5]), extend="max")
    cb.outline.set_visible(False)
    cb.set_label("max |Φₖ|", fontsize=14)
    save(fig, "05_origin.png")


def rimloss():
    fig = page("Why no finite n can give 2π",
               "Area of the hemisphere as seen by Φ, as a share of its true area. Between "
               "neighbouring rim points the gradients nearly align, and area is lost.")
    k = 640
    t = np.linspace(-1, 1, k)
    X, Y = np.meshgrid(t, t)
    R = np.hypot(X, Y)
    nm = Normalize(.5, 1)
    ceil = {c["n"]: c for c in claims_data()["ceilings"]}
    for j, n in enumerate((2, 3, 4, 6, 12, 21)):
        ax = fig.add_axes([.035 + .295 * (j % 3), .465 - .425 * (j // 3), .275, .37])
        In = R < .9995
        d = np.full(R.shape, np.nan)
        # equal-area radius: polar angle r is drawn at sqrt(1 - cos r)
        d[In] = hemisphere_density(n, np.arccos(1 - R[In]**2), np.arctan2(Y, X)[In])
        ax.imshow(np.ma.masked_invalid(d), extent=(-1, 1, -1, 1), origin="lower", cmap=HEAT,
                  norm=nm, interpolation="bilinear")
        a = PI * np.arange(2 * n) / n
        ax.plot(1.03 * np.cos(a), 1.03 * np.sin(a), "o", ms=6, color=INK)
        ax.set(xlim=(-1.08, 2.25), ylim=(-1.08, 1.08), aspect="equal")
        ax.axis("off")
        ax.text(1.17, .35, f"n = {n}", fontsize=22, weight="bold")
        ax.text(1.17, -.02, f"at most {ceil[n]['ceiling']:.4f}", fontsize=14)
        ax.text(1.17, -.3, f"{100 * ceil[n]['ceiling'] / 2 / PI:.1f}% of 2π", fontsize=14,
                color=DIM)
    cb = fig.colorbar(ScalarMappable(nm, HEAT), cax=fig.add_axes([.94, .2, .013, .5]),
                      extend="min")
    cb.outline.set_visible(False)
    cb.set_label("share of the area seen", fontsize=14)
    save(fig, "06_rim_loss.png")


def singular():
    d = claims_data()
    fig = page("A singularity at the origin does not help",
               "Left: the suggested form breaks the pointwise bound near 0. Right: with the "
               "opposite sign rule, the two half circles cancel.")
    ax = fig.add_axes([.07, .13, .4, .66])
    x, y = np.array(d["singular"]).T
    ax.axhspan(1e-1, 1, color=GOOD, alpha=.25, lw=0)
    ax.loglog(x, y / y[0] * 1, "o-", color=MAGENTA, lw=3, ms=12, mec=BG, mew=1.5)
    ax.set(xlabel="distance |y| from the origin", ylabel="comass of dα, scaled to 1 at |y| = 1",
           ylim=(1e-1, 3e4))
    ax.grid(color=GRID, which="major")
    ax.tick_params(length=0, which="both")
    ax.text(.0105, .3, "allowed: at most 1", fontsize=14)
    ax.text(.045, 900, "grows like 1 / |y|²", fontsize=16)
    fig.text(.07, .82, "α = |y|⁻² Σ cᵢⱼ (yᵢ dyⱼ − yⱼ dyᵢ)", fontsize=17, weight="bold")
    ax = fig.add_axes([.57, .13, .38, .66])
    for k, (key, name) in enumerate((("A*alpha=+alpha", "A*α = +α"),
                                     ("A*alpha=-alpha", "A*α = −α"))):
        v = d["parity"][key]
        for j, (q, c) in enumerate(zip([*v, round(sum(v), 9) + 0.], (BLUE, ORANGE, AQUA))):
            ax.bar(k * 4 + j, q, .82, color=c)
            ax.text(k * 4 + j, q + (.12 if q >= -.01 else -.12), f"{q:.2f}", ha="center",
                    va="bottom" if q >= -.01 else "top", fontsize=15)
        ax.text(k * 4 + 1, 5.45, name, ha="center", fontsize=17, weight="bold")
    ax.axhline(0, color=DIM, lw=1.4)
    ax.set(ylim=(-2.2, 6), xticks=[], ylabel="integral along the rim")
    ax.grid(axis="y", color=GRID)
    ax.set_axisbelow(True)
    ax.tick_params(length=0)
    ax.legend([plt.Rectangle((0, 0), 1, 1, color=c) for c in (BLUE, ORANGE, AQUA)],
              ["first half circle", "second half circle", "whole circle"], loc="lower center",
              bbox_to_anchor=(.5, -.13), ncol=3, fontsize=14)
    fig.text(.57, .82, "Which 1-forms survive on the rim", fontsize=17, weight="bold")
    save(fig, "07_singularity_and_parity.png")


ALL = dict(surfaces=surfaces, flux=flux, bounds=bounds, convergence=convergence, origin=origin,
           rimloss=rimloss, singular=singular)
if __name__ == "__main__":
    os.makedirs(VIS, exist_ok=True)
    for name in sys.argv[1:] or ALL:
        ALL[name]()
