"""Figure 3: the cost of the hyperbolic metric for every position of the hole."""
import numpy as np
from scipy.interpolate import RegularGridInterpolator

from fig_tessellation import side_radius
from look import INK, INK2, ORANGE, SEQ, SURFACE, heading, plt, save
from round_hole import OUT, best_at
from surface import PI
from tiling import Tiling

LO, HI = 2.8, 9.8


def cost_map(k, size):
    """Best cost over hole radii at each pixel of one mirror wedge, copied to the 14-gon."""
    x = (np.arange(size) + .5) * 2 / size - 1
    w = .90 * (x[None] - 1j * x[:, None])
    t, rad = np.angle(w), np.abs(w)
    inside = rad <= side_radius(t)
    # the wedge between corner rays pi/14 and 3 pi/14 (the mirrors run through the corners)
    b = np.mod(t - PI / 14, 2 * PI / 7)
    b = np.where(b > PI / 7, 2 * PI / 7 - b, b) + PI / 14
    grid_r, grid_t = np.linspace(0, 1, 121), np.linspace(PI / 14, 3 * PI / 14, 61)
    pts = grid_r[:, None] * side_radius(grid_t)[None] * np.exp(1j * grid_t)[None]
    cache = OUT / f"puncture_map_k{k}.npy"                   # delete the file to recompute (1 min)
    if not cache.exists():
        np.save(cache, best_at(k, pts.ravel())[:, 0].reshape(pts.shape).astype(np.float32))
    val = np.load(cache)
    f = RegularGridInterpolator((grid_r, grid_t), val)
    q = np.minimum(rad / side_radius(t), 1)
    z = f(np.stack([q.ravel(), b.ravel()], 1)).reshape(w.shape)
    return np.where(inside, z, np.nan), val


def main(size=1500):
    fig = plt.figure(figsize=(14, 8.6))
    heading(fig, "Where to cut the hole: heptagon centres are best on the Klein quartic",
            "Cost of the hyperbolic metric at every position of a round hole, with the best radius "
            "at that position.\nThe hemisphere costs 1. Lighter is cheaper.",
            x=.045, top=.957, gap=.052)
    tiling = Tiling()
    for i, (k, name) in enumerate(((5, "Klein quartic"), (3, "Wiman's curve y² = x⁷ − 1"))):
        ax = fig.add_axes([.035 + .405 * i, .10, .40, .40 * 14 / 8.6])
        img, val = cost_map(k, size)
        print(name, val.min(), val.max())
        im = ax.imshow(img, extent=(-.9, .9, -.9, .9), cmap=SEQ, vmin=LO, vmax=HI, zorder=1)
        t = np.linspace(0, 2 * PI, 1401)
        ax.plot(side_radius(t) * np.cos(t), side_radius(t) * np.sin(t), color=INK, lw=1.8)
        if k == 5:                                          # outlines of the heptagons
            x = np.linspace(-.9, .9, 1100)
            w = x[None] + 1j * x[:, None]
            ok = np.abs(w) <= side_radius(np.angle(w))
            d = tiling.fold(np.where(ok, w, 0))[2][..., 2]
            ax.contour(x, x, np.where(ok, d, np.nan), levels=[.012], colors=[SURFACE],
                       linewidths=.9, zorder=2)
        ax.plot(0, 0, "o", ms=13, color=ORANGE, mec=SURFACE, mew=2, zorder=5)
        ax.annotate(f"best {val.min():.2f}", (0, 0), (0, -.115), ha="center", va="top",
                    fontsize=12, fontweight="semibold", zorder=6,
                    bbox=dict(boxstyle="round,pad=.25", fc=SURFACE, ec="none", alpha=.92))
        ax.set(xlim=(-.9, .9), ylim=(-.9, .9), aspect="equal")
        ax.axis("off")
        fig.text(.035 + .405 * i + .20, .098, name, fontsize=15, fontweight="semibold", ha="center",
                 va="top")
        fig.text(.035 + .405 * i + .20, .066, f"costs from {val.min():.2f} to {val.max():.2f}",
                 fontsize=11.5, color=INK2, ha="center", va="top")
    cax = fig.add_axes([.885, .25, .016, .40])
    cb = fig.colorbar(im, cax=cax, ticks=range(3, 10))
    cb.outline.set_visible(False)
    fig.text(.885, .672, "cost", fontsize=11.5, color=INK2)
    save(fig, "03_puncture_map")


if __name__ == "__main__":
    main()
