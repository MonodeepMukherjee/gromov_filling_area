"""Figure 1: the Klein quartic as a glued 14-gon, with its 24 heptagons in 8 colours."""
import math
import sys
import textwrap

import numpy as np

from look import DPI, HUES, INK, INK2, plt, footer, heading, rgb, save
from surface import AP, PI, RC, partner
from tiling import Tiling

TINT = (0., .20, .38)


def palette(tiling):
    """RGB of the 24 heptagons: one hue per triple, three tints inside a triple."""
    out = np.zeros((24, 3))
    first = [tiling.heptagon[tiling.one]]
    for c in range(8):
        members = sorted(set(tiling.heptagon[tiling.colour == c]), key=lambda h: (h not in first, h))
        hue = (c - tiling.colour[tiling.one]) % 8           # the central triple is blue
        for i, h in enumerate(members):
            out[h] = (1 - TINT[i]) * np.array(rgb(HUES[hue])) + TINT[i]
    return out


def side_radius(t):
    """|w| of the boundary of the 14-gon in direction t."""
    u = (t + PI / 14) % (PI / 7) - PI / 14
    return np.tanh(np.arctanh(np.tanh(AP) / np.cos(u)) / 2)


def raster(size, hole=.40, ghost=.80, over=2, line=.020):
    """RGBA image of the unit disc."""
    t = Tiling()
    col, n = palette(t), size * over
    out = np.empty((size, size, 4))
    step = 100
    for a in range(0, size, step):
        b = min(size, a + step)
        y = 1 - (np.arange(a * over, b * over) + .5) * 2 / n
        x = (np.arange(n) + .5) * 2 / n - 1
        w = x[None] + 1j * y[:, None]
        rad = np.abs(w)
        inside = rad < .9985
        z = np.where(inside, w, 0)
        hep, _, d, g = t.fold(z)
        c = col[hep]
        odd = t.parity[g]
        c = c * (1 - .10 * odd)[..., None]                  # the 336 mirror triangles
        edge = np.clip((d[..., 2] - line) / (.35 * line), 0, 1)[..., None]
        c = c * edge + (1 - edge)                           # white seams between heptagons
        dom = rad <= side_radius(np.angle(z))
        c = np.where(dom[..., None], c, c * (1 - ghost) + ghost)
        c = np.where((rad < math.tanh(hole / 2))[..., None], 1., c)
        rgba = np.concatenate([c, inside[..., None]], -1)
        k = b - a
        rgba[..., :3] *= rgba[..., 3:]
        out[a:b] = rgba.reshape(k, over, size, over, 4).mean((1, 3))
    alpha = np.maximum(out[..., 3:], 1e-9)
    out[..., :3] /= alpha
    return np.clip(out, 0, 1)


def polygon_axes(ax, hole=.40, labels=True, color=INK):
    """14-gon outline, rim of the hole, and side labels: equal numbers are glued."""
    t = np.linspace(0, 2 * PI, 1401)
    ax.plot(side_radius(t) * np.cos(t), side_radius(t) * np.sin(t), color=color, lw=2.2, zorder=5)
    h = math.tanh(hole / 2)
    ax.plot(h * np.cos(t), h * np.sin(t), color=color, lw=3, zorder=6)
    if labels:
        for j in range(1, 14, 2):
            for s in (j, partner(j, 5)):
                a, r = 2 * PI * s / 14, side_radius(0) + .062
                ax.text(r * math.cos(a), r * math.sin(a), str((j + 1) // 2), ha="center",
                        va="center", fontsize=11.5, fontweight="semibold", color=INK, zorder=7,
                        bbox=dict(boxstyle="circle,pad=0.24", fc="white", ec=INK2, lw=.9))


def main(size=2600):
    fig = plt.figure(figsize=(14, 10.2))
    heading(fig, "The Klein quartic: 24 heptagons on one glued 14-gon",
            "Sides with equal numbers are glued. The result has genus 3 and 168 rotational "
            "symmetries, the most a genus-3 surface can have.", x=.045, top=.965, gap=.044)
    ax = fig.add_axes([.03, .055, .60, .60 * 14 / 10.2])
    ax.imshow(raster(size), extent=(-1, 1, -1, 1), interpolation="lanczos", zorder=1)
    polygon_axes(ax)
    ax.set(xlim=(-1.005, 1.005), ylim=(-1.005, 1.005), aspect="equal")
    ax.axis("off")
    x, y = .665, .825
    blocks = [
        ("8 colours, 3 tints", "The 24 heptagons form 8 triples. A rotation by 1/7 turn about one "
         "heptagon also turns the other two of its colour. The blue triple is the centre and the "
         "two corner points of the 14-gon."),
        ("336 triangles", "The mirror lines cut the surface into 336 equal triangles, shown light "
         "and dark. A symmetry or a mirror image carries any one of them to any other."),
        ("The hole", "Removing a disc turns the closed surface into a filling of a circle. Only "
         "symmetries that fix the disc survive: 7 rotations and 7 reflections at a heptagon "
         "centre, and fewer at any other point."),
        ("The question", "Put any metric on the holed surface so that the rim has length 2π and "
         "no shortcut joins two rim points. Can the area drop below 2π, the area of a "
         "hemisphere?")]
    for title, text in blocks:
        text = textwrap.fill(text, 52)
        fig.text(x, y, title, fontsize=14, fontweight="semibold", va="top")
        fig.text(x, y - .031, text, fontsize=11.5, color=INK2, va="top", linespacing=1.5)
        y -= .075 + .0232 * (text.count("\n") + 1)
    footer(fig, "Poincaré disc model. The pale region repeats the pattern outside the 14-gon. Every "
                "heptagon has the same hyperbolic size.", x=.045, y=.02)
    save(fig, "01_klein_quartic_tessellation")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else round(.60 * 14 * DPI))
