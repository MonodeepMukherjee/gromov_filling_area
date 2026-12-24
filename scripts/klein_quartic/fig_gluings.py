"""Figure 2: the same 14-gon with four side pairings, and what each costs."""
import json
import math

import numpy as np

from fig_tessellation import side_radius
from look import HUES, INK, INK2, RES, SURFACE, footer, heading, plt, rgb, save
from surface import PI, genus

R = .82
TITLE = {1: "Sphere", 3: "Wiman's curve", 5: "Klein quartic", 7: "Wiman's curve"}
SUB = {1: "k = 1, genus 0, the control", 3: "k = 3, genus 3, hole at a generic point",
       5: "k = 5, genus 3, hole at a heptagon", 7: "k = 7, genus 3, hole at a Weierstrass point"}


def tint(h, a):
    return tuple((1 - a) * np.array(rgb(h)) + a)


def wheel(ax, k, r=R):
    """14 sectors coloured by glued pair, handle paths, and chords between linked rim points."""
    h, mid = math.tanh(r / 2), side_radius(0)
    pair = {}
    for i, j in enumerate(range(1, 14, 2)):
        pair[j] = pair[(j + k) % 14] = i
    for s in range(14):
        t = np.linspace(-PI / 14, PI / 14, 60) + 2 * PI * s / 14
        x = side_radius(t) * np.exp(1j * t)
        inner = h * np.exp(1j * t[::-1])
        z = np.r_[x, inner]
        c = HUES[pair[s]]
        ax.fill(z.real, z.imag, color=tint(c, .66), lw=0, zorder=1)
        ax.plot(x.real, x.imag, color=c, lw=4.5, zorder=4, solid_capstyle="butt")
        e = np.exp(2j * PI * s / 14)
        ax.plot(*np.array([[h * e.real, h * e.imag], [mid * e.real, mid * e.imag]]).T, color=c,
                lw=2.4, zorder=3)
    for s in range(14):
        e = np.exp(1j * (2 * s + 1) * PI / 14)
        ax.plot([h * e.real, side_radius(PI / 14) * e.real],
                [h * e.imag, side_radius(PI / 14) * e.imag], color=SURFACE, lw=1.4, zorder=2)
    t = np.linspace(0, 2 * PI, 400)
    ax.fill(h * np.cos(t), h * np.sin(t), color=SURFACE, zorder=5)
    for j in range(1, 14, 2):
        a, b = (h * np.exp(2j * PI * q / 14) for q in (j, j + k))
        ax.plot([a.real, b.real], [a.imag, b.imag], color=SURFACE, lw=6, zorder=6)
        ax.plot([a.real, b.real], [a.imag, b.imag], color=HUES[pair[j]], lw=2.6, zorder=6)
    ax.plot(h * np.cos(t), h * np.sin(t), color=INK, lw=2.6, zorder=7)
    for s in range(14):
        e = h * np.exp(2j * PI * s / 14)
        ax.plot(e.real, e.imag, "o", ms=7.5, color=HUES[pair[s]], mec=SURFACE, mew=1.4, zorder=8)
    ax.set(xlim=(-.93, .93), ylim=(-.93, .93), aspect="equal")
    ax.axis("off")


def bounds():
    out = {}
    for e in json.loads((RES / "bounds.json").read_text()):
        out[e["k"], e["r"], e["kind"]] = e["value"]
    return out


def main():
    b = bounds()
    fig = plt.figure(figsize=(14, 7.9))
    heading(fig, "Four gluings compared: the further the handles reach, the more area they cost",
            "One hyperbolic 14-gon with the same hole, glued in four ways: side j to side j + k. "
            "Colours show which sides are glued.\nEach chord in the hole joins the two rim points "
            "that a handle links directly.", x=.045, top=.955, gap=.056)
    wid = .222
    for i, k in enumerate((1, 3, 5, 7)):
        x = .045 + i * (wid + .0075)
        ax = fig.add_axes([x, .375, wid, wid * 14 / 7.9])
        wheel(ax, k)
        c = x + wid / 2
        fig.text(c, .352, TITLE[k], fontsize=15, fontweight="semibold", ha="center", va="top")
        fig.text(c, .314, SUB[k], fontsize=10.5, color=INK2, ha="center", va="top")
        if k == 1:
            big, small = "1", "exact: the hemisphere"
        else:
            lo = math.floor(1e3 * b[k, R, "lower"]) / 1e3
            up = b.get((k, R, "upper"))
            big = f"{(lo + up) / 2 if up else lo:.1f}"
            small = f"between {lo:.3f} and {math.ceil(1e3 * up) / 1e3:.3f}" if up else f"≥ {lo:.3f}"
        fig.text(c, .270, big + " ×", fontsize=30, fontweight="semibold", ha="center", va="top")
        fig.text(c, .192, small, fontsize=11, color=INK2, ha="center", va="top")
        fig.text(c, .162, f"handles link points {360 * k / 14:.0f}° apart", fontsize=11,
                 color=INK2, ha="center", va="top")
        assert genus(k) == (0 if k == 1 else 3)
    footer(fig, "Large numbers: least area of a metric in the conformal class without shortcuts, "
                "as a multiple of the hemisphere's 2π, for hole radius 0.82 and uniform rim. "
                "Lower ends are certified\nfinite-element bounds. Upper ends are explicit metrics, "
                "audited numerically.", x=.045, y=.028)
    save(fig, "02_four_gluings")


if __name__ == "__main__":
    main()
