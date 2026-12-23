"""Figure: where on the round hemisphere each calibration catches area.

Each disk is the unit hemisphere in Lambert's equal-area projection. Colour is the efficiency
(G^* omega) / (largest Holmes-Thompson comass) of ``hemisphere.py``; its average over the disk is
the certified fraction of 2 pi.
"""

from __future__ import annotations

import sys

import numpy as np

from hemisphere import efficiency
from style import INK, INK2, RES, SEQ, footer, heading, plt, save
from verify_whitney import Certificate


def disk(cert, m):
    """Efficiency on an m x m equal-area picture of the hemisphere; NaN outside."""
    s = (np.arange(m) + 0.5) / m * 2 - 1
    X, Y = np.meshgrid(s, s)
    r2 = X**2 + Y**2
    inside = r2 < 1
    z, t = 1 - r2[inside], np.sqrt(2 - r2[inside])
    P = np.column_stack([X[inside] * t, Y[inside] * t, z])
    out = np.full(X.shape, np.nan)
    val = np.concatenate([efficiency(cert, c) for c in np.array_split(P, max(1, len(P) // 400000))])
    out[inside] = np.where(np.isnan(val), 0, val)
    return out


def main(cases=((4, 1), (7, 1), (9, 1)), m=1500):
    fig = plt.figure(figsize=(15, 7.75))
    n_last = cases[-1][0]
    certs = [Certificate(RES / f"whitney_n{n}_k{k}.txt.gz") for n, k in cases]
    vals = [(c, disk(c, m)) for c in certs]
    share = [2 * c.flux() / (c.k**2 * c.top * c.n**2) for c in certs]
    heading(fig, f"More distance functions see more of the hemisphere: 75.0% with 4 pairs of points, "
                 f"{np.floor(1000*share[-1])/10:.1f}% with {n_last}",
            "Share of area that a genus-free calibration detects at each point of the round "
            "hemisphere, seen from above. The average over the disk is a proven lower bound\nfor "
            "every filling of any genus, as a fraction of 2π. Dots on the rim are the points whose "
            "distance functions are used.")
    w = 0.27
    for i, ((c, V), s) in enumerate(zip(vals, share)):
        x = 0.05 + i * (w + 0.03)
        ax = fig.add_axes([x, 0.215, w, w * 15 / 7.75])
        im = ax.imshow(V, origin="lower", extent=(-1, 1, -1, 1), cmap=SEQ, vmin=0.5, vmax=0.9,
                       interpolation="antialiased")
        im.set_clip_path(plt.Circle((0, 0), 0.9985, transform=ax.transData))
        ax.add_patch(plt.Circle((0, 0), 1, fill=False, ec=INK, lw=1.2))
        a = np.pi * np.arange(2 * c.n) / c.n
        ax.plot(np.cos(a), np.sin(a), "o", ms=7.5, color=INK, mec="white", mew=1.6, clip_on=False)
        ax.set_xlim(-1.04, 1.04), ax.set_ylim(-1.04, 1.04), ax.axis("off")
        fig.text(x + 0.008, 0.155, f"{np.floor(1000*s+1e-6)/10:.1f}%", fontsize=30, fontweight="semibold", va="center")
        fig.text(x + 0.108, 0.155, f"{c.n} antipodal pairs\n"
                 + ("proved in Lean" if c.n == 4 else "exact computer certificate"),
                 fontsize=11.5, color=INK2, va="center", linespacing=1.4)
    cax = fig.add_axes([0.934, 0.29, 0.011, 0.36])
    cb = fig.colorbar(im, cax=cax)
    cb.outline.set_visible(False)
    cb.set_ticks([0.5, 0.6, 0.7, 0.8, 0.9], labels=["≤ 50%", "60%", "70%", "80%", "90%"])
    cb.ax.tick_params(length=0, labelsize=11)
    fig.text(0.93, 0.672, "area seen", fontsize=11.5, color=INK2)
    footer(fig, "Lambert equal-area projection. Holmes–Thompson area; 100% would mean the calibration "
                "is tight at that point. Data: exact certificates in results/finsler, evaluated by "
                "scripts/finsler/hemisphere.py.")
    save(fig, "02_calibrations_on_hemisphere")


if __name__ == "__main__":
    extra = [tuple(map(int, a.split(","))) for a in sys.argv[1:]]
    main(*([extra] if extra else []))
