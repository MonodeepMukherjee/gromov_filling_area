"""Figure 5: near-optimal metrics on the punctured Klein quartic and their shortest paths."""
import math

import numpy as np
from matplotlib.tri import Triangulation

from fig_tessellation import side_radius
from geodesics import Geodesics
from look import HUES, INK, INK2, SEQ, SURFACE, footer, heading, plt, save
from mesh import Mesh
from round_hole import OUT
from surface import PI


def place(w, s):
    """Wedge point w as seen in copy s, turned so that side mid-directions are 2 pi j / 14."""
    z = w * np.exp(1j * s * PI / 7) if s % 2 == 0 else np.conj(w) * np.exp(1j * (s + 1) * PI / 7)
    return z * np.exp(-1j * PI / 14)


def segments(geo, wt, src, dst):
    """Shortest path as straight pieces of the 14-gon."""
    m, nt, out = geo.loc.shape[1], geo.mesh.nt, []
    for v, u, code in geo.path(wt, src, dst):
        t, i, j = code // m // m, code // m % m, code % m
        s = next(s for s in range(14) if geo.loc[s * nt + t, i] == u and geo.loc[s * nt + t, j] == v)
        out.append((place(geo.pos[t, i], s), place(geo.pos[t, j], s)))
    return out


def main():
    data = np.load(OUT / "metrics.npz")
    fig = plt.figure(figsize=(14, 8.6))
    heading(fig, "What the cheapest metric looks like: thick at the rim, thin at the far corners",
            "Blue shade: stretch factor relative to the hyperbolic metric. Coloured lines: shortest "
            "paths between opposite rim points.\nThe metric leaves these paths almost no slack: "
            "each is about as long as half the rim.", x=.045, top=.957, gap=.052)
    for p, r in enumerate((.5, 1.0)):
        mesh = Mesh(5, r, 12, 1, 6)
        psi, geo = data[f"k5_r{r}"].astype(float), None
        geo = Geodesics(mesh, 5)
        wt = geo.weights(psi[mesh.tri])
        ax = fig.add_axes([.035 + .435 * p, .10, .40, .40 * 14 / 8.6])
        z = np.concatenate([place(mesh.w, s) for s in range(14)])
        tri = np.concatenate([mesh.tri + s * mesh.nv for s in range(14)])
        top = psi.max()
        im = ax.tripcolor(Triangulation(z.real, z.imag, tri), np.tile(psi / top, 14), cmap=SEQ,
                          shading="gouraud", vmin=0, vmax=1, rasterized=True)
        n, slack = mesh.N, []
        for c in range(7):
            src = (n // 14 // 2 + c * (n // 7)) % n          # side mid-directions
            dst = (src + n // 2) % n
            seg = segments(geo, wt, src, dst)
            slack.append(geo.distances(wt, src)[0][mesh.rim[dst]] / PI)
            for lw, col, zo in ((5, SURFACE, 3), (2.4, HUES[c or 7], 4)):
                for a, b in seg:
                    ax.plot([a.real, b.real], [a.imag, b.imag], color=col, lw=lw, zorder=zo)
            for i in (src, dst):
                e = math.tanh(r / 2) * np.exp(1j * (mesh.th[i] - PI / 14))
                ax.plot(e.real, e.imag, "o", ms=9, color=HUES[c or 7], mec=SURFACE, mew=1.6, zorder=6)
        print(r, "lengths / pi", np.round(slack, 4), "max psi", top)
        t = np.linspace(0, 2 * PI, 1401)
        ax.plot(side_radius(t) * np.cos(t), side_radius(t) * np.sin(t), color=INK, lw=1.8, zorder=5)
        h = math.tanh(r / 2)
        ax.plot(h * np.cos(t), h * np.sin(t), color=INK, lw=2.4, zorder=5)
        ax.set(xlim=(-.9, .9), ylim=(-.9, .9), aspect="equal")
        ax.axis("off")
        fig.text(.235 + .435 * p, .098, f"Hole radius {r}", fontsize=15, fontweight="semibold",
                 ha="center", va="top")
    cax = fig.add_axes([.905, .25, .014, .40])
    cb = fig.colorbar(im, cax=cax, ticks=[0, .5, 1])
    cb.ax.set_yticklabels(["0", "½ max", "max"])
    cb.outline.set_visible(False)
    fig.text(.905, .668, "stretch", fontsize=11.5, color=INK2)
    footer(fig, "Sides are glued as in figure 1, so a path that leaves through one side re-enters "
                "through its partner. Metrics from the cutting-plane optimiser.", x=.045, y=.022)
    save(fig, "05_optimal_metric")


if __name__ == "__main__":
    main()
