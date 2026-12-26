"""Spin structures: first Dirac modes on flat tori, and how the handle kills the Dirac bound."""
import colorsys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import hsv_to_rgb
import numpy as np
import pyvista as pv

from charts import AQUA, BG, BLUE, GRID, INK, ORANGE, OUT, PAGE, PI, SUB, head


def product(a, al, be, N=30):
    """Smallest Dirac eigenvalue squared times area, flat torus with sides a and 1."""
    m, n = np.meshgrid(np.arange(-N, N), np.arange(-N, N))
    return 4 * PI ** 2 * (((m + al) / a) ** 2 + (n + be) ** 2).min() * a


def torus(al, be, bump=.0, nu=400, nv=240, R=1., r=.44):
    """Hue: phase of the first mode exp(2 pi i (al u + be v)). An antiperiodic side jumps by half
    the colour wheel, which is the sign -1 picked up by the spinor."""
    u, v = np.meshgrid(np.linspace(0, 1, nu), np.linspace(0, 1, nv), indexing="ij")
    U, V = 2 * PI * u, 2 * PI * v
    X = (R + r * np.cos(V)) * np.cos(U), (R + r * np.cos(V)) * np.sin(U), r * np.sin(V)
    g = pv.StructuredGrid(*[x[..., None] for x in X])
    ph = (al * u + be * v + .56) % 1
    val = .8 + .2 * np.cos(2 * PI * 12 * ph)
    rgb = hsv_to_rgb(np.stack([ph, np.full_like(ph, .85), val], -1))
    g["rgb"] = (rgb.reshape(-1, 3, order="F") * 255).astype(np.uint8)
    return g


def shot(g, size=900):
    p = pv.Plotter(off_screen=True, window_size=(size, int(size * .74)), lighting="three lights")
    p.set_background(PAGE)
    p.add_mesh(g, scalars="rgb", rgb=True, smooth_shading=True, specular=.35, ambient=.3)
    p.camera_position = [(2.35, -2.75, 2.5), (0, 0, -.05), (0, 0, 1)]; p.camera.view_angle = 32
    p.enable_anti_aliasing("ssaa"); im = p.screenshot(return_img=True); p.close()
    return im


def figure():
    fig = plt.figure(figsize=(15, 10.6))
    head(fig, "The spin route stops at the first handle",
         "On a sphere the Dirac operator controls area: λ₁² · area ≥ 4π (Bär). A torus has four spin "
         "structures. Colour shows the phase of the lowest Dirac mode;\nwhere the spinor changes sign "
         "round a loop, the colours jump to the opposite side of the wheel. The tori are flat; the ring shape is only for display.")
    S = [((0, 0), "Periodic both ways (odd)", "λ₁ = 0 for every metric"),
         ((.5, 0), "Sign change along the ring", "λ₁² · area → 0 on long tori"),
         ((0, .5), "Sign change round the tube", "λ₁² · area → 0 on short tori"),
         ((.5, .5), "Sign change both ways", "λ₁² · area stays ≥ 2π²")]
    for i, ((al, be), t, s) in enumerate(S):
        ax = fig.add_axes([.01 + .245 * i, .575, .245, .285]); ax.imshow(shot(torus(al, be)))
        ax.axis("off")
        fig.text(.1325 + .245 * i, .57, t, ha="center", fontsize=13, weight="bold")
        fig.text(.1325 + .245 * i, .545, s, ha="center", fontsize=11.5, color=SUB)
    ax = fig.add_axes([.06, .075, .5, .40]); a = np.geomspace(.08, 12, 400)
    for (al, be), c, n in [((.5, 0), BLUE, "Sign change along the ring"), ((0, .5), ORANGE,
                               "round the tube"), ((.5, .5), AQUA, "both ways")]:
        y = np.array([product(t, al, be) for t in a]); ax.plot(a, y, color=c, label=n)
    ax.axhline(4 * PI, color=INK, lw=1.5, ls=(0, (5, 4)))
    ax.text(12, 4 * PI + .5, "Sphere bound 4π", ha="right", va="bottom")
    ax.axhline(0, color=SUB, lw=2)
    ax.text(1, .5, "odd structure: 0", ha="center", va="bottom", color=INK)
    ax.set(xscale="log", ylim=(-.8, 42), xlabel="Side ratio of the torus (ring / tube)",
           ylabel="λ₁² · area")
    ax.set_xticks([.1, .3, 1, 3, 10], ["0.1", "0.3", "1", "3", "10"]); ax.minorticks_off()
    ax.grid(axis="y", color=GRID, lw=.8); ax.legend(loc="lower center", bbox_to_anchor=(.5, 1.0), ncol=3)
    ax = fig.add_axes([.635, .075, .33, .40]); G = np.arange(0, 6)
    share = (4. ** G - 2. ** G) / 2 / 4. ** G
    ax.bar(G, 100 * share, width=.6, color="#9887ef")
    for g, v in zip(G, share):
        ax.text(g, 100 * v + 1, f"{int((4 ** g - 2 ** g) // 2)} of {4 ** g}", ha="center", fontsize=9.5)
    ax.set(xlabel="Genus", ylabel="Odd spin structures, % (each has λ₁ = 0)", ylim=(0, 58))
    ax.grid(axis="y", color=GRID, lw=.8); ax.set_axisbelow(True)
    fig.savefig(f"{OUT}/05_spin_structures.png", dpi=220, facecolor=PAGE); plt.close(fig)


if __name__ == "__main__":
    figure()
