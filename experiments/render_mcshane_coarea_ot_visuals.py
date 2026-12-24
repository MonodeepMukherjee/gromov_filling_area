#!/usr/bin/env python3
"""300 DPI four-panel figure for the McShane–coarea–OT attack (reads results/mcshane_coarea_ot)."""
import json
import math

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402
from scipy.sparse.csgraph import dijkstra  # noqa: E402

import run_mcshane_coarea_ot_attack as R  # noqa: E402

PI = math.pi
plt.style.use("dark_background")
plt.rcParams.update({"font.size": 9, "axes.titlesize": 10, "figure.facecolor": "#0b0d12",
                     "axes.facecolor": "#0b0d12", "savefig.facecolor": "#0b0d12"})
CM = plt.get_cmap("magma")


def load():
    rows = [json.loads(x) for x in open(f"{R.OUT}/configs.jsonl")]
    return [r for r in rows if r["status"] == "ok"]


def extensions(S, fb):
    G = R.build_graph(S)
    nb = S["nb"]
    D = dijkstra(G, indices=np.arange(nb))
    mc = (fb[:, None] - D).max(0)
    wh = (fb[:, None] + D).min(0)
    return mc, wh


def tube_xyz(S, hdx, s, phi):
    """Schematic 3D embedding of a handle: tube along a raised arc between its two holes."""
    c1, c2 = S["cs"][2 * hdx], S["cs"][2 * hdx + 1]
    u = s / S["L"]
    mid = (c1 + c2) / 2
    mid = mid / np.linalg.norm(mid) * (1.35 + 0.4 * np.linalg.norm(c1 - c2))
    axis = ((1 - u) ** 2)[:, None] * c1 + (2 * u * (1 - u))[:, None] * mid + (u ** 2)[:, None] * c2
    tang = (2 * (1 - u))[:, None] * (mid - c1) + (2 * u)[:, None] * (c2 - mid)
    tang /= np.linalg.norm(tang, axis=1, keepdims=True)
    a = np.cross(tang, np.array([0.0, 0, 1]))
    a /= np.linalg.norm(a, axis=1, keepdims=True)
    b = np.cross(tang, a)
    rad = math.sin(S["r"])
    return axis + rad * (np.cos(phi)[:, None] * a + np.sin(phi)[:, None] * b)


def vertex_xyz(S):
    X = np.zeros((S["V"], 3))
    X[:S["nS"]] = S["P"]
    for hdx, d in S["cyl_uv"].items():
        vs = np.array([v for v in d if v >= S["nS"]])
        if len(vs):
            sp = np.array([d[v] for v in vs])
            X[vs] = tube_xyz(S, hdx, sp[:, 0], sp[:, 1])
    return X


def level_segments(X, T, f, t):
    segs = []
    v = f[T]
    for k in np.where((v.min(1) < t) & (v.max(1) > t))[0]:
        pts = []
        for i, j in ((0, 1), (1, 2), (2, 0)):
            a, b = v[k, i], v[k, j]
            if (a - t) * (b - t) < 0:
                lam = (t - a) / (b - a)
                pts.append(X[T[k, i]] * (1 - lam) + X[T[k, j]] * lam)
        if len(pts) == 2:
            segs.append(pts)
    return segs


def panel_a(ax, S, mc):
    X = vertex_xyz(S)
    T = S["T"]
    fT = mc[T].mean(1)
    nrm = plt.Normalize(mc.min(), mc.max())
    from mpl_toolkits.mplot3d.art3d import Line3DCollection, Poly3DCollection
    pc = Poly3DCollection(X[T], facecolors=CM(nrm(fT)), edgecolor="none", alpha=0.92)
    ax.add_collection3d(pc)
    for t in np.linspace(mc.min(), mc.max(), 14)[1:-1]:
        segs = level_segments(X, T, mc, t)
        for lw, al in ((3.2, 0.18), (0.9, 0.95)):
            ax.add_collection3d(Line3DCollection(segs, colors="#7df9ff", linewidths=lw,
                                                 alpha=al))
    ax.set_xlim(-1, 1)
    ax.set_ylim(-1, 1)
    ax.set_zlim(-0.1, 1.6)
    ax.set_box_aspect((1, 1, 0.8))
    ax.view_init(elev=38, azim=-60)
    ax.set_axis_off()
    ax.set_title("A  genus-2 filling: McShane potential $\\tilde f^*$ and coarea slices\n"
                 "(handles drawn schematically; metric is intrinsic)")
    sm = plt.cm.ScalarMappable(norm=nrm, cmap=CM)
    plt.colorbar(sm, ax=ax, shrink=0.55, pad=0.0, label="$\\tilde f^*$")


def panel_b(ax, S, mc, wh):
    P = S["P"][:S["nS"]]
    sel = np.where(np.abs(P[:, 0]) < 0.6 * 2 * PI / S["nb"])[0]
    ang = np.arctan2(P[sel, 1], P[sel, 2])          # signed angle from the pole in y-z plane
    o = np.argsort(ang)
    s = ang[o] + PI / 2                              # arclength from boundary point (-1,0,0)
    ax.fill_between(s, mc[sel][o], wh[sel][o], color="#5ec8ff", alpha=0.22,
                    label="admissible 1-Lipschitz extensions")
    ax.plot(s, mc[sel][o], color="#ff6ec7", lw=1.4, label="McShane $\\tilde f$ (lower)")
    ax.plot(s, wh[sel][o], color="#ffd166", lw=1.4, label="Whitney $\\hat f$ (upper)")
    ax.set_xlabel("arclength along the meridian through the pole (boundary $\\to$ boundary)")
    ax.set_ylabel("potential")
    ax.set_title("B  McShane/Whitney sandwich, LP-optimal $W_1$ potential (genus 2)")
    ax.legend(fontsize=7, loc="lower center")


def pick(rows, g, nb=512, ell=1.5, L=1.5):
    for r in rows:
        if r["g"] == g and r["nb"] == nb and (g == 0 or (r["ell"] == ell and r["L"] == L)):
            return r
    return None


def panel_c(ax, rows):
    t = np.linspace(0, PI, 400)
    ax.plot(t, PI * np.sin(t), color="white", lw=2.2, label="round hemisphere $\\pi\\sin t$")
    ax.plot(t, np.minimum(2 * t, 2 * PI - 2 * t), color="#9aa0a6", lw=1.2, ls="--",
            label="chord floor $\\min(2t, 2\\pi-2t)$ (all genera)")
    cols = {0: "#7df9ff", 1: "#ffd166", 2: "#ff6ec7"}
    for g in (0, 1, 2):
        r = pick(rows, g)
        if r is None:
            continue
        p = r["profiles"]["dipole_0/whitney"]
        lab = "genus 0 (mesh)" if g == 0 else f"genus {g}, $\\ell$=1.5, L=1.5"
        ax.plot(p["t"], p["H"], color=cols[g], lw=1.1, label=lab)
    ax.set_xlabel("level $t$ of $d(\\cdot,p)$")
    ax.set_ylabel("$\\mathcal{H}^1(\\{d(\\cdot,p)=t\\})$")
    ax.set_title("C  coarea slice-length profiles: handles add slice length $\\approx\\ell$")
    ax.legend(fontsize=7)


def panel_d(ax, rows):
    cols = {0: "#7df9ff", 1: "#ffd166", 2: "#ff6ec7", 3: "#9b5de5", 4: "#00f5d4"}
    for g in range(5):
        r = pick(rows, g)
        if r is None:
            continue
        p = r["profiles"]["dipole_0/whitney"]
        t, H = np.array(p["t"]), np.array(p["H"])
        cum = np.concatenate([[0], np.cumsum(0.5 * (H[1:] + H[:-1]) * np.diff(t))])
        ax.plot(t, cum, color=cols[g], lw=1.2, label=f"genus {g}: total {cum[-1]:.3f}"
                + ("" if r["admissible"] else " (shortcut: inadmissible)"))
    t = np.linspace(0, PI, 400)
    ch = np.minimum(2 * t, 2 * PI - 2 * t)
    ax.plot(t, np.concatenate([[0], np.cumsum(0.5 * (ch[1:] + ch[:-1]) * np.diff(t))]),
            color="#9aa0a6", ls="--", lw=1.0, label="chord floor $\\to\\pi^2/2$")
    ax.axhline(2 * PI, color="#ff4d4d", lw=1.0, ls=":", label="round hemisphere $2\\pi$")
    ax.axhline(PI ** 2 / 2, color="#9aa0a6", lw=0.6, ls=":")
    ax.set_xlabel("level $t$")
    ax.set_ylabel("$\\int_0^t \\mathcal{H}^1$  (cumulative coarea area)")
    ax.set_title("D  cumulative coarea area; inset: dipole $W_1$ transport $\\delta_p\\to\\delta_{-p}$")
    ax.legend(fontsize=7, loc="upper left")
    ins = ax.inset_axes([0.62, 0.06, 0.36, 0.36])
    ins.set_aspect("equal")
    ins.add_patch(plt.Circle((0, 0), 1, fill=False, color="white", lw=1))
    for az in np.linspace(-PI / 2 + 0.15, PI / 2 - 0.15, 13):
        # half great circles through p=(1,0,0) and -p tilted by az, projected to the disk
        s = np.linspace(0, PI, 120)
        x, y, z = np.cos(s), np.sin(s) * np.cos(az), np.sin(s) * np.sin(az)
        ins.plot(x, y, color=CM(0.3 + 0.6 * abs(az) / (PI / 2)), lw=0.8, alpha=0.9)
    ins.plot([1, -1], [0, 0], "o", color="#ffd166", ms=3)
    ins.set_axis_off()


def main():
    rows = load()
    S = R.build_surface(2, 1.5, 1.5, 256)
    theta = 2 * PI * np.arange(256) / 256
    mu = np.where(theta < PI, 1.0, -1.0) / 256
    f_lp, _, _ = R.w1_lp(256, mu)
    f_lp -= f_lp.mean()
    mc_d, _ = extensions(S, R.circ(theta, 0.0))
    mc_lp, wh_lp = extensions(S, f_lp)
    fig = plt.figure(figsize=(14, 11))
    ax = fig.add_subplot(2, 2, 1, projection="3d")
    panel_a(ax, S, mc_d)
    panel_b(fig.add_subplot(2, 2, 2), S, mc_lp, wh_lp)
    panel_c(fig.add_subplot(2, 2, 3), rows)
    panel_d(fig.add_subplot(2, 2, 4), rows)
    fig.suptitle("McShane–Whitney · metric coarea · Kantorovich $W_1$: genus-independent "
                 "slice floor $\\pi^2/2$ vs Gromov's $2\\pi$", fontsize=12)
    fig.tight_layout()
    fig.savefig("visuals/mcshane_whitney_coarea_attack.png", dpi=300)
    print("saved visuals/mcshane_whitney_coarea_attack.png")


if __name__ == "__main__":
    main()
