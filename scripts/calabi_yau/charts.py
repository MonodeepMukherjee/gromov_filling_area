"""2D charts for the Calabi-Yau study, from results/calabi_yau/*.json.

    .venv/bin/python3 scripts/calabi_yau/charts.py

Series colours are the validated dark-mode slots of the dataviz reference palette
(blue, orange, aqua); sequential maps are single-hue, diverging maps are blue-grey-red.
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.colors import LinearSegmentedColormap

ROOT = Path(__file__).resolve().parents[2]
RES, VIS = ROOT / "results/calabi_yau", ROOT / "visualizations/calabi_yau"
PI = math.pi
BG, INK, MUTED, GRID = "#0d0e1a", "#f2f3fa", "#b9bed7", "#2b2e45"
BLUE, ORANGE, AQUA, MAGENTA = "#338ced", "#e76624", "#00a888", "#e24d8b"
SEQ = LinearSegmentedColormap.from_list("seq", ["#0f1830", "#0f4a96", "#1b64be", "#338ced",
                                                "#84b9f3", "#e6f1fd"])
# Diverging around Q = 1: blue below, near-white at 1, orange-red above.
LAND = LinearSegmentedColormap.from_list("land", ["#0b2c6b", "#1b64be", "#38b6ff", "#f1f3f6",
                                                  "#ffb03a", "#f0592b", "#b3124a"])
plt.rcParams.update({
    "figure.facecolor": BG, "axes.facecolor": BG, "savefig.facecolor": BG, "text.color": INK,
    "axes.labelcolor": MUTED, "xtick.color": MUTED, "ytick.color": MUTED, "axes.edgecolor": GRID,
    "grid.color": GRID, "axes.spines.top": False, "axes.spines.right": False, "font.size": 11,
    "axes.titlesize": 13, "axes.titleweight": "bold", "axes.titlelocation": "left",
    "savefig.dpi": 200, "legend.frameon": False})


def load(n):
    return json.loads((RES / f"{n}.json").read_text())


def title(fig, t, sub):
    fig.text(0.012, 0.975, t, fontsize=17, fontweight="bold", va="top")
    fig.text(0.012, 0.925, sub, fontsize=11.5, color=MUTED, va="top")


def donaldson():
    M = load("k3_metrics")["runs"]
    fig, ax = plt.subplots(1, 2, figsize=(14, 6.2), gridspec_kw=dict(width_ratios=[1.1, 1]))
    fig.subplots_adjust(top=0.80, bottom=0.11, left=0.06, right=0.98, wspace=0.22)
    title(fig, "Optimising the Ricci-flat metric on the Fermat quartic K3",
          "σ = mean |1 − η/⟨η⟩|, η = det g / |Ω|², on 40,000 held-out points. A Ricci-flat "
          "metric has σ = 0.")
    k = [r["k"] for r in M]
    a = ax[0]
    a.plot(k, [r["sigma_balanced"] for r in M], "-o", color=BLUE, lw=2, ms=8,
           mec=BG, mew=2, label="Donaldson balanced metric")
    ko = [r["k"] for r in M if "sigma_optimized" in r]
    so = [r["sigma_optimized"] for r in M if "sigma_optimized" in r]
    a.plot(ko, so, "-o", color=ORANGE, lw=2, ms=8, mec=BG, mew=2,
           label="then Adam on the Monge–Ampère residual")
    for x, y in zip(k, [r["sigma_balanced"] for r in M]):
        a.annotate(f"{y:.3f}", (x, y), xytext=(6, 6), textcoords="offset points",
                   color=INK, fontsize=9.5)
    for x, y in zip(ko, so):
        a.annotate(f"{y:.4f}", (x, y), xytext=(6, -14), textcoords="offset points",
                   color=INK, fontsize=9.5)
    a.set_yscale("log")
    a.set_xlabel("degree k of the sections (N = dim H⁰(X, O(k)) = 4, 10, 20, 34, 52, 74)")
    a.set_ylabel("σ (log scale)")
    a.set_title("Accuracy against k")
    a.grid(alpha=0.5, which="both")
    a.legend(loc="lower left")
    b = ax[1]
    for r, c in zip([r for r in M if "adam_loss" in r], [AQUA, BLUE, ORANGE, MAGENTA]):
        y = np.array(r["adam_loss"])
        b.plot(np.arange(len(y)) * 5, y, color=c, lw=2)
        b.annotate(f"k = {r['k']}", (len(y) * 5, y[-1]), xytext=(4, 0),
                   textcoords="offset points", color=INK, fontsize=10, va="center")
    b.set_yscale("log")
    b.set_xlabel("Adam step")
    b.set_ylabel("training residual ⟨(η/⟨η⟩ − 1)²⟩")
    b.set_title("Gradient descent from the balanced metric")
    b.grid(alpha=0.5, which="both")
    fig.savefig(VIS / "02_donaldson_convergence.png")
    plt.close(fig)


def eta_hist():
    M = load("k3_metrics")["runs"]
    fig, ax = plt.subplots(figsize=(13, 6))
    fig.subplots_adjust(top=0.80, bottom=0.12, left=0.07, right=0.97)
    title(fig, "The Monge–Ampère ratio η flattens to a constant",
          "Distribution of η/⟨η⟩ over the K3. Fubini–Study (k = 1), balanced and optimised "
          "k = 4. Ricci-flat ⇔ a spike at 1.")
    bins = np.linspace(0.3, 1.9, 161)
    sets = [("Fubini–Study, k = 1", M[0]["eta_sample_balanced"], MAGENTA),
            ("balanced, k = 4", M[3]["eta_sample_balanced"], BLUE),
            ("optimised, k = 4", M[3]["eta_sample_best"], ORANGE)]
    for lab, s, c in sets:
        h, e = np.histogram(s, bins, density=True)
        ax.fill_between(0.5 * (e[1:] + e[:-1]), h, step="mid", color=c, alpha=0.30, lw=0)
        ax.step(0.5 * (e[1:] + e[:-1]), h, where="mid", color=c, lw=2, label=lab)
    ax.set_xlabel("η / ⟨η⟩")
    ax.set_ylabel("density")
    ax.set_yscale("log")
    ax.set_ylim(1e-2, None)
    ax.grid(alpha=0.5)
    ax.legend(loc="upper right")
    fig.savefig(VIS / "03_monge_ampere_eta.png")
    plt.close(fig)


def calibration():
    C = load("calibration")["rows"]
    fig, ax = plt.subplots(figsize=(12, 6))
    fig.subplots_adjust(top=0.80, bottom=0.12, left=0.08, right=0.80)
    title(fig, "Complex curves are calibrated: their area does not move",
          "Area of deformations of the genus-3 curve inside the K3, divided by 8π = ∫ω. "
          "Wirtinger: area ≥ ∫ω, with equality only for complex curves.")
    styles = {("holomorphic", "FS"): (BLUE, "--", "o"), ("holomorphic", "CY"): (BLUE, "-", "s"),
              ("non-holomorphic", "FS"): (ORANGE, "--", "o"),
              ("non-holomorphic", "CY"): (ORANGE, "-", "s")}
    for (kind, met), (c, ls, mk) in styles.items():
        rr = [r for r in C if r["kind"] == kind and r["metric"] == met]
        t = [r["t"] for r in rr]
        y = [r["area_over_8pi"] for r in rr]
        ax.plot(t, y, ls, color=c, lw=2, marker=mk, ms=7, mec=BG, mew=1.5)
        name = "Fubini–Study" if met == "FS" else "Ricci-flat"
        dy = {"holomorphic": {"FS": -8, "CY": 8}}.get(kind, {}).get(met, 0)
        ax.annotate(f"{kind}, {name}", (t[-1], y[-1]), xytext=(8, dy),
                    textcoords="offset points", color=INK, fontsize=10, va="center",
                    annotation_clip=False)
    ax.axhline(1, color=MUTED, lw=1)
    ax.set_xlabel("deformation size t")
    ax.set_ylabel("area / 8π")
    ax.grid(alpha=0.5)
    fig.savefig(VIS / "04_calibration_area.png")
    plt.close(fig)


def balls():
    Fd = load("fillings")["metrics"]
    fig, ax = plt.subplots(1, 2, figsize=(14, 6.2), gridspec_kw=dict(width_ratios=[1.3, 1]))
    fig.subplots_adjust(top=0.80, bottom=0.12, left=0.06, right=0.98, wspace=0.2)
    title(fig, "Cutting a disk out of the genus-3 curve",
          "Ω = C − B(p, r) is a genus-3 filling of its boundary while no path through Ω beats "
          "the boundary. Normalised area R = 2π·Area(Ω)/L²; the conjecture says R ≥ 1.")
    a = ax[0]
    for met, c in (("FS", BLUE), ("CY", ORANGE)):
        pr = Fd[met]["best_ball_profile"]
        r = np.array([p["r"] for p in pr])
        R = np.array([p["R"] if p["R"] is not None else np.nan for p in pr])
        # the scan's bisection gives the largest valid radius more finely than this profile
        b0 = min(Fd[met]["balls"], key=lambda q: q["R"])
        ok = r < b0["r_star"]
        name = "Fubini–Study" if met == "FS" else "Ricci-flat K3"
        a.plot(np.r_[b0["r_star"], r[~ok]], np.r_[b0["R"], R[~ok]], ":", color=c, lw=1.8)
        a.plot(np.r_[r[ok], b0["r_star"]], np.r_[R[ok], b0["R"]], "-", color=c, lw=2.6,
               label=name)
        a.plot(b0["r_star"], b0["R"], "o", color=c, ms=10, mec=INK, mew=1.5, zorder=5)
        a.annotate(f"r = {b0['r_star']:.2f}, R = {b0['R']:.2f}", (b0["r_star"], b0["R"]),
                   xytext=(16, 16) if met == "FS" else (-12, -20), textcoords="offset points",
                   color=INK, fontsize=10, ha="left" if met == "FS" else "right")
    a.axhline(1, color=INK, lw=1)
    a.text(0.12, 1.08, "hemisphere: R = 1", color=MUTED, fontsize=9.5)
    a.set_yscale("log")
    a.set_xlabel("radius r of the removed disk")
    a.set_ylabel("R (log scale)")
    a.set_title("Best centre: solid = valid filling, dotted = has a shortcut")
    a.legend(loc="upper right")
    a.grid(alpha=0.5, which="both")
    b = ax[1]
    data = [[x["R"] for x in Fd[m]["balls"]] for m in ("FS", "CY")]
    for i, (d, c) in enumerate(zip(data, (BLUE, ORANGE))):
        y = np.random.default_rng(i).uniform(-0.18, 0.18, len(d)) + i
        b.scatter(d, y, s=40, color=c, edgecolor=BG, lw=1, zorder=3)
        q = int(np.argmin(d))
        b.annotate(f"min {d[q]:.2f}", (d[q], y[q]), xytext=(-10, 0),
                   textcoords="offset points", color=INK, fontsize=10, ha="right", va="center")
    b.set_yticks([0, 1], ["Fubini–Study", "Ricci-flat K3"])
    b.axvline(1, color=INK, lw=1)
    b.set_xlim(0, None)
    b.set_xlabel("R at the largest valid radius")
    b.set_title("All 36 centres")
    b.set_ylim(-0.45, 1.45)
    b.grid(alpha=0.5, axis="x")
    fig.savefig(VIS / "06_ball_fillings.png")
    plt.close(fig)


def search():
    Fd = load("fillings")["metrics"]
    fig, ax = plt.subplots(1, 2, figsize=(14, 6.2), gridspec_kw=dict(width_ratios=[1.35, 1]))
    fig.subplots_adjust(top=0.80, bottom=0.12, left=0.06, right=0.98, wspace=0.2)
    title(fig, "Annealing the removed disk",
          "D is a generalised ellipse with free foci and weights. Best valid R so far, three starts "
          "per metric; R ≥ 1 is the conjecture.")
    a, b = ax
    names = {"FS": "Fubini–Study", "CY": "Ricci-flat K3"}
    for (met, name), c in zip(names.items(), (BLUE, ORANGE)):
        for q, t in enumerate(Fd[met]["disks"]):
            a.plot(t["history"], color=c, lw=2, alpha=0.9, label=name if q == 0 else None)
    a.axhline(1, color=INK, lw=1)
    a.text(2, 1.06, "hemisphere: R = 1", color=MUTED, fontsize=9.5)
    a.set_ylim(0, None)
    a.set_xlabel("proposal")
    a.set_ylabel("best valid R so far")
    a.set_title("Descent")
    a.legend(loc="upper right")
    a.grid(alpha=0.5)
    kinds = [("best_tree_R", "slit tree"), ("best_ball_R", "one ball"),
             ("best_disk_R", "annealed disk")]
    for i, (met, c) in enumerate(zip(names, (BLUE, ORANGE))):
        for j, (key, _) in enumerate(kinds):
            v = Fd[met][key]
            if v is None:
                continue
            y = j + (i - 0.5) * 0.36
            b.barh(y, v, height=0.32, color=c)
            b.text(v * 1.04, y, f"{v:.2f}", va="center", color=INK, fontsize=10)
    b.set_yticks(range(3), [k[1] for k in kinds])
    b.set_xscale("log")
    b.set_xlim(1, 160)
    b.set_xlabel("best valid R (log scale from the conjectured floor, 1)")
    b.set_title("By shape of the removed disk")
    b.grid(alpha=0.5, axis="x")
    fig.savefig(VIS / "08_disk_annealing.png")
    plt.close(fig)


def eh_disks():
    G = load("gibbons_hawking")
    fig, ax = plt.subplots(1, 2, figsize=(14, 6.2))
    fig.subplots_adjust(top=0.80, bottom=0.12, left=0.06, right=0.98, wspace=0.2)
    title(fig, "Holomorphic disks in Eguchi–Hanson and Taub–NUT spaces",
          "Fibres over the axis from a centre to x: calibrated disks. Valid exactly for x ≥ 0, "
          "with least R = 1 + ε at x = 0. ε = 0: Eguchi–Hanson; ε > 0: Taub–NUT.")
    a, b = ax
    for (e, rows), c in zip(G["axis_disks"].items(), (BLUE, ORANGE, AQUA)):
        x = np.array([r["x"] for r in rows])
        R = np.array([r["R"] for r in rows])
        v = np.array([r["valid"] for r in rows])
        S = np.array([r["S"] for r in rows])
        a.plot(x, R, ":", color=c, lw=1.5)
        a.plot(np.where(v, x, np.nan), np.where(v, R, np.nan), "-", color=c, lw=2.6)
        b.plot(x, S, "-", color=c, lw=2.4, label=f"ε = {e}")
    a.axhline(1, color=INK, lw=1)
    a.axvline(0, color=MUTED, lw=1, ls="--")
    a.annotate("x = 0, ε = 0:\nhemisphere, R = 1", (0, 1), xytext=(-0.62, 3.2), color=INK,
               fontsize=10, arrowprops=dict(arrowstyle="-", color=INK, lw=0.8))
    a.set_yscale("log")
    b.legend(loc="lower left")
    a.set_xlabel("x (centres at ∓1)")
    a.set_ylabel("normalised area R (log scale)")
    a.set_title("R: solid = valid filling, dotted = shortcut")
    a.grid(alpha=0.5)
    b.axhline(1, color=INK, lw=1)
    b.set_xlabel("x (centres at ∓1)")
    b.set_ylabel("shortcut ratio S (valid needs S ≤ 1)")
    b.set_title("Worst sampled geodesic: boundary arc / path")
    b.text(0.98, 0.97, "For x < 0 the boundary also curves towards the disk,\n"
           "so very short chords (not sampled) beat it as well.", color=MUTED, fontsize=9.5,
           ha="right", va="top", transform=b.transAxes)
    b.grid(alpha=0.5)
    fig.savefig(VIS / "09_eguchi_hanson_disks.png")
    plt.close(fig)


def landscape():
    G = load("gibbons_hawking")["landscape"]
    fig, ax = plt.subplots(1, 2, figsize=(14, 7.4))
    fig.subplots_adjust(top=0.82, bottom=0.1, left=0.06, right=0.95, wspace=0.12)
    title(fig, "Calibration certificate Q over Gibbons–Hawking space",
          "For the fibre circle over x: every oriented surface it bounds has normalised area ≥ Q(x),"
          " from the hyperkähler forms ω_n.\nDark contour: Q = 1. Q bounds only fillings that "
          "map 1-Lipschitz into the space.")
    for a, (e, L) in zip(ax, G.items()):
        rho, z, Q = np.array(L["rho"]), np.array(L["z"]), np.array(L["Q"], float)
        R2 = np.c_[-rho[:0:-1][None, :].repeat(len(z), 0), rho[None, :].repeat(len(z), 0)]
        Q2 = np.c_[Q[:, :0:-1], Q]
        Z2 = z[:, None].repeat(R2.shape[1], 1)
        im = a.pcolormesh(R2, Z2, np.clip(Q2, 0, 2), cmap=LAND, shading="auto", vmin=0, vmax=2)
        if np.nanmax(Q2) > 1.01:
            a.contour(R2, Z2, Q2, [1], colors="#0d0e1a", linewidths=1.6)
        a.plot([0, 0], [-1, 1], color=ORANGE, lw=3)
        a.scatter([0, 0], [-1, 1], s=70, color=ORANGE, edgecolor="white", zorder=4)
        a.scatter([0], [0], s=80, color="white", marker="*", zorder=5)
        a.annotate("hemisphere: Q = 1,\nattained" if float(e) == 0 else
                   f"disk to the midpoint:\nQ = {1 + float(e):.2f}, attained",
                   (0, 0), xytext=(0.6, 0.35), color=BG, fontsize=10,
                   arrowprops=dict(arrowstyle="-", color=BG, lw=0.8))
        a.set_aspect("equal")
        a.set_title("Eguchi–Hanson (ε = 0)" if float(e) == 0 else f"two-centre Taub–NUT "
                    f"(ε = {e})")
        a.set_xlabel("ρ (distance from the axis)")
        a.set_ylabel("z (axis; centres at ∓1)")
    cb = fig.colorbar(im, ax=ax, fraction=0.025, pad=0.02)
    cb.set_label("Q(x), clipped at 2")
    fig.savefig(VIS / "10_calibration_landscape.png")
    plt.close(fig)


def wirtinger():
    W = load("gibbons_hawking")["wirtinger"]
    fig, ax = plt.subplots(figsize=(12.5, 5.8))
    fig.subplots_adjust(top=0.80, bottom=0.12, left=0.07, right=0.97)
    title(fig, "Wirtinger: the Kähler form never exceeds the area",
          "ω(e₁, e₂) for 200,000 random orthonormal pairs in ℂⁿ. Always in [−1, 1]; ±1 exactly "
          "on complex lines. Larger n: random planes are far from complex.")
    for w, c in zip(W[1:], (BLUE, ORANGE, AQUA)):
        e = np.array(w["edges"])
        x = 0.5 * (e[1:] + e[:-1])
        ax.step(x, w["hist"], where="mid", color=c, lw=2.2)
        ax.fill_between(x, w["hist"], step="mid", color=c, alpha=0.18, lw=0)
        i = int(np.argmax(w["hist"]))
        ax.annotate(f"ℂ^{w['n']}: max |ω| = {w['max_abs']:.4f}", (x[i], w["hist"][i]),
                    xytext=(10, 4), textcoords="offset points", color=INK, fontsize=10)
    ax.axvline(-1, color=INK, lw=1)
    ax.axvline(1, color=INK, lw=1)
    ax.set_xlabel("ω(e₁, e₂) = Im⟨e₁, e₂⟩  (= cos of the Kähler angle)")
    ax.set_ylabel("density")
    ax.grid(alpha=0.5)
    fig.savefig(VIS / "12_wirtinger.png")
    plt.close(fig)


def flat_graphs():
    G = load("gibbons_hawking")["holomorphic_graphs"]
    fig, ax = plt.subplots(1, 2, figsize=(14, 5.8))
    fig.subplots_adjust(top=0.79, bottom=0.12, left=0.06, right=0.97, wspace=0.2)
    title(fig, "No holomorphic disk in flat ℂ² is a filling",
          "Graphs w = c zᵐ over the unit disk, scaled to boundary length 2π. Curvature ≤ 0, so "
          "Gauss–Bonnet forces a shortcut (S > 1) for every c.")
    for m, c in ((2, BLUE), (3, ORANGE)):
        rr = [g for g in G if g["m"] == m]
        cs = [g["c"] for g in rr]
        ax[0].plot(cs, [g["S"] for g in rr], "-o", color=c, lw=2, ms=7, mec=BG)
        ax[1].plot(cs, [g["R"] for g in rr], "-o", color=c, lw=2, ms=7, mec=BG)
        for a, key in ((ax[0], "S"), (ax[1], "R")):
            a.annotate(f"m = {m}", (cs[-1], rr[-1][key]), xytext=(6, 0),
                       textcoords="offset points", color=INK, fontsize=10, va="center",
                       annotation_clip=False)
    ax[0].axhline(1, color=INK, lw=1)
    ax[0].text(0.02, 1.02, "valid only at S ≤ 1", color=MUTED, fontsize=9.5)
    ax[0].set_ylim(0.9, None)
    ax[0].set_title("Shortcut ratio S")
    ax[1].axhline(1, color=INK, lw=1)
    ax[1].set_title("Normalised area R (π/2π = 0.5 for the flat disk)")
    for a in ax:
        a.set_xlabel("c")
        a.grid(alpha=0.5)
    fig.savefig(VIS / "13_flat_holomorphic_disks.png")
    plt.close(fig)


if __name__ == "__main__":
    import sys
    VIS.mkdir(parents=True, exist_ok=True)
    for f in sys.argv[1:] or ["donaldson", "eta_hist", "calibration", "balls", "search",
                              "eh_disks", "landscape", "wirtinger", "flat_graphs"]:
        globals()[f]()
        print("done", f, flush=True)
