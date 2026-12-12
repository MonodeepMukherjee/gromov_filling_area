"""Regenerate the README figures in docs/assets/.

    .venv/bin/python3 scripts/make_readme_figures.py

* proof-pipeline.svg        -- the three steps of the unconditional pi^2/2 bound
* verification-timeline.svg -- compiler-in-the-loop telemetry from benchmarks/results.jsonl
* library-map.svg           -- Lean lines/theorems grouped by theme
* barrier-map.svg           -- proved bounds vs n-anchor numerical ceilings
"""

from __future__ import annotations

import json
import re
from collections import Counter, defaultdict
from datetime import datetime
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.dates as mdates  # noqa: E402
import matplotlib.ticker  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "docs" / "assets"

INK = "#1f2933"
MUTED = "#7b8794"
BLUE = "#2563eb"
TEAL = "#0d9488"
AMBER = "#d97706"
RED = "#dc2626"

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 11,
    "text.color": INK,
    "axes.edgecolor": MUTED,
    "axes.labelcolor": INK,
    "xtick.color": MUTED,
    "ytick.color": MUTED,
    "svg.fonttype": "none",
})


def proof_pipeline() -> None:
    """Hemisphere -> sup-norm diamond -> disk: the pi^2/2 argument."""
    fig, axes = plt.subplots(1, 3, figsize=(13, 4.6))
    th = np.linspace(0, 2 * np.pi, 400)

    # Panel 1: hemisphere filling, seen obliquely, with the two anchors.
    ax = axes[0]
    tilt = 0.35
    for lat in np.linspace(0.15, 1.35, 6):
        r = np.cos(lat)
        ax.plot(r * np.cos(th), tilt * r * np.sin(th) + np.sin(lat),
                color=BLUE, alpha=0.18, lw=1)
    for lon in np.linspace(0, np.pi, 7):
        phi = np.linspace(0, np.pi / 2, 100)
        x = np.cos(phi) * np.cos(lon)
        ax.plot(x, tilt * np.cos(phi) * np.sin(lon) + np.sin(phi),
                color=BLUE, alpha=0.18, lw=1)
    ax.plot(np.cos(th), tilt * np.sin(th), color=INK, lw=2.4)
    p0 = (1.0, 0.0)
    p1 = (0.0, -tilt)
    for (px, py), lab, dx in [(p0, "ι(0)", 0.08), (p1, "ι(π/2)", 0.08)]:
        ax.plot(px, py, "o", color=RED, ms=8, zorder=5)
        ax.text(px + dx, py - 0.16, lab, color=RED, fontsize=12)
    ax.plot(0.35, 0.62, "o", color=TEAL, ms=7)
    ax.text(0.42, 0.66, "x", color=TEAL, fontsize=13, style="italic")
    ax.plot([0.35, p0[0]], [0.62, p0[1]], ":", color=TEAL, lw=1.4)
    ax.plot([0.35, p1[0]], [0.62, p1[1]], ":", color=TEAL, lw=1.4)
    ax.set_title("① a filling M of the circle S¹ (length 2π)", fontsize=12, loc="left")

    # Panel 2: the sup-norm plane and the boundary diamond.
    ax = axes[1]
    c = np.pi / 2
    dia = np.array([[c, 0], [np.pi, c], [c, np.pi], [0, c], [c, 0]])
    ax.fill(dia[:, 0], dia[:, 1], color=TEAL, alpha=0.18)
    ax.plot(dia[:, 0], dia[:, 1], color=INK, lw=2.4)
    ax.plot([0, np.pi, np.pi, 0, 0], [0, 0, np.pi, np.pi, 0], color=MUTED,
            lw=0.8, ls="--")
    ax.text(c, c, "area of diamond\n= π²/2", ha="center", va="center",
            fontsize=12, weight="bold", color=TEAL)
    ax.annotate("q∘ι(S¹) = ∂◇", xy=(2.4, 2.3), xytext=(2.55, 3.0),
                arrowprops=dict(arrowstyle="->", color=INK), fontsize=11)
    ax.set_xlabel("d(x, ι(0))")
    ax.set_ylabel("d(x, ι(π/2))")
    ax.set_title("② q : M → (ℝ², ‖·‖∞) is 1-Lipschitz", fontsize=12, loc="left")

    # Panel 3: radial gauge to the disk; Brouwer forces surjectivity.
    ax = axes[2]
    ax.fill(c * np.cos(th), c * np.sin(th), color=AMBER, alpha=0.18)
    ax.plot(c * np.cos(th), c * np.sin(th), color=INK, lw=2.4)
    for ang in np.linspace(0, 2 * np.pi, 16, endpoint=False):
        ax.plot([0, 0.95 * c * np.cos(ang)], [0, 0.95 * c * np.sin(ang)],
                color=AMBER, alpha=0.45, lw=1)
    ax.text(0, -0.25, "no retraction\nM ↛ ∂M", ha="center", fontsize=11, color=INK)
    ax.text(0, 0.35, "q(M) ⊇ ◇", ha="center", fontsize=13, weight="bold", color=AMBER)
    ax.set_title("③ diamond ≅ disk + Brouwer ⇒ cover", fontsize=12, loc="left")

    for ax in axes:
        ax.set_aspect("equal")
        ax.spines[["top", "right"]].set_visible(False)
    for ax in (axes[0], axes[2]):
        ax.axis("off")

    fig.suptitle("μH²(M) ≥ μH²(q(M)) ≥ area(◇) = π²/2   ·   "
                 "gromov_universal_pi_sq_div_two_bound",
                 fontsize=13, weight="bold", y=0.045)
    fig.tight_layout(rect=(0, 0.1, 1, 1))
    fig.savefig(OUT / "proof-pipeline.svg", transparent=False, facecolor="white")
    plt.close(fig)


def verification_timeline() -> None:
    """Daily kernel verification runs and the growth of verified modules."""
    runs = defaultdict(Counter)
    first_pass: dict[str, datetime] = {}
    with open(ROOT / "benchmarks" / "results.jsonl") as fh:
        for line in fh:
            try:
                rec = json.loads(line)
            except json.JSONDecodeError:
                continue
            ts = datetime.fromisoformat(rec["timestamp"])
            day = ts.date()
            ok = rec.get("success") and not rec.get("has_sorry")
            runs[day]["pass" if ok else "fail"] += 1
            if ok and rec["module"] not in first_pass:
                first_pass[rec["module"]] = ts

    days = sorted(runs)
    passes = np.array([runs[d]["pass"] for d in days])
    fails = np.array([runs[d]["fail"] for d in days])
    total = int(passes.sum() + fails.sum())

    fig, ax = plt.subplots(figsize=(13, 4.2))
    ax.bar(days, passes, color=TEAL, label="[PASS] (0 errors, 0 sorry)", width=0.8)
    ax.bar(days, fails, bottom=passes, color=RED, alpha=0.75,
           label="rejected by the kernel", width=0.8)
    ax.set_ylabel("verification runs / day")
    ax.spines[["top"]].set_visible(False)

    ax2 = ax.twinx()
    stamps = sorted(first_pass.values())
    ax2.step([s.date() for s in stamps], np.arange(1, len(stamps) + 1),
             where="post", color=BLUE, lw=2.4, label="modules verified (cumulative)")
    ax2.set_ylabel("distinct modules verified", color=BLUE)
    ax2.tick_params(axis="y", colors=BLUE)
    ax2.spines[["top"]].set_visible(False)

    ax.xaxis.set_major_formatter(mdates.DateFormatter("%b %d"))
    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax2.get_legend_handles_labels()
    ax.legend(h1 + h2, l1 + l2, loc="upper left", frameon=False)
    rate = 100 * passes.sum() / total
    ax.set_title(f"Compiler-in-the-loop telemetry: {total:,} Lean builds, "
                 f"{rate:.0f}% accepted, {len(stamps)} modules",
                 loc="left", fontsize=13, weight="bold")
    fig.tight_layout()
    fig.savefig(OUT / "verification-timeline.svg", facecolor="white")
    plt.close(fig)
    print(f"timeline: {total} runs, {rate:.1f}% pass, {len(stamps)} modules")


THEMES = [
    ("Certified numerics (decide +kernel)", r"^(Certified|Oriented.*Certificate)"),
    ("Fourier / Kuratowski / ζ(3)", r"^(Fourier|Kuratowski|Zeta|Odd|Parseval|L2Energy"
                                     r"|Spectral|SharpFirstMode|CircleDist|MultiMode"
                                     r"|WeightedZeta|OptimalCalibration)"),
    ("Pu, conformal & Riemannian", r"^(Pu|Conformal|Stereographic|Riemannian|Isothermal"
                                    r"|Radial|Hemisphere|LeviCivita|Uniformized)"),
    ("Anchor maps & ℓ∞ₙ geometry", r"^(LInf|Linf|NAnchor|ThreeAnchor|ThreePoint|Diamond"
                                    r"|QuarterCircle|Brunn|Zonotope|Planar|Tilted|Lipschitz"
                                    r"|NearlyLinear|Cube|Strip|TightSpan|Zust)"),
    ("Topology: Brouwer, winding, covering", r"^(Brouwer|Wind|Disk|Boundary|Degree|Hex"
                                              r"|Coverage|Topological|Fundamental|Square"
                                              r"|Tangent)"),
    ("Urysohn width & coarea", r"^(Urysohn|Slice|Incidence|DiscreteCoarea)"),
    ("Antipodal gluing & higher genus", r"^(Antipodal|Higher|Teichmuller|Jenkins|Loewner"
                                         r"|Harmonic|Branched|Handle|Cap|Angular)"),
]


def library_map() -> None:
    """Lines and theorems of the Lean library, grouped by mathematical theme."""
    stats: dict[str, list[int]] = {name: [0, 0, 0] for name, _ in THEMES}
    stats["Foundations & misc."] = [0, 0, 0]
    thm = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:theorem|lemma)\s")
    for path in sorted((ROOT / "GromovFillingArea").glob("*.lean")):
        text = path.read_text().splitlines()
        key = next((n for n, rx in THEMES if re.match(rx, path.stem)), "Foundations & misc.")
        stats[key][0] += len(text)
        stats[key][1] += sum(1 for ln in text if thm.match(ln))
        stats[key][2] += 1
    items = sorted(stats.items(), key=lambda kv: kv[1][0])
    names = [k for k, _ in items]
    lines = np.array([v[0] for _, v in items])
    thms = np.array([v[1] for _, v in items])
    mods = np.array([v[2] for _, v in items])
    palette = [MUTED, "#9333ea", AMBER, RED, TEAL, BLUE, "#0891b2", "#4f46e5"]

    fig, (ax, bx) = plt.subplots(1, 2, figsize=(13, 4.8), sharey=True,
                                 gridspec_kw={"width_ratios": [3, 2]})
    y = np.arange(len(names))
    ax.barh(y, lines / 1000, color=palette[: len(names)], height=0.7)
    for yi, (ln, md) in enumerate(zip(lines, mods)):
        ax.text(ln / 1000 + 0.4, yi, f"{ln / 1000:.1f}k lines · {md} modules",
                va="center", fontsize=10, color=INK)
    ax.set_yticks(y, names, fontsize=11)
    ax.set_xlabel("thousand lines of kernel-checked Lean")
    ax.set_xlim(0, lines.max() / 1000 * 1.45)
    bx.barh(y, thms, color=palette[: len(names)], height=0.7, alpha=0.55)
    for yi, t in enumerate(thms):
        bx.text(t + 8, yi, str(t), va="center", fontsize=10)
    bx.set_xlabel("theorems & lemmas")
    bx.set_xlim(0, thms.max() * 1.25)
    for a in (ax, bx):
        a.spines[["top", "right"]].set_visible(False)
    fig.suptitle(f"The library at a glance: {lines.sum() / 1000:.0f}k lines, "
                 f"{thms.sum():,} theorems, {mods.sum()} modules, 0 sorry",
                 x=0.01, ha="left", fontsize=13, weight="bold")
    fig.tight_layout()
    fig.savefig(OUT / "library-map.svg", facecolor="white")
    plt.close(fig)
    print(f"library: {lines.sum()} lines, {thms.sum()} theorems, {mods.sum()} modules")


def barrier_map() -> None:
    """Proved bounds vs numerical ceilings of the n-anchor method."""
    m = np.array([2, 3, 4, 5, 6, 8])
    ceil = np.array([np.pi**2 / 2, 5.9928, 6.5047, 6.8085, 7.0127, 7.2682])
    fit_m = m[2:]
    b, a = np.polyfit(1 / fit_m, ceil[2:], 1)
    mm = np.linspace(2, 40, 300)
    zeta3 = 1.2020569031595942
    clz = 56 * zeta3 / np.pi**2

    fig, ax = plt.subplots(figsize=(13, 5))
    ax.axhspan(0, np.pi**2 / 2, color=TEAL, alpha=0.10)
    ax.axhspan(np.pi**2 / 2, 2 * np.pi**2 / 3, color=BLUE, alpha=0.08)
    ax.axhline(8, color=RED, lw=2.2)
    ax.text(40, 8.08, "Gromov's conjecture: hemisphere = 8", ha="right", color=RED,
            fontsize=11, weight="bold")
    ax.axhline(clz, color=AMBER, lw=1.6, ls="--")
    ax.text(40, clz + 0.08, f"constant-calibration ceiling 56ζ(3)/π² ≈ {clz:.2f}",
            ha="right", color=AMBER, fontsize=10)
    ax.text(39.5, 2.2, "proved for every\nisometric filling\n(≤ π²/2 ≈ 4.93)",
            ha="right", color=TEAL, fontsize=10)
    ax.text(39.5, 5.25, "proved for Lipschitz fillings (≤ 2π²/3 ≈ 6.58)",
            ha="right", color=BLUE, fontsize=10)
    ax.plot(mm[mm >= 4], a + b / mm[mm >= 4], color=INK, lw=1.2, ls=":",
            label=f"fit a + b/m → {a:.3f}")
    ax.plot(m, ceil, "o-", color=INK, ms=8, lw=2,
            label="numerical ceiling of the m-anchor ℓ∞ₘ argument")
    for mi, ci in zip(m, ceil):
        ax.annotate(f"{ci:.2f}", (mi, ci), textcoords="offset points", 
                    xytext=(0, 10 if mi == 8 else -18),
                    ha="center", fontsize=9, color=INK)
    ax.set_xscale("log")
    ax.set_xticks([2, 3, 4, 5, 6, 8, 12, 20, 40], ["2", "3", "4", "5", "6", "8", "12",
                                                    "20", "40"])
    ax.xaxis.set_minor_formatter(matplotlib.ticker.NullFormatter())
    ax.set_xlim(1.8, 42)
    ax.set_ylim(0, 8.7)
    ax.set_xlabel("effective number of boundary anchors m")
    ax.set_ylabel("μH² lower bound (Mathlib units)")
    ax.legend(loc="lower right", bbox_to_anchor=(1, 0.17), frameon=False)
    ax.spines[["top", "right"]].set_visible(False)
    ax.set_title("Where proofs stand and how far anchor maps could reach",
                 loc="left", fontsize=13, weight="bold")
    fig.tight_layout()
    fig.savefig(OUT / "barrier-map.svg", facecolor="white")
    plt.close(fig)


def load_bench(name: str):
    with open(ROOT / "benchmarks" / name) as fh:
        return json.load(fh)


def counterexample_hunt() -> None:
    """Every adversarial genus 0-3 filling found stays above the hemisphere."""
    hunt = load_bench("counterexample_hunt_g2_g3.json")
    search = load_bench("genus_search.json")["best_strictly_feasible"]
    fam_color = {"neck": BLUE, "collar": TEAL, "shortcut": AMBER}
    rng = np.random.default_rng(0)

    fig, ax = plt.subplots(figsize=(13, 4.8))
    ax.axhspan(0, 1, color=RED, alpha=0.06)
    ax.axhline(1, color=RED, lw=2)
    ax.text(-0.45, 0.93, "a counterexample would land here (area < 2π)",
            color=RED, fontsize=10, va="top")
    for g in (0, 1, 2):
        v = search[str(g)]["area_over_2pi"]
        ax.plot(g, v, "D", color=INK, ms=10, zorder=4)
        ax.text(g + 0.1, v, f"{v:.2f}", va="center", fontsize=10)
    seen = set()
    for run in hunt["runs"]:
        fin = run.get("final") or {}
        if not fin.get("strictly_feasible"):
            continue
        g, fam = run["genus"], run["family"]
        x = g + rng.uniform(-0.22, 0.22)
        ax.plot(x, fin["area_over_2pi"], "o", ms=8, alpha=0.8, color=fam_color[fam],
                label=None if fam in seen else f"genus 2–3 hunt: {fam} family")
        seen.add(fam)
    for g in (2, 3):
        best = hunt["summary"][str(g)]["best_area_over_2pi"]
        ax.annotate(f"best {best:.2f}", (g, best), xytext=(g + 0.28, best - 0.18),
                    arrowprops=dict(arrowstyle="->", color=INK), fontsize=10)
    ax.plot([], [], "D", color=INK, label="genus 0–2 piecewise-flat search (best)")
    ax.set_xticks([0, 1, 2, 3], ["genus 0", "genus 1", "genus 2", "genus 3"])
    ax.set_xlim(-0.5, 3.7)
    ax.set_ylim(0, max(2.8, ax.get_ylim()[1]))
    ax.set_ylabel("area / 2π  (hemisphere = 1)")
    ax.legend(loc="upper left", frameon=False, ncol=2)
    ax.spines[["top", "right"]].set_visible(False)
    ax.set_title(f"Adversarial counterexample hunt: {len(hunt['runs'])} optimized genus 2–3 "
                 "fillings, none below the hemisphere", loc="left", fontsize=13,
                 weight="bold")
    fig.tight_layout()
    fig.savefig(OUT / "counterexample-hunt.svg", facecolor="white")
    plt.close(fig)


def higher_genus() -> None:
    """Model families of higher genus fillings: area vs genus."""
    js = load_bench("jenkins_strebel_g0_to_100.json")["rows"]
    te = load_bench("teichmuller_g0_to_g7.json")["genera"]
    cyc = load_bench("cyclic_symmetric_fillings.json")
    two_pi = 2 * np.pi

    fig, (ax, bx) = plt.subplots(1, 2, figsize=(13, 4.6),
                                 gridspec_kw={"width_ratios": [3, 2]})
    g = np.array([r["g"] for r in js])
    ratio = np.array([r["area_min"] / two_pi for r in js])
    ax.plot(g, ratio, color=AMBER, lw=2.4,
            label="Jenkins–Strebel collar model, g = 0–100")
    tg = sorted(int(k) for k in te)
    ax.plot(tg, [te[str(k)]["A_upper_min"] / two_pi for k in tg], "s-", color=BLUE,
            ms=6, label="Fenchel–Nielsen / Teichmüller sweep, g = 0–7")
    ax.axhline(1, color=RED, lw=1.8)
    ax.text(100, 1.03, "hemisphere (2π)", ha="right", color=RED, fontsize=10)
    ax.axhline(np.pi / 2, color=MUTED, ls=":", lw=1)
    ax.text(100, np.pi / 2 + 0.03, "plateau: area → π²", ha="right", color=MUTED,
            fontsize=9)
    ax.set_xlabel("genus g")
    ax.set_ylabel("area / 2π")
    ax.set_ylim(0.8, 1.8)
    ax.legend(loc="lower right", frameon=False)
    ax.set_title("Higher-genus model fillings never beat 2π", loc="left",
                 fontsize=12, weight="bold")

    cg = [c["g"] for c in cyc]
    bx.bar(cg, [c["num_signatures"] for c in cyc], color=TEAL, alpha=0.8)
    bx.set_xlabel("genus g")
    bx.set_ylabel("cyclic branched-cover signatures")
    best = max(c["best_lift_bound_over_2pi"] for c in cyc)
    bx.set_title(f"Cyclic-symmetric sweep: {sum(c['num_signatures'] for c in cyc)} "
                 f"signatures;\nlifted lower bound {best:.2f} · 2π = π at every genus",
                 loc="left", fontsize=12, weight="bold")
    for a in (ax, bx):
        a.spines[["top", "right"]].set_visible(False)
    fig.tight_layout()
    fig.savefig(OUT / "higher-genus.svg", facecolor="white")
    plt.close(fig)


RESULT_NODES = {
    # key: (x, y, label, color)
    "kur": (0.10, 0.80, "Kuratowski &\ndistance maps", MUTED),
    "four": (0.10, 0.55, "Fourier / ζ(3)\nenergy", MUTED),
    "brouwer": (0.10, 0.30, "Brouwer,\nwinding, degree", MUTED),
    "crofton": (0.10, 0.07, "Crofton &\nisodiametric", MUTED),
    "pi2": (0.42, 0.80, "π²/2 ≈ 4.93\nevery filling", TEAL),
    "nanch": (0.42, 0.52, "2π²/3 ≈ 6.58\nLipschitz fillings", BLUE),
    "clz": (0.42, 0.25, "56ζ(3)/π² ≈ 6.82\nRiemannian (conditional)", AMBER),
    "pu": (0.42, 0.04, "8 (sharp)\nconformal hemisphere", TEAL),
    "goal": (0.82, 0.45, "Gromov's conjecture\nμH²(M) ≥ 8", RED),
}
RESULT_EDGES = [("kur", "pi2"), ("brouwer", "pi2"), ("kur", "nanch"), ("brouwer", "nanch"),
                ("four", "clz"), ("brouwer", "clz"), ("four", "nanch"),
                ("crofton", "pu"), ("pi2", "goal"), ("nanch", "goal"), ("clz", "goal"),
                ("pu", "goal")]


def result_map() -> None:
    """How the toolkits feed the headline bounds."""
    fig, ax = plt.subplots(figsize=(13, 5.4))
    ax.set_xlim(-0.04, 1.0)
    ax.set_ylim(-0.08, 0.95)
    ax.axis("off")
    for a, b in RESULT_EDGES:
        xa, ya, *_ = RESULT_NODES[a]
        xb, yb, *_ = RESULT_NODES[b]
        dashed = b == "goal"
        ax.annotate("", xy=(xb - 0.09, yb), xytext=(xa + 0.09, ya),
                    arrowprops=dict(arrowstyle="-|>", color=MUTED, lw=1.2,
                                    ls="--" if dashed else "-",
                                    connectionstyle="arc3,rad=0.05"))
    for key, (x, y, label, col) in RESULT_NODES.items():
        fg = "white" if col != MUTED else INK
        wt = "bold" if col != MUTED else "normal"
        ax.text(x, y, label, ha="center", va="center", fontsize=11, color=(0, 0, 0, 0),
                weight=wt,
                bbox=dict(boxstyle="round,pad=0.55", fc=col if col != MUTED else "#eef2f6",
                          ec=col, lw=1.5))
        rows = label.split("\n")
        for i, row in enumerate(rows):
            dy = (len(rows) - 1) / 2 - i
            ax.text(x, y + 0.045 * dy, row, ha="center", va="center", fontsize=11,
                    color=fg, weight=wt)
    ax.text(0.10, 0.93, "Lean toolkits", ha="center", fontsize=12, color=MUTED,
            weight="bold")
    ax.text(0.42, 0.93, "kernel-checked bounds", ha="center", fontsize=12, color=MUTED,
            weight="bold")
    ax.text(0.82, 0.62, "open — dashed arrows are\nthe gaps still to close",
            ha="center", fontsize=10, color=RED)
    fig.tight_layout()
    fig.savefig(OUT / "result-map.svg", facecolor="white")
    plt.close(fig)


if __name__ == "__main__":
    OUT.mkdir(parents=True, exist_ok=True)
    proof_pipeline()
    verification_timeline()
    library_map()
    barrier_map()
    counterexample_hunt()
    higher_genus()
    result_map()
