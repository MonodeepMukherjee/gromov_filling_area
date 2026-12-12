"""Regenerate the README figures in docs/assets/.

    .venv/bin/python3 scripts/make_readme_figures.py

* proof-pipeline.svg        -- the three steps of the unconditional pi^2/2 bound
* verification-timeline.svg -- compiler-in-the-loop telemetry from benchmarks/results.jsonl
"""

from __future__ import annotations

import json
from collections import Counter, defaultdict
from datetime import datetime
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.dates as mdates  # noqa: E402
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


if __name__ == "__main__":
    OUT.mkdir(parents=True, exist_ok=True)
    proof_pipeline()
    verification_timeline()
