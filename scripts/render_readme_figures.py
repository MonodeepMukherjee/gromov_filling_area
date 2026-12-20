"""Render the figures used by README.md into docs/readme/.

Data sources: benchmarks/results.jsonl (verification log), git history, the Lean sources.
Run: .venv/bin/python3 scripts/render_readme_figures.py
"""
import collections
import datetime as dt
import json
import pathlib
import re
import subprocess

import matplotlib
import matplotlib.dates

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parents[1]
OUT = ROOT / "docs" / "readme"
OUT.mkdir(parents=True, exist_ok=True)

INK, MUTED, GRID = "#1f2430", "#6b7280", "#e5e7eb"
BLUE, TEAL, GREEN, AMBER, RED = "#2f6db5", "#1f8a8a", "#1f8a63", "#c47a1d", "#c0392b"
plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 11, "axes.edgecolor": GRID,
    "axes.labelcolor": INK, "xtick.color": MUTED, "ytick.color": MUTED,
    "axes.spines.top": False, "axes.spines.right": False, "figure.dpi": 160,
})


def save(fig, name):
    fig.savefig(OUT / name, bbox_inches="tight", facecolor="white")
    plt.close(fig)
    print("wrote", OUT / name)


# ---------------------------------------------------------------- 1. bound ladder
def bound_ladder():
    z3 = 1.2020569031595942
    rows = [  # label, value (μH² units; conjecture = 8), hypothesis class, colour
        ("4/π", 4 / np.pi, "any isometric filling", "#9db4d6"),
        ("π", np.pi, "any isometric filling", "#9db4d6"),
        ("π²/2", np.pi ** 2 / 2, "ANY isometric filling, all genera", BLUE),
        ("16π²/27", 16 * np.pi ** 2 / 27, "Lipschitz-parametrized", TEAL),
        ("2π²/3", 2 * np.pi ** 2 / 3, "Lipschitz-parametrized (Brunn–Minkowski)", GREEN),
        ("56ζ(3)/π²", 56 * z3 / np.pi ** 2, "Riemannian param. + iso. embedding (CLZ)", GREEN),
        ("8 (sharp)", 8.0, "conformally round hemispheres (Pu–Crofton)", AMBER),
    ]
    fig, ax = plt.subplots(figsize=(10, 4.6))
    for i, (lab, v, hyp, c) in enumerate(rows):
        y = len(rows) - 1 - i
        ax.barh(y, v, color=c, height=0.66)
        ax.text(v + 0.08, y, f"{v:.3f}  ·  {100 * v / 8:.0f}%   {hyp}", va="center",
                fontsize=9.5, color=INK)
    ax.set_yticks(range(len(rows)), [r[0] for r in rows][::-1], fontsize=11)
    ax.axvline(8, color=RED, ls="--", lw=1.4)
    ax.text(8.1, -0.75, "conjecture: μH²(M) ≥ 8  (= area 2π)", color=RED, fontsize=9.5)
    ax.set_xlim(0, 13.2)
    ax.set_ylim(-1.1, len(rows) - 0.5)
    ax.set_xlabel("kernel-checked lower bound on 2-dim Hausdorff measure μH²(M)")
    ax.set_title("Every bar is a Lean 4 theorem — no sorry, no axiom", loc="left",
                 fontsize=13, color=INK, fontweight="bold")
    ax.grid(axis="x", color=GRID)
    ax.set_axisbelow(True)
    save(fig, "bound_ladder.png")


# ------------------------------------------------------- 2. verification campaign
def campaign():
    recs = [json.loads(l) for l in open(ROOT / "benchmarks/results.jsonl") if l.strip()]
    for r in recs:
        r["t"] = dt.datetime.fromisoformat(r["timestamp"].replace("Z", "+00:00"))
    recs.sort(key=lambda r: r["t"])
    t = [r["t"] for r in recs]
    ok = np.cumsum([r["success"] and not r.get("has_sorry") for r in recs])
    bad = np.cumsum([not (r["success"] and not r.get("has_sorry")) for r in recs])
    seen, mods = set(), []
    for r in recs:
        if r["success"] and not r.get("has_sorry"):
            seen.add(r["module"])
        mods.append(len(seen))

    fig, (a, b) = plt.subplots(1, 2, figsize=(12, 4.2), gridspec_kw={"width_ratios": [1.6, 1]})
    a.fill_between(t, 0, ok, color=GREEN, alpha=0.25, step="post")
    a.plot(t, ok, color=GREEN, lw=1.8, label="[PASS] builds")
    a.plot(t, bad, color=RED, lw=1.8, label="[FAIL] builds → repaired from diagnostics")
    a.plot(t, mods, color=BLUE, lw=2.2, label="distinct modules proved")
    a.set_title(f"{len(recs):,} logged kernel verifications", loc="left", fontweight="bold")
    a.legend(frameon=False, fontsize=9)
    a.grid(color=GRID)
    fig.autofmt_xdate()

    per_day = collections.Counter(r["t"].date() for r in recs)
    days = sorted(per_day)
    b.bar(days, [per_day[d] for d in days], color=BLUE, width=0.8)
    b.set_title("verifications per day", loc="left", fontweight="bold")
    b.grid(axis="y", color=GRID)
    b.xaxis.set_major_locator(matplotlib.dates.DayLocator(interval=7))
    b.xaxis.set_major_formatter(matplotlib.dates.DateFormatter("%b %d"))
    save(fig, "verification_campaign.png")
    return len(recs), int(ok[-1]), int(bad[-1]), mods[-1]


# --------------------------------------------------------------- 3. library growth
def library_growth():
    log = subprocess.run(
        ["git", "log", "--reverse", "--date=short", "--format=@%ad", "--numstat", "--",
         "GromovFillingArea"], cwd=ROOT, capture_output=True, text=True).stdout
    day, net = None, collections.OrderedDict()
    for line in log.splitlines():
        if line.startswith("@"):
            day = line[1:]
            net.setdefault(day, 0)
        elif line.strip() and day:
            p = line.split("\t")
            if len(p) == 3 and p[2].endswith(".lean") and p[0].isdigit():
                net[day] += int(p[0]) - int(p[1])
    days = [dt.date.fromisoformat(d) for d in net]
    cum = np.cumsum(list(net.values()))
    fig, ax = plt.subplots(figsize=(10, 3.4))
    ax.fill_between(days, cum, color=TEAL, alpha=0.25)
    ax.plot(days, cum, color=TEAL, lw=2.2)
    ax.set_title("Lean 4 lines committed (cumulative)", loc="left", fontweight="bold")
    ax.yaxis.set_major_formatter(matplotlib.ticker.FuncFormatter(lambda v, _: f"{v / 1e3:.0f}k"))
    ax.grid(color=GRID)
    fig.autofmt_xdate()
    save(fig, "library_growth.png")


# ------------------------------------------------------------ 4. hemisphere vs ladder
def hemisphere():
    fig = plt.figure(figsize=(6, 5))
    ax = fig.add_subplot(projection="3d")
    u, v = np.meshgrid(np.linspace(0, 2 * np.pi, 120), np.linspace(0, np.pi / 2, 50))
    x, y, z = np.cos(u) * np.sin(v), np.sin(u) * np.sin(v), np.cos(v)
    ax.plot_surface(x, y, z, facecolors=plt.cm.viridis(z), rstride=1, cstride=1,
                    linewidth=0, antialiased=True, alpha=0.95)
    th = np.linspace(0, 2 * np.pi, 400)
    ax.plot(np.cos(th), np.sin(th), 0 * th, color=RED, lw=3)
    for a0 in np.linspace(0, np.pi, 6, endpoint=False):  # antipodal geodesics
        s = np.linspace(0, np.pi, 100)
        ax.plot(np.cos(a0) * np.cos(s), np.sin(a0) * np.cos(s), np.sin(s), color="white",
                lw=1.1, alpha=0.9)
    ax.set_box_aspect((1, 1, 0.55))
    ax.set_axis_off()
    ax.view_init(24, 35)
    ax.set_title("Round hemisphere: boundary S¹ (red) of length 2π,\n"
                 "antipodal points at distance π, area exactly 2π", fontsize=10.5)
    save(fig, "hemisphere.png")


if __name__ == "__main__":
    bound_ladder()
    print("campaign", campaign())
    library_growth()
    hemisphere()
