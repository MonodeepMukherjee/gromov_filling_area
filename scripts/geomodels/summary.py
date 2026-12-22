#!/usr/bin/env python3
"""Smallest rho per approach and filling genus, read from results/geomodels/*.json."""
import json
import os

from common import AQUA, BLUE, INK2, ORANGE, RES, bound_line, plt_setup, save_fig, save_json


def load(n):
    with open(os.path.join(RES, n + ".json")) as h:
        return json.load(h)


def main():
    best = {}

    def put(a, g, r):
        if g in (0, 1, 2):
            best.setdefault(a, {})[int(g)] = min(r, best.get(a, {}).get(int(g), 1e9))
    d = load("a01_odd_s3")
    for r in d["path"] + d["random_cubics"]:
        if r["genus_X"] is not None and r["genus_X"] % 2 == 0:
            put("1 odd zero sets in S³", r["genus_X"] / 2, r["rho"])
    for r in load("a02_tunnels")["rows"]:
        put("2 tunnelled bodies", r["genus_M"], r["rho"])
    for r in load("a03_hyperbolic")["rows"]:
        put("3 hyperbolic gluings", r["genus_M"], r["rho"])
    for c, r in load("a04_flat_gluings")["best"].items():
        put("4 flat gluings", (1 - int(c)) // 2, r["rho_fine"])
    for r in load("a05_triangulations")["rows"]:
        put("5 triangulations", r["genus_M"], r["rho"])
    for r in load("a06_slits")["best"]:
        put("6 slit handles", r["genus"], r["rho"])
    put("7 real (3,3) curves", 2, load("a07_real_curves")["best"]["rho"])
    for r in load("a08_regular_maps"):
        put("8 regular maps", r["genus_M"], min(r["rho_const"], r["rho_flat"]))
    for c, v in load("a09_curvature_sweep")["envelope"].items():
        put("9 curvature sweep", (1 - int(c)) // 2, min(v))
    d = load("a10_berger")
    for r in d["berger"] + d["ellipsoids"]:
        if r["genus_X"] is not None and r["genus_X"] % 2 == 0:
            put("10 Berger / ellipsoid", r["genus_X"] / 2, r["rho"])
    save_json("summary", best)
    for a, v in best.items():
        print(a, {g: round(x, 4) for g, x in sorted(v.items())})
    plt = plt_setup()
    fig, ax = plt.subplots(figsize=(11, 4.6))
    names = list(best)
    for g, c, mk in ((0, BLUE, "o"), (1, ORANGE, "s"), (2, AQUA, "^")):
        q = [(i + .2 * (g - 1), best[n][g]) for i, n in enumerate(names) if g in best[n]]
        ax.scatter(*zip(*q), color=c, marker=mk, s=70, label=f"filling genus {g}", zorder=3)
        for x, y in q:
            if g == 2:
                ax.annotate(f"{y:.2f}", (x, y), (0, 8), textcoords="offset points", ha="center",
                            fontsize=8.5, color=INK2)
    ax.set_yscale("log"); ax.minorticks_off(); ax.set_ylim(.88, 16)
    ax.set_yticks([1, 1.5, 2, 3, 5, 10], ["1", "1.5", "2", "3", "5", "10"])
    bound_line(ax, "conjecture: ρ ≥ 1", x=.32)
    ax.set_xticks(range(len(names)), ["\n".join(n.replace(" / ", "/").split(" ", 2)) for n in names], fontsize=8)
    ax.set_xlim(-.6, len(names) - .1)
    ax.set_ylabel("smallest ρ found (log scale)"); ax.legend(loc="upper right", ncol=3)
    ax.set_title("No model beats the hemisphere (genus-2 values labelled)")
    fig.tight_layout(); save_fig(fig, "summary")


if __name__ == "__main__":
    main()
