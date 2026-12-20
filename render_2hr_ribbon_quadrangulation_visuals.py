#!/usr/bin/env python3
"""4-panel 300 DPI figure for Attack #17 from results/ribbon_comb_2hr/final.json."""
import json
import math

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

from run_2hr_ribbon_quadrangulation_attack import base_triangulation, quadrangulate  # noqa

recs = json.load(open("results/ribbon_comb_2hr/final.json"))["records"]
G = sorted({r["g"] for r in recs})
fig, ax = plt.subplots(2, 2, figsize=(12, 10))

a = ax[0, 0]
P, tri = base_triangulation(80, np.random.default_rng(0), flips=20, stellar=10)
pts, Q, E, _ = quadrangulate(P, tri)
for u, v in E:
    a.plot(*pts[[u, v]].T, lw=0.4, c="#4a6fa5")
a.set_aspect("equal")
a.set_title("Boundary-anchored quadrangulation (small sample)")
a.axis("off")

a = ax[0, 1]
for g in G:
    rs = [r for r in recs if r["g"] == g]
    a.scatter([r["V"] for r in rs], [r["ratio_2pi"] for r in rs], s=8, label=f"g={g}")
a.axhline(1, c="k", ls="--", lw=1, label="hemisphere 2π")
a.set_xlabel("V (quad vertices)")
a.set_ylabel("area / 2π")
a.set_title("Heuristic filling area vs size")
a.legend(fontsize=7)

a = ax[1, 0]
best = [min(r["ratio_2pi"] for r in recs if r["g"] == g) for g in G]
mean = [np.mean([r["ratio_2pi"] for r in recs if r["g"] == g]) for g in G]
x = np.arange(len(G))
a.bar(x - 0.2, best, 0.4, label="best")
a.bar(x + 0.2, mean, 0.4, label="mean")
a.axhline(1, c="k", ls="--", lw=1)
a.set_xticks(x, [f"g={g}" for g in G])
a.set_ylabel("area / 2π")
a.set_title("Face-sum by genus (handle-shortcut model)")
a.legend()

a = ax[1, 1]
err = [abs(r["gb_defect"] - r["gb_target"]) + 1e-17 for r in recs]
a.hist(np.log10(err), bins=30, color="#a5584a")
a.set_xlabel("log10 |Σ defect − 2πχ|")
a.set_title("Discrete Gauss–Bonnet defect conservation (χ = 1)")

fig.suptitle("Attack #17: ribbon-graph quadrangulation face-packing (heuristic numerics)")
fig.tight_layout()
fig.savefig("visuals/ribbon_graph_quadrangulation_attack.png", dpi=300)
print("wrote visuals/ribbon_graph_quadrangulation_attack.png", math.pi)
