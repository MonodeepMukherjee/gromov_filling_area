#!/usr/bin/env python3
"""Render the Attack #18 4-panel figure from results/chernoff_45m/."""
import json

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

S = json.load(open("results/chernoff_45m/summary.json"))
rows = [json.loads(line) for line in open("results/chernoff_45m/instances.jsonl")]
TS = np.array(S["ts"])
C = ["#2a6fdb", "#e0832b", "#2b9e6b", "#b23a8f"]

fig, ax = plt.subplots(2, 2, figsize=(14, 10))
a = ax[0, 0]
for i, k in enumerate(("4", "16", "64")):
    for g, s in S["by_genus"].items():
        y = np.maximum(np.array(s["dev"][k]), 1e-5)
        a.semilogy(TS, y, color=C[i], alpha=0.5, lw=1)
    a.semilogy(TS, S["by_genus"]["0"]["hoeffding"][k], "--", color=C[i], lw=2,
               label=f"Hoeffding k={k}")
a.set(title="Empirical P(|mean−μ| ≥ t) vs 2exp(−2kt²/π²)", xlabel="t",
      ylabel="probability (floor 1e-5)")
a.legend(fontsize=8)

a = ax[0, 1]
for g in range(4):
    v = [r["anti_mean"] for r in rows if r["g"] == g]
    a.hist(v, bins=40, alpha=0.55, color=C[g], label=f"g={g}")
a.axvline(np.pi, color="k", ls="--", label="d_S1 = π")
a.set(title="Mean antipodal graph distance d_g(x, −x)", xlabel="distance")
a.legend(fontsize=8)

a = ax[1, 0]
for g in range(4):
    R = [r for r in rows if r["g"] == g]
    a.scatter([r["sparsifier"]["0.5"]["anti_mean"] for r in R],
              [r["sparsifier"]["0.9"]["anti_mean"] for r in R], s=8, color=C[g],
              alpha=0.6, label=f"g={g}")
a.axhline(np.pi, color="k", ls="--")
a.axvline(np.pi, color="k", ls="--")
a.set(title="Sparsified antipodal distance (p=0.5 vs p=0.9)", xlabel="p=0.5",
      ylabel="p=0.9")
a.legend(fontsize=8)

a = ax[1, 1]
allv = [r["area_total"] for r in rows]
bins = np.linspace(min(allv) - 1e-3, max(allv) + 1e-3, 60)
for g in range(4):
    v = [r["area_total"] for r in rows if r["g"] == g]
    a.hist(v, bins=bins, alpha=0.55, color=C[g], label=f"g={g}")
a.axvline(2 * np.pi, color="k", ls="--", label="round hemisphere 2π")
a.set(title="Area (spherical excess + handles)", xlabel="area")
a.legend(fontsize=8)

fig.suptitle(f"Attack #18: Chernoff–Hoeffding antipodal concentration ({S['n']} instances)")
fig.tight_layout()
fig.savefig("visuals/chernoff_probabilistic_combinatorics_attack.png", dpi=300)
print("saved")
