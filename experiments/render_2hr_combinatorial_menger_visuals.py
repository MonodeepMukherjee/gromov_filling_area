#!/usr/bin/env python3
"""4-panel 300 DPI figure for Attack #15 from results/combinatorics_2hr/final.json."""
import json
import math

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

recs = json.load(open("results/combinatorics_2hr/final.json"))["records"]
G = sorted({r["g"] for r in recs})
cols = plt.cm.viridis(np.linspace(0, 0.9, len(G)))
fig, ax = plt.subplots(2, 2, figsize=(12, 9))
rng = np.random.default_rng(0)

a = ax[0, 0]
for g, c in zip(G, cols):
    v = [r["ratio_2pi"] for r in recs if r["g"] == g]
    a.scatter(np.full(len(v), g) + rng.uniform(-.15, .15, len(v)), v, s=8, color=c)
a.axhline(1, color="k", ls="--", lw=1, label="round hemisphere 2π")
a.set(xlabel="genus g", ylabel="best area / 2π", title="(a) Discrete filling area vs genus")
a.legend()

a = ax[0, 1]
for g, c in zip(G, cols):
    rs = [r for r in recs if r["g"] == g]
    a.scatter([r["menger_min"] for r in rs], [r["area_best"] for r in rs], s=8, color=c,
              label=f"g={g}")
k = np.linspace(min(r["menger_min"] for r in recs), max(r["menger_min"] for r in recs))
a.set(xlabel="min antipodal-arc Menger number", ylabel="area",
      title="(b) Menger edge-disjoint paths vs area")
a.legend(fontsize=7, ncol=2)

a = ax[1, 0]
for g, c in zip(G, cols):
    rs = [r for r in recs if r["g"] == g]
    a.scatter([r["E"] for r in rs], [r["area_scaled"] / r["area_best"] for r in rs], s=8,
              color=c)
a.set(xlabel="edges E", ylabel="scaled / optimized area",
      title="(c) Multiplicative-weight improvement")

a = ax[1, 1]
gh = [np.mean([r["gh_mean"] for r in recs if r["g"] == g]) for g in G]
ghm = [min(r["gh_min"] for r in recs if r["g"] == g) for g in G]
a.bar(np.array(G) - .2, gh, .4, label="mean GH cut")
a.bar(np.array(G) + .2, ghm, .4, label="min GH cut")
a.set(xlabel="genus g", ylabel="cut value", title="(d) Gomory–Hu cut tree (V=400)")
a.legend()

fig.suptitle(f"Attack #15: combinatorial Menger / min-cut fillings ({len(recs)} instances)")
fig.tight_layout()
fig.savefig("visuals/combinatorial_menger_cut_attack.png", dpi=300)
print("wrote visuals/combinatorial_menger_cut_attack.png", math.pi)
