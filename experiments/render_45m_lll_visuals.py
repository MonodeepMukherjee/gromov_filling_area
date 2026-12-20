#!/usr/bin/env python3
"""Render Attack #19 (LLL / Moser-Tardos tube packing) 4-panel figure at 300 DPI."""
import json
import os

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

rows = [json.loads(l) for l in open("results/lll_45m/instances.jsonl")]
G = sorted({r["g"] for r in rows})
cols = plt.cm.viridis(np.linspace(0, 0.9, len(G)))
fig, ax = plt.subplots(2, 2, figsize=(13, 10))

a = ax[0, 0]
for g, c in zip(G, cols):
    R = [r for r in rows if r["g"] == g]
    a.scatter([r["K"] + 0.08 * (g - 2) for r in R], [r["e_p_d1"] for r in R],
              s=12, color=c, label=f"g={g}", alpha=0.7)
a.axhline(1, color="crimson", ls="--", label="LLL threshold")
a.set(xlabel="tube slots K", ylabel="e·p·(d+1)", yscale="log",
      title="Symmetric LLL condition")
a.legend(fontsize=8)

a = ax[0, 1]
T = [r for r in rows if r["terminated"]]
for g, c in zip(G, cols):
    R = [r for r in T if r["g"] == g]
    a.scatter([r["mt_bound"] for r in R], [r["resamples"] for r in R], s=12, color=c,
              label=f"g={g}", alpha=0.7)
a.set(xlabel="symmetric MT bound m/d", ylabel="resamplings (terminated runs)",
      title="Moser–Tardos resamplings")
a.legend(fontsize=8)

a = ax[1, 0]
for g, c in zip(G, cols):
    v = [r["packed_area"] for r in T if r["g"] == g]
    if v:
        a.hist(v, bins=30, alpha=0.5, color=c, label=f"g={g}")
a.axvline(2 * np.pi, color="crimson", ls="--", label="2π")
a.set(xlabel="packed disjoint tube area", ylabel="count", title="Packed area")
a.legend(fontsize=8)

a = ax[1, 1]
term = [np.mean([r["terminated"] for r in rows if r["g"] == g]) for g in G]
ok = [np.mean([r["lll_ok"] for r in rows if r["g"] == g]) for g in G]
x = np.arange(len(G))
a.bar(x - 0.2, term, 0.4, label="MT terminated")
a.bar(x + 0.2, ok, 0.4, label="LLL hypothesis holds")
a.set(xticks=x, xticklabels=[f"g={g}" for g in G], ylabel="fraction", ylim=(0, 1.05),
      title="Per-genus outcome")
a.legend(fontsize=8)

fig.suptitle("Attack #19: LLL / Moser–Tardos geodesic tube packing (45 min)")
fig.tight_layout()
os.makedirs("visuals", exist_ok=True)
fig.savefig("visuals/lovasz_local_lemma_packing_attack.png", dpi=300)
print("wrote visuals/lovasz_local_lemma_packing_attack.png")
