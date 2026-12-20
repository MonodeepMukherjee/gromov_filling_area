#!/usr/bin/env python3
"""Six-panel 300 DPI figure for Attack #13 (experiments/run_100hr_spectral_teichmuller_attack.py)."""
import json
import math
import os

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

OUT = os.environ.get("ST_OUT", "results/intense_100hr")
FIG = os.environ.get("ST_FIG", "visuals/spectral_teichmuller_100hr_attack.png")
PI = math.pi


def main():
    state = {int(k): v for k, v in json.load(open(os.path.join(OUT, "state.json"))).items()}
    tasks = [json.loads(x) for x in open(os.path.join(OUT, "tasks.jsonl"))]
    gs = sorted(state)
    cmap = plt.get_cmap("viridis")
    col = {g: cmap(i / max(1, len(gs) - 1)) for i, g in enumerate(gs)}
    fig, ax = plt.subplots(2, 3, figsize=(16, 9.5))

    a = ax[0, 0]
    area = [state[g]["full"]["area"] for g in gs]
    adm = [state[g]["full"]["defect"] <= 0.02 for g in gs]
    a.plot(gs, area, "k-", lw=1, zorder=1)
    a.scatter(gs, area, c=["tab:green" if x else "tab:red" for x in adm], zorder=2,
              label="best state (green: admissible)")
    a.axhline(2 * PI, color="tab:blue", ls="--", label="2π (hemisphere)")
    a.plot(gs, [2 * PI + g for g in gs], ":", color="gray", label="2π + g")
    a.set(xlabel="genus g", ylabel="area", title="Best admissible area per genus")
    a.legend(fontsize=8)

    a = ax[0, 1]
    for g in gs:
        h = np.array(state[g].get("history", []))
        if len(h):
            a.plot(h[:, 0] / 3600, h[:, 1] - 2 * PI, ".-", color=col[g], ms=3, label=f"g={g}")
    a.axhline(0, color="tab:blue", ls="--")
    a.set(xlabel="wall time (h)", ylabel="task area − 2π", title="Task results over time")
    a.legend(fontsize=7, ncol=3)

    a = ax[0, 2]
    t = [x for x in tasks if x["g"] > 0]
    if t:
        sc = a.scatter([x["fn"][0] for x in t], [x["fn"][1] for x in t],
                       c=[x["full"]["area"] - 2 * PI - x["g"] for x in t], cmap="coolwarm",
                       s=[8 + 4 * x["g"] for x in t],
                       marker="o", edgecolors=["k" if x["full"]["defect"] <= 0.02 else "none"
                                               for x in t])
        fig.colorbar(sc, ax=a, label="area − 2π − g")
    a.set(xlabel="handle circumference ℓ", ylabel="handle length L",
          title="Fenchel–Nielsen lengths explored (ring = admissible)")

    a = ax[1, 0]
    for g in gs:
        a.plot(state[g]["lap"], ".-", color=col[g], ms=2, lw=0.8, label=f"g={g}")
    a.set(xlabel="index k", ylabel="λ_k", title="Neumann Laplacian, bottom 60")
    a.legend(fontsize=7, ncol=3)

    a = ax[1, 1]
    for g in gs:
        a.plot(state[g]["stek"], ".-", color=col[g], ms=2, lw=0.8)
    a.plot(np.arange(60), (np.arange(60) + 1) // 2, "k:", lw=1, label="disk: ⌈k/2⌉")
    a.set(xlabel="index k", ylabel="σ_k", title="Steklov (Dirichlet-to-Neumann), bottom 60")
    a.legend(fontsize=8)

    a = ax[1, 2]
    a.plot(gs, area, "ko-", label="measured area")
    a.plot(gs, [state[g]["weyl_area"] for g in gs], "s--", color="tab:orange",
           label="Weyl estimate 4π·59/λ₅₉")
    a.axhline(2 * PI, color="tab:blue", ls="--")
    b = a.twinx()
    b.plot(gs, [state[g]["logdet"] for g in gs], "^:", color="tab:purple")
    b.set_ylabel("discrete log det′ Δ (purple)")
    a.set(xlabel="genus g", ylabel="area", title="Spectral area estimate and determinant")
    a.legend(fontsize=8, loc="upper left")

    fig.suptitle("Attack #13: spectral / Teichmüller search for small fillings "
                 "(N = 512 boundary nodes, genus 0–8)", fontsize=13)
    fig.tight_layout()
    os.makedirs(os.path.dirname(FIG), exist_ok=True)
    fig.savefig(FIG, dpi=300)
    print("wrote", FIG)


if __name__ == "__main__":
    main()
