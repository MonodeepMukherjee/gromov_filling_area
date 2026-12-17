import os, json, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def generate_markoff_triples(max_depth=7):
    triples = {(1, 1, 1), (1, 1, 2), (1, 2, 5)}
    frontier = [(1, 2, 5)]
    for _ in range(max_depth):
        nxt = []
        for a, b, c in frontier:
            for cand in [
                tuple(sorted((a, b, 3 * a * b - c))),
                tuple(sorted((a, c, 3 * a * c - b))),
                tuple(sorted((b, c, 3 * b * c - a))),
            ]:
                if cand not in triples and 25000 - cand[2] >= 0:
                    triples.add(cand)
                    nxt.append(cand)
        frontier = nxt
    return sorted({x for t in triples for x in t})

def mirzakhani_D(L0, l1, l2):
    half_sum = 0.5 * (l1 + l2)
    num = np.exp(0.5 * L0) + np.exp(half_sum)
    den = np.exp(-0.5 * L0) + np.exp(half_sum)
    return 2.0 * np.log(num / den)

def run_mcshane_analysis():
    m_vals = generate_markoff_triples(max_depth=8)
    terms_punctured, lengths = [], []
    for m in m_vals:
        mult = 3 if m in (1, 2) else 6
        L = 2.0 * np.arccosh((3.0 * m) / 2.0)
        lengths.append(float(L))
        terms_punctured.append(float(mult * (1.0 / (1.0 + np.exp(L)))))

    partial_mcshane = np.cumsum(terms_punctured)
    L0 = 2.0 * np.pi
    raw_mirz = [
        (3 if m in (1, 2) else 6) * float(mirzakhani_D(L0, L, L))
        for m, L in zip(m_vals, lengths)
    ]
    partial_mirz = np.cumsum(raw_mirz)

    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 2, figsize=(11.8, 4.5))

    idx = np.arange(1, len(partial_mcshane) + 1)
    ax[0].plot(idx, partial_mcshane, "o-", color="#1b9e77", lw=2.2, markersize=4,
               label=r"Markoff Partial Sum $\sum \frac{1}{1 + e^{\ell(\gamma)}}$")
    ax[0].axhline(0.5, color="#d95f02", ls="--", lw=2.2, label=r"McShane Limit $\frac{1}{2} = 0.5000$")
    ax[0].set(title="1. Classical McShane Identity on Punctured Torus",
              xlabel="Distinct Markoff Length Classes Included", ylabel="Accumulated McShane Weight")
    ax[0].grid(alpha=0.3); ax[0].legend(loc="lower right")

    ax[1].plot(idx, partial_mirz, "s-", color="#7570b3", lw=2.2, markersize=4,
               label=r"Mirzakhani Sum $\sum \mathcal{D}(2\pi, \ell(\gamma), \ell(\gamma))$")
    ax[1].axhline(L0, color="#1b9e77", ls="--", lw=2.2, label=r"Boundary Length $L_0 = 2\pi \approx 6.2832$")
    ax[1].set(title=r"2. Mirzakhani Bordered Identity ($L_0 = 2\pi$)",
              xlabel="Distinct Markoff Length Classes Included", ylabel="Accumulated Boundary Gap")
    ax[1].grid(alpha=0.3); ax[1].legend(loc="lower right")

    fig.tight_layout(); fig.savefig("visualizations/mcshane_identity.png"); plt.close(fig)

    out = {
        "markoff_classes_evaluated": len(m_vals),
        "mcshane_partial_sum": round(float(partial_mcshane[-1]), 6),
        "mcshane_exact_target": 0.5,
        "mirzakhani_L0": round(L0, 6),
        "mirzakhani_partial_sum": round(float(partial_mirz[-1]), 6),
    }
    os.makedirs("results", exist_ok=True)
    with open("results/mcshane_identity.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))

if __name__ == "__main__":
    run_mcshane_analysis()
