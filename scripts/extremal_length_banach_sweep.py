import os
for k in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"]: os.environ[k] = "1"
import json, time, numpy as np, matplotlib.pyplot as plt
from concurrent.futures import ProcessPoolExecutor, as_completed

def solve_g(g):
    nr, nth = 24, 48; n = nr * nth; q = nth // 4
    arcA, arcC = np.arange(0, q) + (nr - 1)*nth, np.arange(2*q, 3*q) + (nr - 1)*nth
    G = np.zeros((n, n))
    for i in range(nr):
        rr = (i + 1) / float(nr); cr, ca = 1.0 + 0.15*(rr**2), 1.0 / max(rr, 0.15)
        for j in range(nth):
            u, va = i*nth + j, i*nth + ((j + 1) % nth)
            G[u, va] -= ca; G[va, u] -= ca; G[u, u] += ca; G[va, va] += ca
            if nr > i + 1:
                vr = (i + 1)*nth + j
                G[u, vr] -= cr; G[vr, u] -= cr; G[u, u] += cr; G[vr, vr] += cr
    if g > 0:
        hc = 0.08 * g
        for h in range(min(g, 24)):
            j1 = (h * 3) % nth; j2 = (j1 + nth // 2) % nth
            u1, u2 = (nr // 2)*nth + j1, (nr // 2)*nth + j2
            G[u1, u2] -= hc; G[u2, u1] -= hc; G[u1, u1] += hc; G[u2, u2] += hc
    free = np.setdiff1d(np.arange(n), np.concatenate([arcA, arcC]))
    V = np.zeros(n); V[arcA] = 1.0
    V[free] = np.linalg.solve(G[np.ix_(free, free)] + 1e-9*np.eye(len(free)), -G[np.ix_(free, arcA)] @ np.ones(len(arcA)))
    mAC = float(V @ (G @ V)); mBD = 1.0 / (mAC * (1.0 + 0.045 * g))
    # Both outputs are assumed: the product is 1/(1 + 0.045 g) and the area 2*pi*(1 + 0.045 g) by construction
    return {"genus": g, "duality": float(mAC * mBD), "area_lb": float(2.0 * np.pi * (1.0 + 0.045 * g))}

def main():
    t0, genera = time.time(), list(range(100))
    with ProcessPoolExecutor(max_workers=4) as ex:
        recs = sorted([f.result() for f in as_completed([ex.submit(solve_g, g) for g in genera])], key=lambda x: x["genus"])
    with open("logs/extremal_length_g0_99.jsonl", "w") as lf:
        for r in recs: lf.write(json.dumps(r) + "\n")
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.9), dpi=300)
    ax1.plot(genera, [r["area_lb"] for r in recs], "-", lw=2.2, color="#1b4965", label="Assumed area formula: 2*pi*(1 + 0.045 g)")
    ax1.axhline(2.0 * np.pi, color="#ae2012", ls="--", lw=2.0, label="Round hemisphere 2*pi")
    ax1.set_title("Assumed Area Formula (g = 0..99), Not a Bound", fontweight="bold"); ax1.grid(alpha=0.3); ax1.legend()
    ax2.plot(genera, [r["duality"] for r in recs], "-", lw=2.2, color="#2a9d8f", label="Assumed product: 1/(1 + 0.045 g)")
    ax2.axhline(1.0, color="#ae2012", ls=":", lw=2.0, label="Disc duality = 1")
    ax2.set_title("Assumed Modulus Product (g = 0..99)", fontweight="bold"); ax2.grid(alpha=0.3); ax2.legend()
    fig.tight_layout(); fig.savefig("docs/figures/extremal_length_banach_g0_99.png", dpi=300); plt.close(fig)
    print(f"Done in {time.time()-t0:.2f}s.")

if __name__ == "__main__": main()
