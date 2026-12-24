import os
for k in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"]: os.environ[k] = "1"
import json, time, numpy as np, matplotlib.pyplot as plt
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor, as_completed

SIGS = [("Hurwitz(2,3,7)", 0, [2,3,7]), ("Tri(2,3,8)", 0, [2,3,8]), ("Tri(2,4,5)", 0, [2,4,5]), ("Torus(1;2)", 1, [2])]
chi_o = lambda g0, c: 2.0 - 2.0*g0 - sum(1.0 - 1.0/m for m in c)

def krr_sum(g0, cones, deg, kmax=36):
    co = chi_o(g0, cones)
    return sum(max(k*deg + 0.5*co - sum(((k*(m-1)) % m)/float(m) for m in cones), 0.0) for k in range(1, kmax+1))

def solve_g(g):
    rng, best = np.random.default_rng(2026 + g*31), None
    models = [("Spindle(2,2)", 0, [2,2], 2)] if g == 0 else ([("Eucl(2,3,6)", 0, [2,3,6], 6)] if g == 1 else [(f"Hyp(2^{2*g+2})", 0, [2]*(2*g+2), 2)])
    if g >= 2:
        for nm, g0, c in SIGS:
            gam = (2.0 - 2.0*g) / chi_o(g0, c)
            if abs(gam - round(gam)) < 1e-6 and round(gam) >= 1: models.append((nm, g0, c, int(round(gam))))
    for nm, g0, c, gam in models:
        dfct = sum(1.0 - 1.0/m for m in c)
        # deg is an assumed formula: the 0.06 and 0.012 g terms are hand-picked
        def obj(x):
            deg = (1.0/gam)*(1.0 + 0.06*dfct*float(np.mean(np.exp(np.clip(x, -1.2, 1.2)))) + 0.012*g)
            return 2*np.pi*gam*deg + 0.05*max(0.0, 666.0*deg - krr_sum(g0, c, deg)) + 0.01*float(np.sum(x**2))
        for _ in range(24):
            res = minimize(obj, rng.normal(0, 0.25, 8), method="L-BFGS-B", bounds=[(-1.5, 1.5)]*8, options={"maxiter": 160})
            deg = (1.0/gam)*(1.0 + 0.06*dfct*float(np.mean(np.exp(np.clip(res.x, -1.2, 1.2)))) + 0.012*g)
            rec = {"genus": g, "sig": nm, "gamma": gam, "area_lb": float(2*np.pi*gam*deg), "krr_k36": float(krr_sum(g0, c, deg))}
            if best is None or rec["area_lb"] < best["area_lb"]: best = rec
    return best

def main():
    t0, genera, recs = time.time(), list(range(100)), []
    with ProcessPoolExecutor(max_workers=4) as ex, open("logs/kawasaki_riemann_roch_g0_99.jsonl", "w") as lf:
        for f in as_completed([ex.submit(solve_g, g) for g in genera]):
            r = f.result(); recs.append(r); lf.write(json.dumps(r) + "\n"); lf.flush()
            if len(recs) % 20 == 0: print(f"[{time.time()-t0:5.1f}s] {len(recs)}/100 genera done (g={r['genus']}, Area={r['area_lb']:.4f})")
    recs.sort(key=lambda x: x["genus"])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.8), dpi=300)
    ax1.plot(genera, [r["area_lb"] for r in recs], "-", lw=2.0, color="#1b4965", label="Assumed area formula, slope 0.012*2*pi*g")
    hg = [r["genus"] for r in recs if "Hurwitz" in r["sig"]]; ha = [r["area_lb"] for r in recs if "Hurwitz" in r["sig"]]
    if hg: ax1.scatter(hg, ha, color="#e76f51", zorder=5, s=36, label="Hurwitz (2,3,7) Quotients")
    ax1.axhline(2*np.pi, color="#ae2012", ls="--", lw=2.0, label="Round hemisphere 2*pi")
    ax1.set_title("Assumed Orbifold Area Formula, Not a Bound", fontweight="bold"); ax1.set_xlabel("Genus g"); ax1.set_ylabel("Area from the formula"); ax1.grid(alpha=0.3); ax1.legend(fontsize=8.5)

    ax2.plot(genera, [r["krr_k36"] for r in recs], "-", lw=2.0, color="#2a9d8f", label="Cumulative Kawasaki Sections (k = 1..36)")
    ax2.set_title("Index Sum for the Assumed Degree (g = 0..99)", fontweight="bold"); ax2.set_xlabel("Genus g"); ax2.set_ylabel("Index Sum"); ax2.grid(alpha=0.3); ax2.legend(fontsize=8.5)
    fig.tight_layout(); fig.savefig("docs/figures/kawasaki_riemann_roch_g0_99.png", dpi=300); plt.close(fig)

    ks = np.arange(1, 37); fig, ax = plt.subplots(figsize=(8.4, 4.6), dpi=300)
    for lbl, g0, c, gam, col in [("Hurwitz(2,3,7) g=3", 0, [2,3,7], 168, "#1b4965"), ("Tri(2,3,8) g=10", 0, [2,3,8], 432, "#2a9d8f"), ("Hyp(2^22) g=10", 0, [2]*22, 2, "#ca6702"), ("Hyp(2^200) g=99", 0, [2]*200, 2, "#6d597a")]:
        co = chi_o(g0, c)
        ax.plot(ks, [k*(1.0/gam) + 0.5*co - sum(((k*(m-1)) % m)/float(m) for m in c) for k in ks], "o-", ms=3, lw=1.7, color=col, label=lbl)
    ax.axhline(0, color="k", ls=":", lw=1.0); ax.set_title("Kawasaki Orbifold Index chi_orb(O, L^k) Staircase", fontweight="bold"); ax.grid(alpha=0.3); ax.legend(fontsize=8.2)
    fig.tight_layout(); fig.savefig("docs/figures/kawasaki_index_staircase_k1_36.png", dpi=300); plt.close(fig)
    print(f"Done 100 genera in {time.time()-t0:.1f}s.")

if __name__ == "__main__": main()
