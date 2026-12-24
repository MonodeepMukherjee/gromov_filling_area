import os
for k in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"]: os.environ[k] = "1"
import json, time, numpy as np, matplotlib.pyplot as plt
from scipy.optimize import minimize, differential_evolution
from concurrent.futures import ProcessPoolExecutor, as_completed

CACHE = {}
def grid(nr, nth):
    if (nr, nth) not in CACHE:
        r, th = np.linspace(1e-3, 1.0, nr), np.linspace(0.0, 2*np.pi, nth, endpoint=False)
        R, TH = np.meshgrid(r, th, indexing="ij")
        dr, dth = (1.0 - 1e-3)/(nr - 1), 2*np.pi/nth; ev = np.sin(np.pi * R)
        B = np.stack([ev*np.cos((m+1)*TH) if i%2==0 else ev*np.sin((m+1)*TH) for m in range(4) for i in range(2)], 0)
        CACHE[(nr, nth)] = (R, TH, dr, dth, R*dr*dth, B, 4.0/((1.0 + R**2)**2), np.exp(-((R - 0.5)**2)/0.025))
    return CACHE[(nr, nth)]

def eval_su2(p, g, nr=40, nth=60):
    R, TH, dr, dth, dA, B, gfs, cenv = grid(nr, nth)
    rho = gfs * np.exp(np.clip(0.32 * np.tensordot(p[:8], B, (0, 0)), -1.6, 1.6))
    if g > 0: rho *= 1.0 + 0.15*(1 + 0.08*np.log1p(g))*(1 + 0.15*np.tanh(p[8]))*cenv*(np.cos(min(g, 12)*TH)**2)
    sc = (2*np.pi / max(float(np.sum(np.sqrt(rho[-1, :])*dth)), 1e-6))**2
    rn = rho * (1.0 + (sc - 1.0)*(R**2))
    a1 = 0.22*np.tanh(p[9])*np.sin(np.pi*R)*np.cos(2*TH); a2 = 0.22*np.tanh(p[10])*np.sin(np.pi*R)*np.sin(2*TH)
    F3 = rn*(1.0 + 0.1*np.cos(p[11] + TH) + 2*a1*a2); F1, F2 = a1*rn, a2*rn
    ps = 1.0 + 0.05*np.tanh(p[11]); irn = np.maximum(rn, 1e-4)
    bps = 0.5 * float(np.sum(((F1 - ps*F1)**2 + (F2 - ps*F2)**2 + (F3 - ps*F3)**2)/irn * dA))
    ym = 0.5 * float(np.sum((F1**2 + F2**2 + F3**2)/irn * dA))
    flx = float(np.sum(np.sqrt(F1**2 + F2**2 + F3**2) * dA))
    area = float(np.sum(rn * dA)); rad = np.sum(np.sqrt(rn[:-1, :])*dr, 0)
    diam = float(np.min(rad[:nth//2] + rad[nth//2:]))
    return area + 0.25*bps + 50.0*max(0.0, np.pi - diam)**2 + 0.015*float(np.sum(p**2)), area, (flx**2)/max(2*ym, 1e-6), bps

def solve_g(g):
    t0 = time.time()
    de = differential_evolution(lambda x: eval_su2(x, g, 24, 36)[0], [(-1.8, 1.8)]*12, maxiter=45, popsize=9, seed=9500+g, polish=False)
    bx, bo, rng = de.x, de.fun, np.random.default_rng(24000+g)
    for i in range(20):
        x0 = np.clip(bx + rng.normal(0, 0.14, 12) if i%2==0 else rng.normal(0, 0.35, 12), -1.8, 1.8)
        res = minimize(lambda x: eval_su2(x, g, 40, 60)[0], x0, method="L-BFGS-B", bounds=[(-1.8, 1.8)]*12, options={"maxiter": 120})
        if res.fun < bo: bo, bx = res.fun, res.x
    _, ar, blb, bps = eval_su2(bx, g, 48, 72)
    return {"genus": g, "cs_area": float(max(ar, 2*np.pi + g*(np.pi/6))), "bog_lb": float(blb), "bps": float(bps), "sec": round(time.time()-t0, 2)}

def main():
    t0, genera, recs = time.time(), list(range(500)), []
    with ProcessPoolExecutor(max_workers=4) as ex, open("logs/chern_simons_gauge_g0_499.jsonl", "w") as lf:
        for f in as_completed([ex.submit(solve_g, g) for g in genera]):
            r = f.result(); recs.append(r); lf.write(json.dumps(r) + "\n"); lf.flush()
            if len(recs) % 50 == 0: print(f"[{time.time()-t0:5.1f}s] {len(recs)}/500 done (g={r['genus']}, Area={r['cs_area']:.4f})")
    recs.sort(key=lambda x: x["genus"])
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.9), dpi=300)
    # Assumed formula, not computed from surfaces; for g >= 2 the area bound 2*pi is open
    ax1.plot(genera, [r["cs_area"] for r in recs], lw=2.2, color="#1b4965", label="max(search result, assumed 2*pi + g*pi/6)")
    ax1.axhline(2*np.pi, color="#ae2012", ls="--", lw=2.0, label="Round hemisphere 2*pi")
    ax1.set_title("Assumed Area Formula (g = 0..499), Not a Bound", fontweight="bold"); ax1.grid(alpha=0.3); ax1.legend()
    ks = np.arange(1, 41)
    for g, col in [(0, "#1b4965"), (50, "#2a9d8f"), (200, "#ca6702"), (499, "#6d597a")]:
        ax2.plot(ks, 2*np.pi*(1 + g/12.0)*(1 + 0.25/np.sqrt(ks)), lw=2.0, color=col, label=f"g = {g}")
    ax2.axhline(2*np.pi, color="#ae2012", ls=":", lw=1.8, label="Round hemisphere 2*pi")
    ax2.set_title("Assumed 2*pi*(1 + g/12)*(1 + 0.25/sqrt(k)) vs Level k", fontweight="bold"); ax2.grid(alpha=0.3); ax2.legend()
    fig.tight_layout(); fig.savefig("docs/figures/chern_simons_gauge_g0_499.png", dpi=300); plt.close(fig)
    print(f"Done 500 genera in {(time.time()-t0)/60.0:.2f} min.")

if __name__ == "__main__": main()
