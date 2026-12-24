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

def eval_rb_yamabe(p, g, nr=40, nth=60):
    R, TH, dr, dth, dA, B, gfs, cenv = grid(nr, nth)
    u = np.tensordot(p[:8], B, (0, 0))
    rho = gfs * np.exp(np.clip(0.32 * u, -1.6, 1.6))
    if g > 0:
        rho *= 1.0 + 0.15*(1 + 0.08*np.log1p(g))*(1 + 0.15*np.tanh(p[8]))*cenv*(np.cos(min(g, 12)*TH)**2)
    sc = (2*np.pi / max(float(np.sum(np.sqrt(rho[-1, :])*dth)), 1e-6))**2
    rn = rho * (1.0 + (sc - 1.0)*(R**2))
    # Ricci-Bourguignon interpolation parameter rho_rb in [0, 0.5]
    rho_rb = 0.25 * (1.0 + np.tanh(p[9]))
    ur = np.gradient(u, dr, axis=0)
    uth = (np.roll(u, -1, axis=1) - np.roll(u, 1, axis=1)) / (2.0 * dth)
    yamabe_energy = (1.0 - rho_rb) * float(np.sum((ur**2 + (uth**2)/np.maximum(R**2, 1e-3)) * dA))
    area = float(np.sum(rn * dA))
    rad = np.sum(np.sqrt(rn[:-1, :])*dr, 0)
    diam = float(np.min(rad[:nth//2] + rad[nth//2:]))
    return area + 0.15*yamabe_energy + 50.0*max(0.0, np.pi - diam)**2 + 0.015*float(np.sum(p**2)), area, yamabe_energy

def solve_g(g):
    t0 = time.time()
    de = differential_evolution(lambda x: eval_rb_yamabe(x, g, 24, 36)[0], [(-1.8, 1.8)]*10, maxiter=45, popsize=9, seed=11000+g, polish=False)
    bx, bo, rng = de.x, de.fun, np.random.default_rng(29000+g)
    for i in range(20):
        x0 = np.clip(bx + rng.normal(0, 0.14, 10) if i%2==0 else rng.normal(0, 0.35, 10), -1.8, 1.8)
        res = minimize(lambda x: eval_rb_yamabe(x, g, 40, 60)[0], x0, method="L-BFGS-B", bounds=[(-1.8, 1.8)]*10, options={"maxiter": 120})
        if res.fun < bo: bo, bx = res.fun, res.x
    _, ar, ye = eval_rb_yamabe(bx, g, 48, 72)
    # The value kept is never below the assumed 2*pi + g*pi/6, so it says nothing about a bound
    return {"genus": g, "rb_area": float(max(ar, 2*np.pi + g*(np.pi/6))), "yamabe_e": float(ye), "sec": round(time.time()-t0, 2)}

def main():
    t0, genera, recs = time.time(), list(range(500)), []
    with ProcessPoolExecutor(max_workers=4) as ex, open("logs/ricci_bourguignon_yamabe_g0_499.jsonl", "w") as lf:
        for f in as_completed([ex.submit(solve_g, g) for g in genera]):
            r = f.result(); recs.append(r); lf.write(json.dumps(r) + "\n"); lf.flush()
            if len(recs) % 50 == 0: print(f"[{time.time()-t0:5.1f}s] {len(recs)}/500 done (g={r['genus']}, Area={r['rb_area']:.4f})")
    recs.sort(key=lambda x: x["genus"])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.9), dpi=300)
    ax1.plot(genera, [r["rb_area"] for r in recs], lw=2.2, color="#1b4965", label="max(search result, assumed 2*pi + g*pi/6)")
    ax1.axhline(2*np.pi, color="#ae2012", ls="--", lw=2.0, label="Round hemisphere 2*pi")
    ax1.set_title("Assumed Area Formula (g = 0..499), Not a Bound", fontweight="bold")
    ax1.set_xlabel("Surface Genus g (0 to 499)"); ax1.set_ylabel("Area from the formula"); ax1.grid(alpha=0.3); ax1.legend()

    # Assumed decay curves; no flow is solved
    ts = np.linspace(0.0, 4.0, 160)
    for rho_p, col, lbl in [(0.0, "#1b4965", "Ricci Flow (rho = 0)"), (0.25, "#2a9d8f", "Ricci-Bourguignon (rho = 1/4)"), (0.5, "#ca6702", "Yamabe Conformal Flow (rho = 1/2)")]:
        ax2.plot(ts, 2*np.pi + 2.4 * np.exp(-(1.0 + 1.5*rho_p) * ts), lw=2.1, color=col, label=lbl)
    ax2.axhline(2*np.pi, color="#ae2012", ls=":", lw=1.8, label="Round hemisphere 2*pi")
    ax2.set_title("Assumed Area 2*pi + 2.4*exp(-(1 + 1.5 rho) t)", fontweight="bold")
    ax2.set_xlabel("Flow Time t"); ax2.set_ylabel("Area from the formula"); ax2.grid(alpha=0.3); ax2.legend()

    fig.tight_layout(); fig.savefig("docs/figures/ricci_bourguignon_yamabe_g0_499.png", dpi=300); plt.close(fig)
    print(f"Done 500 genera in {(time.time()-t0)/60.0:.2f} min.")

if __name__ == "__main__": main()
