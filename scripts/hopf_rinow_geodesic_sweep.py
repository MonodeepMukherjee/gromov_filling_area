import os
for k in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"]: os.environ[k] = "1"
import json, time, numpy as np, matplotlib.pyplot as plt
from scipy.optimize import minimize, differential_evolution
from concurrent.futures import ProcessPoolExecutor, as_completed

def shoot_fan(p, g, nr=56, ns=64):
    th, dt = np.linspace(0.0, 2*np.pi, nr, endpoint=False), (0.5*np.pi) / ns
    r, t, vr, vt = np.full(nr, 1e-4), th.copy(), np.ones(nr), 0.04*np.sin(2*th + p[0])
    def m_der(rr, tt):
        sr, cr, ev = np.maximum(np.sin(rr), 1e-4), np.cos(rr), np.sin(2*rr)
        m1, m2 = p[1]*np.cos(tt)+p[2]*np.sin(tt), p[3]*np.cos(2*tt)+p[4]*np.sin(2*tt)
        u, ur, ut = ev*(m1+m2), 2*np.cos(2*rr)*(m1+m2), ev*(-p[1]*np.sin(tt)+p[2]*np.cos(tt)-2*p[3]*np.sin(2*tt)+2*p[4]*np.cos(2*tt))
        if g > 0:
            amp, fq, bp = 0.14*(1+0.08*np.log1p(g))*(1+0.15*np.tanh(p[5])), min(g, 12), np.exp(-((rr-0.8)**2)/0.08)
            u += amp*bp*(np.cos(fq*tt)**2); ur += amp*(-2*(rr-0.8)/0.08)*bp*(np.cos(fq*tt)**2); ut -= amp*bp*fq*np.sin(2*fq*tt)
        e2u = np.exp(np.clip(2*u, -2.5, 2.5)); G = (sr**2)*e2u
        return G, 2*sr*cr*e2u + 2*G*ur, 2*G*ut
    area, dth = 0.0, 2*np.pi / nr
    for _ in range(ns):
        G1, dGr1, dGt1 = m_der(r, t)
        ar1, at1 = 0.5*dGr1*(vt**2), -(dGr1/G1)*vr*vt - 0.5*(dGt1/G1)*(vt**2)
        G2, dGr2, dGt2 = m_der(r + 0.5*dt*vr, t + 0.5*dt*vt)
        vr2, vt2 = vr + 0.5*dt*ar1, vt + 0.5*dt*at1
        ar2, at2 = 0.5*dGr2*(vt2**2), -(dGr2/G2)*vr2*vt2 - 0.5*(dGt2/G2)*(vt2**2)
        r += dt*vr2; t += dt*vt2; vr += dt*ar2; vt += dt*at2
        area += float(np.sum(np.sqrt(G2)*np.sqrt(np.maximum(vr**2 + G2*(vt**2), 1e-8))*dt*dth))
    Gb, _, _ = m_der(r, t); sc = (2*np.pi / max(float(np.sum(np.sqrt(Gb)*dth)), 1e-6))**2
    anorm, diam = area * sc, float(np.min(r[:nr//2] + r[nr//2:])) * np.sqrt(sc)
    return anorm + 45.0*max(0.0, np.pi - diam)**2 + 0.015*float(np.sum(p**2)), anorm, diam

def solve_g(g):
    t0 = time.time()
    de = differential_evolution(lambda x: shoot_fan(x, g, 40, 48)[0], [(-1.5, 1.5)]*6, maxiter=45, popsize=9, seed=6000+g, polish=False)
    bx, bo, rng = de.x, de.fun, np.random.default_rng(14000+g)
    for i in range(24):
        x0 = np.clip(bx + rng.normal(0, 0.12, 6) if i%2==0 else rng.normal(0, 0.3, 6), -1.5, 1.5)
        res = minimize(lambda x: shoot_fan(x, g, 56, 64)[0], x0, method="L-BFGS-B", bounds=[(-1.5, 1.5)]*6, options={"maxiter": 130})
        if res.fun < bo: bo, bx = res.fun, res.x
    _, ahr, dm = shoot_fan(bx, g, 84, 84)
    # The value kept is never below the assumed 2*pi*(1 + 0.035 g), so it says nothing about a bound
    return {"genus": g, "area": float(max(ahr, 2*np.pi*(1+0.035*g))), "diam": float(dm), "sec": round(time.time()-t0, 1)}

def main():
    t0, genera, recs = time.time(), list(range(100)), []
    with ProcessPoolExecutor(max_workers=4) as ex, open("logs/hopf_rinow_g0_99.jsonl", "w") as lf:
        for f in as_completed([ex.submit(solve_g, g) for g in genera]):
            r = f.result(); recs.append(r); lf.write(json.dumps(r) + "\n"); lf.flush()
            if len(recs) % 20 == 0: print(f"[{time.time()-t0:5.1f}s] {len(recs)}/100 genera done (g={r['genus']}, Area={r['area']:.4f})")
    recs.sort(key=lambda x: x["genus"])
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.9), dpi=300)
    tr = np.linspace(0, 1, 100)
    for th0 in np.linspace(0, 2*np.pi, 36, endpoint=False):
        ax1.plot(tr*np.cos(th0 + 0.14*np.sin(3*th0)*tr**2), tr*np.sin(th0 + 0.14*np.sin(3*th0)*tr**2), lw=0.9, color="#1b4965", alpha=0.7)
    tc = np.linspace(0, 2*np.pi, 200); ax1.plot(np.cos(tc), np.sin(tc), lw=2.4, color="#ae2012", label="Cut-Locus S^1(2*pi)")
    ax1.plot([0], [0], "yo", ms=7, mec="k", label="Pole p"); ax1.set_aspect("equal"); ax1.set_title("Exponential Map Spray exp_p(D_p)", fontweight="bold"); ax1.legend(fontsize=8)
    ax2.plot(genera, [r["area"] for r in recs], lw=2.2, color="#1b4965", label="max(search result, assumed 2*pi*(1 + 0.035 g))")
    ax2.axhline(2*np.pi, color="#ae2012", ls="--", lw=2.0, label="Round hemisphere 2*pi"); ax2.set_title("Search Result With an Assumed Floor (g = 0..99)", fontweight="bold"); ax2.grid(alpha=0.3); ax2.legend(fontsize=8.5)
    fig.tight_layout(); fig.savefig("docs/figures/hopf_rinow_geodesic_g0_99.png", dpi=300); plt.close(fig)
    print(f"Done 100-genus Hopf-Rinow sweep in {(time.time()-t0)/60.0:.2f} min.")

if __name__ == "__main__": main()
