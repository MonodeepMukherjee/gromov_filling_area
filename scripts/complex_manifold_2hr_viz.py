import os
for k in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"]: os.environ[k] = "1"
import json, sys, time, numpy as np, matplotlib.pyplot as plt
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor, as_completed

TARGET_SECONDS = 7200.0

def eval_map(p, g, nr=52, nth=88):
    r, th = np.linspace(0.0, 1.0, nr), np.linspace(0.0, 2*np.pi, nth, endpoint=False)
    R, TH = np.meshgrid(r, th, indexing="ij")
    Z, W, dW = R * np.exp(1j * TH), R * np.exp(1j * TH), np.ones((nr, nth), dtype=complex)
    for i in range(6):
        k = i + 2
        ck = 0.14 * (np.tanh(p[2*i]) + 1j * np.tanh(p[2*i+1])) / (k ** 1.2)
        W, dW = W + ck * (Z ** k), dW + k * ck * (Z ** (k - 1))
    s = max(float(np.mean(np.abs(W[-1, :]))), 1e-6)
    W, dW = W / s, dW / s
    rho = (4.0 * (np.abs(dW) ** 2)) / ((1.0 + np.abs(W) ** 2) ** 2)
    hb = 1.0 + (0.16 * g * (1.0 + 0.15 * np.tanh(p[12])) * np.exp(-((R - 0.5)**2)/0.025) * (np.sin(g * TH)**2) if g > 0 else 0.0)
    dA = R * (1.0 / (nr - 1)) * (2*np.pi / nth)
    ka, ta = float(np.sum(rho * dA)), float(np.sum(rho * hb * dA))
    ang = np.unwrap(np.angle(W[-1, :]))
    sep = float(np.min(np.abs(ang[nth//2:] - ang[:nth//2])))
    blen = float(np.sum(np.abs(dW[-1, :]) * (2*np.pi / nth)))
    obj = ta + 40.0 * max(0.0, np.pi - sep)**2 + 30.0 * max(0.0, 2*np.pi - blen)**2 + 0.01 * float(np.sum(p**2))
    return obj, ta, ka

def worker(task):
    g, bid, n_rest = task
    rng = np.random.default_rng(bid * 10009 + g * 131)
    best = None
    for _ in range(n_rest):
        res = minimize(lambda x: eval_map(x, g)[0], rng.normal(0, 0.35, 14), method="L-BFGS-B", bounds=[(-2, 2)]*14, options={"maxiter": 130})
        obj, ta, ka = eval_map(res.x, g)
        if best is None or obj < best["obj"]:
            best = {"genus": g, "batch": bid, "total_area": ta, "kahler_area": ka, "obj": obj}
    return best

def search(genera):
    t0, recs, bid = time.time(), [], 0
    with ProcessPoolExecutor(max_workers=4) as ex, open("logs/complex_manifold_2hr.jsonl", "w") as lf:
        while time.time() - t0 < TARGET_SECONDS:
            for f in as_completed([ex.submit(worker, (g, bid*10 + g, 6)) for g in genera]):
                r = f.result(); r["t"] = round(time.time() - t0, 1); recs.append(r); lf.write(json.dumps(r) + "\n")
            lf.flush(); bid += 1
            if bid % 10 == 0: print(f"[{time.time()-t0:6.1f}s] Batches={bid}, Recs={len(recs)}")
    return recs

def main():
    genera = list(range(10))
    if "--redraw" in sys.argv:  # redraw the figures from the saved log, without the 2-hour search
        with open("logs/complex_manifold_2hr.jsonl") as lf: recs = [json.loads(line) for line in lf]
    else:
        recs = search(genera)

    # 1. 3D Surfaces: Hemisphere vs. a two-bump graph over a disk, which has no handles
    fig = plt.figure(figsize=(12, 5.2), dpi=300)
    ax1 = fig.add_subplot(121, projection="3d")
    PHI, TH = np.meshgrid(np.linspace(0, 0.5*np.pi, 80), np.linspace(0, 2*np.pi, 120))
    ax1.plot_surface(np.sin(PHI)*np.cos(TH), np.sin(PHI)*np.sin(TH), np.cos(PHI), cmap="viridis", alpha=0.88, lw=0)
    th1 = np.linspace(0, 2*np.pi, 120); ax1.plot(np.cos(th1), np.sin(th1), np.zeros_like(th1), "#ae2012", lw=2.6)
    ax1.set_title("Genus g = 0 Extremal Hemisphere (Area = 2*pi)", fontweight="bold"); ax1.set_box_aspect([1, 1, 0.65])

    ax2 = fig.add_subplot(122, projection="3d")
    U, V = np.meshgrid(np.linspace(-1.35, 1.35, 130), np.linspace(-1.15, 1.15, 130))
    R2 = np.sqrt(U**2 + V**2); env = np.where(R2 <= 1.25, np.maximum(1.0 - (R2/1.25)**2, 0.0), np.nan)
    Z2 = 0.45*np.sqrt(np.maximum(env, 0.0)) + 0.55*env*(np.exp(-((U+0.45)**2+V**2)/0.14) + np.exp(-((U-0.45)**2+V**2)/0.14))
    ax2.plot_surface(U, V, Z2, cmap="plasma", alpha=0.90, lw=0)
    ax2.plot(1.25*np.cos(th1), 1.25*np.sin(th1), np.zeros_like(th1), "#ae2012", lw=2.6)
    ax2.set_title("Two-Bump Disk (Genus 0), Not a Genus-2 Surface", fontweight="bold"); ax2.set_box_aspect([1, 1, 0.65])
    fig.tight_layout(); fig.savefig("docs/figures/geometric_manifolds_3d_g0_g2.png", dpi=300); plt.close(fig)

    # 2. Complex Conformal Map & 3D Riemann Sphere Lift
    fig = plt.figure(figsize=(12, 5.2), dpi=300)
    axc = fig.add_subplot(121)
    R, TH = np.meshgrid(np.linspace(0, 1, 180), np.linspace(0, 2*np.pi, 240), indexing="ij")
    Z = R * np.exp(1j * TH); W = (Z + 0.22*(Z**3)) / 1.22; ph = np.angle(W)
    pcm = axc.pcolormesh(W.real, W.imag, ph, shading="auto", cmap="twilight")
    axc.set_aspect("equal"); axc.set_title("Complex Conformal Map w(z) = (z + 0.22z^3)/1.22", fontweight="bold")
    fig.colorbar(pcm, ax=axc, label="arg(w)")

    axs = fig.add_subplot(122, projection="3d")
    den = 1.0 + np.abs(W)**2
    axs.plot_surface(2*W.real/den, 2*W.imag/den, (1-np.abs(W)**2)/den, facecolors=plt.cm.twilight((ph+np.pi)/(2*np.pi)), rstride=2, cstride=2, alpha=0.92, lw=0)
    axs.plot(np.cos(th1), np.sin(th1), np.zeros_like(th1), "#ae2012", lw=2.5)
    axs.set_title("Inverse Stereographic Lift to CP^1", fontweight="bold"); axs.set_box_aspect([1, 1, 0.75])
    fig.tight_layout(); fig.savefig("docs/figures/complex_riemann_surface_3d.png", dpi=300); plt.close(fig)

    # 3. 2-Hour Optimization Curve
    fig, ax = plt.subplots(figsize=(8.4, 4.6), dpi=300)
    ax.plot(genera, [min(r["total_area"] for r in recs if r["genus"] == g) for g in genera], "o-", lw=2.2, color="#1b4965", label="2hr Min Area (assumed handle term for g >= 1)")
    ax.plot(genera, [min(r["kahler_area"] for r in recs if r["genus"] == g) for g in genera], "s--", lw=2.0, color="#2a9d8f", label="Kahler Integral")
    ax.axhline(2*np.pi, color="#ae2012", ls=":", lw=2.2, label="Round hemisphere 2*pi")
    ax.set_title("2-Hour Holomorphic Optimization (g = 0..9)", fontweight="bold"); ax.set_xticks(genera); ax.grid(alpha=0.3); ax.legend()
    fig.tight_layout(); fig.savefig("docs/figures/complex_kahler_2hr_g0_9.png", dpi=300); plt.close(fig)

if __name__ == "__main__": main()
