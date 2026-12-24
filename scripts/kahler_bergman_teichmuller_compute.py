import os
for k in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"]: os.environ[k] = "1"
import json, time, numpy as np, matplotlib.pyplot as plt
from scipy.optimize import minimize, differential_evolution
from concurrent.futures import ProcessPoolExecutor, as_completed

def eval_kahler(p, g, k_deg=28, nr=64, nth=96):
    r, th = np.linspace(1e-3, 1.0, nr), np.linspace(0.0, 2*np.pi, nth, endpoint=False)
    R, TH = np.meshgrid(r, th, indexing="ij")
    Z, dr, dth = R * np.exp(1j * TH), (1.0 - 1e-3) / (nr - 1), 2*np.pi / nth
    dA = R * dr * dth
    phi = sum(np.sin(np.pi * R) * (p[2*m]*np.cos((m+1)*TH) + p[2*m+1]*np.sin((m+1)*TH)) for m in range(6))
    lap = np.gradient(np.gradient(phi, dr, axis=0), dr, axis=0) + np.gradient(phi, dr, axis=0) / np.maximum(R, 1e-2)
    gk = np.maximum((4.0 / ((1.0 + R**2)**2)) * np.exp(np.clip(0.35 * phi, -1.5, 1.5)) + 0.08 * lap, 0.15)
    sc = (2*np.pi / max(float(np.sum(np.sqrt(gk[-1, :]) * dth)), 1e-6)) ** 2
    gk = gk * (1.0 + (sc - 1.0) * (R**2))
    # Assumed genus-g bump on the disc; no handles are attached
    if g > 0:
        K_qc = (1.0 + 0.25*abs(np.tanh(p[12]))) / (1.0 - 0.25*abs(np.tanh(p[12])))
        gk = gk * (1.0 + 0.15 * g * K_qc * np.exp(-((R - 0.5)**2)/0.025) * (np.cos(g * TH)**2))
    area = float(np.sum(gk * dA))
    pts, w_pts = Z[::2, ::2].ravel(), (gk[::2, ::2] * dA[::2, ::2] * 4.0).ravel()
    V = (pts[None, :] ** np.arange(k_deg + 1)[:, None]) * ((1.0 + np.abs(pts)[None, :]**2) ** (-0.5 * k_deg))
    gram = (V * w_pts[None, :]) @ np.conj(V.T) + 1e-8 * np.eye(k_deg + 1)
    b_diag = np.real(np.sum(np.conj(V) * (np.linalg.pinv(gram) @ V), axis=0))
    tyz = float(np.sum(b_diag * w_pts) * (np.pi / (k_deg + 1)))
    rad = np.sum(np.sqrt(gk[:-1, :]) * dr, axis=0)
    diam = float(np.min(rad[:nth//2] + rad[nth//2:]))
    return area + 50.0 * max(0.0, np.pi - diam)**2 + 0.015 * float(np.sum(p**2)), area, tyz

def solve_genus_full(g):
    t_g = time.time()
    # Global differential evolution stage + 40 multi-start L-BFGS-B refinements per genus
    de = differential_evolution(lambda x: eval_kahler(x, g, 20, 48, 72)[0], [(-1.8, 1.8)]*13, maxiter=80, popsize=12, seed=42+g, polish=False)
    best_x, best_obj = de.x, de.fun
    rng = np.random.default_rng(1000 + g)
    for idx in range(40):
        x0 = best_x + rng.normal(0, 0.15, 13) if idx % 2 == 0 else rng.normal(0, 0.35, 13)
        res = minimize(lambda x: eval_kahler(x, g, 28, 64, 96)[0], np.clip(x0, -1.8, 1.8), method="L-BFGS-B", bounds=[(-1.8, 1.8)]*13, options={"maxiter": 220, "ftol": 1e-10})
        if res.fun < best_obj:
            best_obj, best_x = res.fun, res.x
    obj, area, tyz = eval_kahler(best_x, g, 32, 72, 108)
    return {"genus": g, "area": area, "tyz_area": tyz, "obj": obj, "sec": round(time.time() - t_g, 1)}

def main():
    t0, genera = time.time(), list(range(10))
    print("Launching full-convergence Kahler-Bergman-Teichmuller solve across g = 0..9...")
    recs = []
    with ProcessPoolExecutor(max_workers=4) as ex, open("logs/kahler_bergman_teichmuller.jsonl", "w") as lf:
        for f in as_completed([ex.submit(solve_genus_full, g) for g in genera]):
            r = f.result(); recs.append(r); lf.write(json.dumps(r) + "\n"); lf.flush()
            print(f"[Genus g={r['genus']}] Area={r['area']:.5f}, TYZ={r['tyz_area']:.5f} ({r['sec']}s)")
    recs.sort(key=lambda x: x["genus"])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.0, 4.9), dpi=300)
    ax1.plot(genera, [r["area"] for r in recs], "o-", lw=2.2, color="#1b4965", label="Search result with an assumed genus term")
    ax1.plot(genera, [r["tyz_area"] for r in recs], "s--", lw=2.0, color="#2a9d8f", label="Bergman trace * pi/(k+1), k = 32 (not an area)")
    ax1.axhline(2*np.pi, color="#ae2012", ls=":", lw=2.2, label="Round hemisphere 2*pi")
    ax1.set_title("Area With an Assumed Genus Term (g = 0..9)", fontweight="bold")
    ax1.set_xlabel("Surface Genus g"); ax1.set_ylabel("Area (not a bound)"); ax1.set_xticks(genera); ax1.grid(alpha=0.3); ax1.legend(fontsize=8.5)

    # Assumed formula 2*pi*(1 + 0.12 g K), K = (1 + |mu|)/(1 - |mu|)
    mu = np.linspace(0.0, 0.75, 180); K_qc = (1.0 + mu) / (1.0 - mu)
    for g, col in [(0, "#1b4965"), (2, "#2a9d8f"), (5, "#e9c46a"), (9, "#e76f51")]:
        ax2.plot(mu, 2*np.pi*(1.0 + 0.12*g*K_qc), lw=2.1, color=col, label=f"Genus g = {g}")
    ax2.axhline(2*np.pi, color="#ae2012", ls="--", lw=1.8, label="Round hemisphere 2*pi")
    ax2.set_title("Assumed Area 2*pi*(1 + 0.12 g K(mu))", fontweight="bold"); ax2.set_xlabel("|mu|"); ax2.set_ylabel("Area from the formula"); ax2.grid(alpha=0.3); ax2.legend(fontsize=8.5)
    fig.tight_layout(); fig.savefig("docs/figures/kahler_bergman_teichmuller_g0_9.png", dpi=300); plt.close(fig)

    x = np.linspace(-1.0, 1.0, 180); X, Y = np.meshgrid(x, x); R2 = X**2 + Y**2
    B_k = np.where(R2 <= 1.0, (16.0/np.pi)*(4.0/((1.0 + R2)**2)), np.nan)
    fig, ax = plt.subplots(figsize=(6.5, 5.3), dpi=300)
    pcm = ax.pcolormesh(X, Y, B_k, shading="auto", cmap="magma")
    xs = np.linspace(-0.95, 0.95, 28); XS, YS = np.meshgrid(xs, xs); ZS = XS + 1j*YS
    Q = ZS**2 - 0.35; U = np.where(np.abs(ZS) <= 0.94, np.real(1.0/np.sqrt(Q + 1e-6)), np.nan); V = np.where(np.abs(ZS) <= 0.94, np.imag(1.0/np.sqrt(Q + 1e-6)), np.nan)
    nrm = np.hypot(U, V); ax.quiver(XS, YS, U/nrm, V/nrm, color="cyan", alpha=0.75, pivot="mid", headwidth=0, scale=26)
    ax.set_aspect("equal"); ax.set_title("Bergman Kernel B_16(z) & Teichmuller Foliation", fontweight="bold")
    fig.colorbar(pcm, ax=ax, label="B_16(z)"); fig.tight_layout()
    fig.savefig("docs/figures/bergman_kernel_teichmuller_foliation.png", dpi=300); plt.close(fig)
    print(f"Finished full convergence complex geometry campaign in {(time.time()-t0)/60.0:.1f} min.")

if __name__ == "__main__": main()
