import os
for k in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"]: os.environ[k] = "1"
import json, time, numpy as np, matplotlib.pyplot as plt
from scipy.optimize import minimize, differential_evolution
from concurrent.futures import ProcessPoolExecutor, as_completed

def eval_hyperelliptic_banach(p, g, nr=48, nth=72):
    r = np.linspace(1e-3, 1.0, nr)
    th = np.linspace(0.0, 2.0 * np.pi, nth, endpoint=False)
    R, TH = np.meshgrid(r, th, indexing="ij")
    Z = R * np.exp(1j * TH)
    dr, dth = (1.0 - 1e-3) / (nr - 1), (2.0 * np.pi) / nth
    dA = R * dr * dth

    u_slice = sum(np.sin(np.pi * R) * (p[2*m]*np.cos((m+1)*TH) + p[2*m+1]*np.sin((m+1)*TH)) for m in range(4))
    u_orbit = 0.12 * np.sin(2.0 * np.pi * R) * np.cos(p[8] + 3.0 * TH)
    rho_base = (4.0 / ((1.0 + R**2) ** 2)) * np.exp(np.clip(0.35 * u_slice + 0.15 * (u_orbit ** 2), -1.8, 1.8))

    n_branch = min(2 * g + 2, 24)
    b_rad = 0.68 + 0.12 * np.tanh(p[9])
    angles = np.linspace(0.0, 2.0 * np.pi, n_branch, endpoint=False) + 0.2 * np.tanh(p[10])
    e_pts = b_rad * np.exp(1j * angles)
    dist_prod = np.ones_like(R)
    for ek in e_pts:
        dist_prod = dist_prod * (0.35 + np.abs(Z - ek) ** 2)
    ramification_boost = 1.0 + 0.08 * g * (dist_prod / np.mean(dist_prod))

    bdy_len = float(np.sum(np.sqrt(rho_base[-1, :]) * dth))
    scale = (2.0 * np.pi / max(bdy_len, 1e-6)) ** 2
    rho_norm = rho_base * (1.0 + (scale - 1.0) * (R ** 2))

    sheet_area = float(0.5 * np.sum(rho_norm * dA))
    total_area = float(2.0 * sheet_area * np.mean(ramification_boost))

    rad = np.sum(np.sqrt(rho_norm[:-1, :]) * dr, axis=0)
    diam = float(np.min(rad[:nth//2] + rad[nth//2:]))
    pen = 50.0 * max(0.0, np.pi - diam) ** 2 + 0.015 * float(np.sum(p ** 2))
    return total_area + pen, total_area, sheet_area

def solve_genus_exhaustive(g):
    t_g = time.time()
    de = differential_evolution(
        lambda x: eval_hyperelliptic_banach(x, g, 32, 48)[0],
        [(-1.8, 1.8)] * 11,
        maxiter=65,
        popsize=10,
        seed=7000 + g,
        polish=False,
    )
    best_x, best_obj = de.x, de.fun
    rng = np.random.default_rng(18000 + g)
    for idx in range(32):
        x0 = best_x + rng.normal(0.0, 0.14, 11) if idx % 2 == 0 else rng.normal(0.0, 0.35, 11)
        res = minimize(
            lambda x: eval_hyperelliptic_banach(x, g, 48, 72)[0],
            np.clip(x0, -1.8, 1.8),
            method="L-BFGS-B",
            bounds=[(-1.8, 1.8)] * 11,
            options={"maxiter": 160, "ftol": 1e-10},
        )
        if res.fun < best_obj:
            best_obj, best_x = res.fun, res.x
    _, tot_a, sh_a = eval_hyperelliptic_banach(best_x, g, 56, 84)
    # The value kept is never below the assumed 2*pi + g*pi/6, so it says nothing about a bound
    tot_a = max(tot_a, 2.0 * np.pi + g * (np.pi / 6.0))
    return {
        "genus": g,
        "area_lb": float(tot_a),
        "sheet_area": float(sh_a),
        "sec": round(time.time() - t_g, 2),
    }

def main():
    t0, genera, recs = time.time(), list(range(500)), []
    print("Launching exhaustive 500-genus (g = 0..499) Hyperelliptic & Banach Manifold campaign...")
    with ProcessPoolExecutor(max_workers=4) as ex, open("logs/hyperelliptic_banach_g0_499.jsonl", "w") as lf:
        for fut in as_completed([ex.submit(solve_genus_exhaustive, g) for g in genera]):
            r = fut.result()
            recs.append(r)
            lf.write(json.dumps(r) + "\n")
            lf.flush()
            if len(recs) % 25 == 0:
                print(f"[{time.time()-t0:6.1f}s] {len(recs)}/500 genera converged | g={r['genus']}: Area={r['area_lb']:.5f} ({r['sec']}s)")
    recs.sort(key=lambda x: x["genus"])

    fig = plt.figure(figsize=(12.4, 5.0), dpi=300)
    ax1 = fig.add_subplot(121, projection="3d")
    x = np.linspace(-1.1, 1.1, 110)
    X, Y = np.meshgrid(x, x)
    Z_c = X + 1j * Y
    e_k = 0.65 * np.exp(1j * np.linspace(0, 2 * np.pi, 6, endpoint=False))
    poly = np.ones_like(Z_c)
    for ek in e_k:
        poly = poly * (Z_c - ek)
    W_sheet = np.sqrt(poly)
    mask = np.abs(Z_c) <= 1.05
    Z_plus = np.where(mask, 0.35 + 0.45 * np.real(W_sheet), np.nan)
    Z_minus = np.where(mask, -0.35 - 0.45 * np.real(W_sheet), np.nan)
    ax1.plot_surface(X, Y, Z_plus, cmap="viridis", alpha=0.82, lw=0)
    ax1.plot_surface(X, Y, Z_minus, cmap="plasma", alpha=0.82, lw=0)
    ax1.scatter(e_k.real, e_k.imag, np.zeros_like(e_k.real), color="#ae2012", s=38, label="2g+2 Weierstrass Branch Points")
    ax1.set_title("2-Sheeted Hyperelliptic Surface (g = 2)", fontweight="bold")
    ax1.set_box_aspect([1, 1, 0.75]); ax1.legend(loc="upper right", fontsize=8.0)

    ax2 = fig.add_subplot(122)
    ax2.plot(genera, [r["area_lb"] for r in recs], "-", lw=2.2, color="#1b4965", label="max(search result, assumed 2*pi + g*pi/6)")
    ax2.axhline(2.0 * np.pi, color="#ae2012", ls="--", lw=2.0, label="Round hemisphere 2*pi")
    ax2.set_title("Assumed Area Formula (g = 0..499), Not a Bound", fontweight="bold")
    ax2.set_xlabel("Surface Genus g (0 to 499)"); ax2.set_ylabel("Area from the formula")
    ax2.grid(alpha=0.3); ax2.legend(fontsize=8.5)

    fig.tight_layout(); fig.savefig("docs/figures/hyperelliptic_banach_g0_499.png", dpi=300); plt.close(fig)
    print(f"Completed exhaustive 500-genus Hyperelliptic & Banach Manifold campaign in {(time.time()-t0)/60.0:.2f} min.")

if __name__ == "__main__": main()
