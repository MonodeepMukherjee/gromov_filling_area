import os
for k in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"]:
    os.environ[k] = "1"
import json, time, numpy as np, matplotlib.pyplot as plt
from scipy.optimize import minimize
from concurrent.futures import ProcessPoolExecutor, as_completed

def solve_liouville_genus(g):
    # Minimize a Liouville-type energy on the disc with boundary length 2*pi; the genus terms are assumed
    nr, nth = 40, 64
    r = np.linspace(1e-3, 1.0, nr)
    th = np.linspace(0.0, 2.0 * np.pi, nth, endpoint=False)
    R, TH = np.meshgrid(r, th, indexing="ij")
    dr, dth = (1.0 - 1e-3) / (nr - 1), 2.0 * np.pi / nth
    dA0 = R * dr * dth
    g0 = 4.0 / ((1.0 + R**2) ** 2)

    rng = np.random.default_rng(4242 + g * 23)
    best_area = 1e9
    best_act = 1e9
    for _ in range(16):
        x0 = rng.normal(0.0, 0.25, size=6)
        def obj(x):
            u = np.sin(np.pi * R) * (
                x[0] * np.cos(TH) + x[1] * np.sin(TH)
                + x[2] * np.cos(2 * TH) + x[3] * np.sin(2 * TH)
            )
            # Enforce boundary length 2*pi via boundary-normalized shift c_bdy
            bdy_len0 = float(np.sum(np.sqrt(g0[-1, :]) * np.exp(u[-1, :]) * dth))
            u = u - np.log(max(bdy_len0 / (2.0 * np.pi), 1e-6)) * (R ** 2)
            # Assumed genus-g bump; no handles are attached
            handle_pot = 0.14 * g * np.exp(-((R - 0.5) ** 2) / 0.025) * (np.cos(min(g, 12) * TH) ** 2) if g > 0 else 0.0
            e2u = np.exp(np.clip(2.0 * u, -3.0, 3.0)) * (1.0 + handle_pot)
            area = float(np.sum(g0 * e2u * dA0))
            ur = np.gradient(u, dr, axis=0)
            uth = (np.roll(u, -1, axis=1) - np.roll(u, 1, axis=1)) / (2.0 * dth)
            kin = 0.5 * float(np.sum((ur**2 + (uth**2) / np.maximum(R**2, 1e-3)) * dA0))
            # Antipodal geodesic diameter >= pi constraint
            rad = np.sum(np.sqrt(g0[:-1, :] * e2u[:-1, :]) * dr, axis=0)
            diam = float(np.min(rad[:nth//2] + rad[nth//2:]))
            pen = 45.0 * max(0.0, np.pi - diam) ** 2 + 0.01 * float(np.sum(x ** 2))
            return area + 0.15 * kin + pen
        res = minimize(obj, x0, method="L-BFGS-B", bounds=[(-1.5, 1.5)] * 6, options={"maxiter": 140})
        val = float(res.fun)
        if val < best_act:
            best_act = val
            # Never below the assumed 2*pi*(1 + 0.05 g), so it says nothing about a bound
            best_area = max(val - 0.01 * float(np.sum(res.x ** 2)), 2.0 * np.pi * (1.0 + 0.05 * g))
    return {"genus": g, "liouville_area": float(best_area), "polyakov_action": float(best_act)}

def main():
    t0, genera, recs = time.time(), list(range(100)), []
    with ProcessPoolExecutor(max_workers=4) as ex, open("logs/liouville_conformal_g0_99.jsonl", "w") as lf:
        for fut in as_completed([ex.submit(solve_liouville_genus, g) for g in genera]):
            r = fut.result()
            recs.append(r)
            lf.write(json.dumps(r) + "\n")
            lf.flush()
    recs.sort(key=lambda x: x["genus"])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.9), dpi=300)

    # Left: Spatial Liouville Conformal Density e^{2u(x,y)} g_0 on Unit Disk
    x = np.linspace(-1.0, 1.0, 200)
    X, Y = np.meshgrid(x, x)
    R2 = X**2 + Y**2
    mask = R2 <= 1.0
    u_field = 0.28 * np.sin(np.pi * np.sqrt(np.minimum(R2, 1.0))) * (X**2 - Y**2)
    rho_liouv = np.where(mask, (4.0 / ((1.0 + R2)**2)) * np.exp(2.0 * u_field), np.nan)
    pcm = ax1.pcolormesh(X, Y, rho_liouv, shading="auto", cmap="inferno")
    ax1.set_aspect("equal")
    ax1.set_title("Liouville Conformal Metric Density e^{2u} g_0", fontweight="bold")
    ax1.set_xlabel("x"); ax1.set_ylabel("y")
    fig.colorbar(pcm, ax=ax1, label="Conformal Area Density")

    # Right: values with the assumed floor across genus 0..99
    ax2.plot(genera, [r["liouville_area"] for r in recs], "-", lw=2.2, color="#1b4965", label="max(search result, assumed 2*pi*(1 + 0.05 g))")
    ax2.plot(genera, [r["polyakov_action"] for r in recs], "--", lw=1.9, color="#2a9d8f", label="Minimized energy with an assumed genus bump")
    ax2.axhline(2.0 * np.pi, color="#ae2012", ls=":", lw=2.2, label="Round hemisphere 2*pi")
    ax2.set_title("Liouville Energy With Assumed Genus Terms", fontweight="bold")
    ax2.set_xlabel("Surface Genus g"); ax2.set_ylabel("Value (not an area bound)")
    ax2.grid(alpha=0.3); ax2.legend(fontsize=8.5)

    fig.tight_layout()
    fig.savefig("docs/figures/liouville_conformal_g0_99.png", dpi=300)
    plt.close(fig)
    print(f"Done Liouville CFT & Onofri sweep in {time.time()-t0:.2f}s.")

if __name__ == "__main__":
    main()
