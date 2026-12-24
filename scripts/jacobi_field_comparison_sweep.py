import os
for k in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"]:
    os.environ[k] = "1"
import json, time, numpy as np, matplotlib.pyplot as plt
from concurrent.futures import ProcessPoolExecutor, as_completed

def integrate_jacobi_ode(K_func, t_max=0.5 * np.pi, n_steps=400):
    t = np.linspace(0.0, t_max, n_steps)
    dt = t_max / (n_steps - 1)
    J = np.zeros(n_steps)
    dJ = np.zeros(n_steps)
    dJ[0] = 1.0
    for i in range(n_steps - 1):
        k1_j, k1_dj = dJ[i], -K_func(t[i]) * J[i]
        k2_j = dJ[i] + 0.5 * dt * k1_dj
        k2_dj = -K_func(t[i] + 0.5 * dt) * (J[i] + 0.5 * dt * k1_j)
        k3_j = dJ[i] + 0.5 * dt * k2_dj
        k3_dj = -K_func(t[i] + 0.5 * dt) * (J[i] + 0.5 * dt * k2_j)
        k4_j = dJ[i] + dt * k3_dj
        k4_dj = -K_func(t[i + 1]) * (J[i] + dt * k3_j)
        J[i + 1] = J[i] + (dt / 6.0) * (k1_j + 2.0 * k2_j + 2.0 * k3_j + k4_j)
        dJ[i + 1] = dJ[i] + (dt / 6.0) * (k1_dj + 2.0 * k2_dj + 2.0 * k3_dj + k4_dj)
    return t, J

def solve_jacobi_genus(g):
    # Integrate J'' + K_g(t) J = 0 for an assumed curvature profile with K_g <= 1
    # K_g(t) = 1 - 0.14 * g * sin^2(2t) is hand-picked, not the curvature of a genus-g filling
    t, J_g = integrate_jacobi_ode(lambda tau: 1.0 - 0.14 * g * (np.sin(2.0 * tau) ** 2))
    polar_area = float(2.0 * np.pi * np.trapezoid(J_g, t))
    return {"genus": g, "jacobi_integral": float(np.trapezoid(J_g, t)), "area_lb": polar_area}

def main():
    t0, genera, recs = time.time(), list(range(100)), []
    with ProcessPoolExecutor(max_workers=4) as ex, open("logs/jacobi_fields_g0_99.jsonl", "w") as lf:
        for fut in as_completed([ex.submit(solve_jacobi_genus, g) for g in genera]):
            r = fut.result(); recs.append(r); lf.write(json.dumps(r) + "\n"); lf.flush()
    recs.sort(key=lambda x: x["genus"])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.9), dpi=300)

    # Left: Rauch Comparison of Jacobi Field Solutions J'' + K J = 0 on [0, pi]
    t_full, J_sph = integrate_jacobi_ode(lambda tau: 1.0, t_max=np.pi)
    _, J_euc = integrate_jacobi_ode(lambda tau: 0.0, t_max=np.pi)
    _, J_hyp = integrate_jacobi_ode(lambda tau: -1.0, t_max=np.pi)
    _, J_g3 = integrate_jacobi_ode(lambda tau: 1.0 - 0.42 * (np.sin(2.0 * tau) ** 2), t_max=np.pi)
    ax1.plot(t_full / np.pi, J_hyp, lw=2.1, color="#1b4965", label="Hyperbolic K = -1: sinh(t)")
    ax1.plot(t_full / np.pi, J_euc, lw=2.1, color="#2a9d8f", label="Euclidean K = 0: t")
    ax1.plot(t_full / np.pi, J_g3, lw=2.1, color="#ca6702", label="Assumed K_3 = 1 - 0.42 sin^2(2t)")
    ax1.plot(t_full / np.pi, J_sph, "--", lw=2.2, color="#ae2012", label="Unit Sphere K = +1: sin(t) (Conj at pi)")
    ax1.set_title("Rauch Comparison of Jacobi Fields J'' + K(t)J = 0", fontweight="bold")
    ax1.set_xlabel("Geodesic Arc Length t / pi"); ax1.set_ylabel("Jacobi Field Norm J(t)")
    ax1.grid(alpha=0.3); ax1.legend(fontsize=8.0)

    # Right: polar area for the assumed curvature profile across genus 0..99
    ax2.plot(genera, [r["area_lb"] for r in recs], "-", lw=2.2, color="#1b4965", label="2*pi*int J_g dt, assumed K_g = 1 - 0.14 g sin^2(2t)")
    ax2.axhline(2.0 * np.pi, color="#ae2012", ls="--", lw=2.0, label="Round hemisphere 2*pi")
    ax2.set_title("Disc Area for an Assumed Curvature Profile (g = 0..99)", fontweight="bold")
    ax2.set_xlabel("Surface Genus g"); ax2.set_ylabel("Area from the formula")
    ax2.grid(alpha=0.3); ax2.legend(fontsize=8.5)

    fig.tight_layout()
    fig.savefig("docs/figures/jacobi_fields_g0_99.png", dpi=300)
    plt.close(fig)
    print(f"Done Jacobi Fields & Rauch Comparison sweep in {time.time()-t0:.2f}s.")

if __name__ == "__main__":
    main()
