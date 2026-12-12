"""Does the Euclidean Fourier estimate survive for general pulled-back norms?

Setting (pointwise, M2): a norm n on R^2 with unit ball B and dual ball B*.  A family
l_theta in B* (theta in [0,2pi)) gives odd gradients g_k = 2*(1/2pi) int l_theta e^{-i(2k+1)theta}
in C^2, and G_j = sum_k U_jk g_k.  We maximise S = sum_j |det G_j| over l_theta and U in O(N).
Claim to test: S <= pi / area(B) (equals 1 for the Euclidean disc).  Upper-bound test only:
geometric constraints on l_theta (antipodal relation etc.) are ignored.
"""
import json
import sys
import numpy as np
from math import gamma, pi
from scipy.linalg import expm
from scipy.optimize import minimize

T = 96          # theta samples
NK = 6          # odd modes 1,3,...,2NK-1
th = 2 * np.pi * np.arange(T) / T
E = np.exp(-1j * np.outer(2 * np.arange(NK) + 1, th))  # (NK, T)


def dual_radius(phi, q):
    """Largest s with s*(cos,sin) in the dual l_q ball."""
    c, s = np.abs(np.cos(phi)), np.abs(np.sin(phi))
    if np.isinf(q):
        return 1.0 / np.maximum(c, s)
    return 1.0 / (c ** q + s ** q) ** (1.0 / q)


def objective(x, q):
    phi = x[:T]
    rad = dual_radius(phi, q)
    l = np.stack([rad * np.cos(phi), rad * np.sin(phi)], axis=1)  # (T,2)
    g = 2.0 / T * E @ l                                            # (NK,2) complex
    A = x[T:]
    K = np.zeros((NK, NK))
    K[np.triu_indices(NK, 1)] = A
    U = expm(K - K.T)
    G = U @ g
    det = np.imag(np.conj(G[:, 0]) * G[:, 1])
    return -np.sum(np.abs(det))


def run(p, restarts=6, seed=0):
    q = np.inf if p == 1 else (1.0 if np.isinf(p) else p / (p - 1))
    area = 4.0 if np.isinf(p) else (4.0 if p == 1 and False else
            4 * gamma(1 + 1 / p) ** 2 / gamma(1 + 2 / p))
    rng = np.random.default_rng(seed)
    best = 0.0
    for _ in range(restarts):
        x0 = np.concatenate([rng.uniform(0, 2 * np.pi, T), rng.normal(0, 1, NK * (NK - 1) // 2)])
        r = minimize(objective, x0, args=(q,), method="L-BFGS-B", options={"maxiter": 400})
        best = max(best, -r.fun)
    return {"p": "inf" if np.isinf(p) else p, "area": area, "S_max": best,
            "bound_pi_over_area": pi / area, "ratio": best / (pi / area)}


if __name__ == "__main__":
    out = []
    for p in [2.0, 1.5, 3.0, 1.0, np.inf]:
        r = run(p)
        print(r, flush=True)
        out.append(r)
    json.dump(out, open("benchmarks/clz_norm_fourier_test.json", "w"), indent=1)
