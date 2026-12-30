"""Filling function of the rims of spherical caps: data for visualizations/cap_filling.

The cap of radius rho in the unit sphere has rim distances omega(t) = 2 arcsin(s sin(t/2)), s = sin rho.
F(rho) is the least area of an oriented surface, of any genus, whose rim points are at least that far apart.
For every 1-Lipschitz boundary function h (for omega), F(rho) >= E(h) = pi sum_n n h_n^2, where h_n are
the amplitudes of the Fourier modes of h.  h = arcsin(s cos t), the signed distance to a diameter, gives
the bound used here.  See visualizations/cap_filling/README.md for the proof.
"""
import json
import os

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

OUT = os.path.join(os.path.dirname(__file__), "..", "..", "results", "cap_filling")
HEMI = 6.0289                       # any genus, oriented: Petrie21Bound.filling_area_ge


def omega(s, t):
    return 2 * np.arcsin(np.clip(s * np.abs(np.sin(t / 2)), 0, 1))


def cap_area(rho):
    return 4 * np.pi * np.sin(rho / 2) ** 2


def modes(rho, N=1 << 18):
    t = 2 * np.pi * np.arange(N) / N
    return 2 * np.fft.rfft(np.arcsin(np.sin(rho) * np.cos(t))).real[:N // 8] / N


def energy(rho):
    a = modes(rho)
    return np.pi * np.sum(np.arange(len(a)) * a**2)


def lean(rho):
    s = np.sin(rho)
    return np.pi * (s + s**3 / 8) ** 2


def bounds(rho):
    """All lower bounds for F(rho), as areas."""
    return dict(cap=cap_area(rho), energy=energy(rho), lean=lean(rho),
                scaling=(2 * rho / np.pi) ** 2 * HEMI, gluing=cap_area(rho) - (2 * np.pi - HEMI))


def improve(rho, N=48, starts=6, seed=0):
    """Look for a better boundary function: ascent of the convex functional E by linear programmes.

    The programmes see N points only, and there the discrete energy can exceed the true one.  So each
    result is extended to a function that is 1-Lipschitz on the whole circle, and scored by its true
    energy.  Returns the best score, to be compared with energy(rho).
    """
    t = 2 * np.pi * np.arange(N) / N
    n = np.minimum(np.arange(N), N - np.arange(N))
    Q = np.real(np.fft.ifft(n[:, None] * np.fft.fft(np.eye(N), axis=0), axis=0)) * 2 * np.pi / N
    i, j = np.where(~np.eye(N, dtype=bool))
    k = np.arange(len(i))
    A = csr_matrix((np.r_[np.ones(len(i)), -np.ones(len(i))], (np.r_[k, k], np.r_[i, j])))
    b = omega(np.sin(rho), t[i] - t[j])
    E = lambda h: h @ Q @ h
    ref = np.arcsin(np.sin(rho) * np.cos(t))
    rng, best = np.random.default_rng(seed), 0
    x = 2 * np.pi * np.arange(1 << 14) / (1 << 14)
    for m in range(starts):
        h = ref + 1e-3 * rng.normal(size=N) if m == 0 else rng.normal(size=N)
        val = -1
        for _ in range(60):
            r = linprog(-Q @ h, A_ub=A, b_ub=b, bounds=[(-4, 4)] * N, method="highs")
            assert r.status == 0, r.message
            h, old, val = r.x, val, E(r.x)
            if val - old < 1e-10:
                break
        full = np.min(h[:, None] + omega(np.sin(rho), x[None, :] - t[:, None]), axis=0)
        a = np.abs(np.fft.rfft(full))[:1 << 12] * 2 / len(x)
        best = max(best, np.pi * np.sum(np.arange(len(a)) * a**2))
    return best


def main():
    os.makedirs(OUT, exist_ok=True)
    deg = np.r_[np.linspace(1, 89, 89), 90]
    rows = [dict(degrees=float(d), **{k: float(v) for k, v in bounds(np.radians(d)).items()}) for d in deg]
    for r in rows:
        r["best"] = max(r["energy"], r["scaling"], r["gluing"])
        r["share"] = r["best"] / r["cap"]
    worst = min(rows, key=lambda r: r["share"])
    search = []
    for d in (30, 60, 75, 90):
        ref, best = energy(np.radians(d)), improve(np.radians(d), N=96)
        search.append(dict(degrees=d, arcsin=ref, best_found=float(best), cap=cap_area(np.radians(d))))
        print(search[-1], "gain", best / ref - 1, flush=True)
    x = np.radians(3.0)
    out = dict(rows=rows, worst=worst, search=search,
               sixth_order=dict(computed=(cap_area(x) - energy(x)) / (np.pi * np.sin(x) ** 6), exact=1 / 96),
               hemisphere=dict(energy=energy(np.pi / 2), exact=14 * 1.2020569031595942 / np.pi))
    print({k: out[k] for k in ("worst", "sixth_order", "hemisphere")})
    json.dump(out, open(os.path.join(OUT, "caps.json"), "w"), indent=1)


if __name__ == "__main__":
    main()
