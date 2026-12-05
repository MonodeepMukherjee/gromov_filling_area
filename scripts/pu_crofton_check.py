r"""Numerical companion to GromovFillingArea/PuCrofton.lean.

The Lean module works in the gnomonic chart z in C of the open hemisphere (equivalently the
affine chart of RP^2). A conformal metric rho^2 g_round is a function rho(z) >= 0, and

    lineLength(rho; p, phi) = int rho(e^{i phi}(p + i tau)) * speed(p, tau) dtau,
    speed(p, tau)          = sqrt(1 + p^2) / (1 + p^2 + tau^2),
    conformalArea(rho)     = int rho(z)^2 * roundDensity(z) dz,
    roundDensity(z)        = (1 + |z|^2)^{-3/2},
    lineWeight(p)          = (1 + p^2)^{-3/2}.

This script checks, by quadrature and independently of Lean:

1. the Crofton formula  int_0^pi int_R lineWeight(p) lineLength dp dphi = pi * int rho roundDensity;
2. Pu's inequality      conformalArea >= (2/pi) * L_min^2,  L_min = min over lines of lineLength;
3. the stability bound   conformalArea >= 2 pi + int (rho - 1)^2 roundDensity   when L_min >= pi;
4. equality for the round metric rho = 1.

Substitutions keep every integral on a compact domain: z = tan(a) e^{ib} turns roundDensity dz
into the sphere's area element sin(a) da db, tau = c tan(t) with c = sqrt(1 + p^2) turns
speed dtau into dt, and p = tan(s) turns lineWeight dp into cos(s) ds.

Usage:  .venv/bin/python3 scripts/pu_crofton_check.py [--trials 20] [--seed 0]
Writes benchmarks/pu_crofton_check.json.
"""

from __future__ import annotations

import argparse
import json
import time
from pathlib import Path

import numpy as np

N_Q = 160  # Gauss-Legendre nodes per dimension


def gl(a: float, b: float, n: int = N_Q) -> tuple[np.ndarray, np.ndarray]:
    x, w = np.polynomial.legendre.leggauss(n)
    return 0.5 * (b - a) * x + 0.5 * (b + a), 0.5 * (b - a) * w


def sphere_point(z: np.ndarray) -> np.ndarray:
    """Gnomonic chart z -> (re z, im z, 1) / sqrt(1 + |z|^2) on the upper hemisphere."""
    n = np.sqrt(1.0 + np.abs(z) ** 2)
    return np.stack([z.real / n, z.imag / n, 1.0 / n], axis=-1)


def make_rho(rng: np.random.Generator, degree: int = 3, amp: float = 0.6):
    """rho = exp(polynomial in the unit vector X), smooth and bounded on the closed hemisphere."""
    exps = [(i, j, k) for i in range(degree + 1) for j in range(degree + 1)
            for k in range(degree + 1) if 0 < i + j + k <= degree]
    coef = rng.normal(scale=amp / np.sqrt(len(exps)), size=len(exps))

    def rho(z: np.ndarray) -> np.ndarray:
        X = sphere_point(z)
        s = np.zeros(z.shape)
        for c, (i, j, k) in zip(coef, exps):
            s = s + c * X[..., 0] ** i * X[..., 1] ** j * X[..., 2] ** k
        return np.exp(s)

    return rho


def area_and_mass(rho) -> tuple[float, float, float]:
    """(conformalArea, roundMass = int rho dA_round, int (rho - 1)^2 dA_round)."""
    a, wa = gl(0.0, np.pi / 2)
    b, wb = gl(0.0, 2 * np.pi)
    A, B = np.meshgrid(a, b, indexing="ij")
    W = np.outer(wa * np.sin(a), wb)
    r = rho(np.tan(A) * np.exp(1j * B))
    return float((W * r**2).sum()), float((W * r).sum()), float((W * (r - 1) ** 2).sum())


def line_lengths(rho, s: np.ndarray, phi: np.ndarray) -> np.ndarray:
    """lineLength(rho; tan s, phi) on the grid s x phi."""
    t, wt = gl(-np.pi / 2, np.pi / 2)
    S, P, T = np.meshgrid(s, phi, t, indexing="ij")
    p = np.tan(S)
    c = np.sqrt(1 + p**2)
    z = np.exp(1j * P) * (p + 1j * c * np.tan(T))
    return (rho(z) * wt).sum(axis=-1)


def crofton_lhs(rho) -> float:
    s, ws = gl(-np.pi / 2, np.pi / 2, 120)
    phi, wphi = gl(0.0, np.pi, 120)
    L = line_lengths(rho, s, phi)
    return float((np.outer(ws * np.cos(s), wphi) * L).sum())


def trial(rho) -> dict:
    area, mass, dev = area_and_mass(rho)
    lhs = crofton_lhs(rho)
    s = np.linspace(-1.5, 1.5, 61)
    phi = np.linspace(0, np.pi, 61, endpoint=False)
    lmin = float(line_lengths(rho, s, phi).min())
    # Rescale so that the shortest sampled line has length pi; Pu then predicts area >= 2 pi.
    k = np.pi / lmin
    return {
        "crofton_lhs": lhs,
        "crofton_rhs": np.pi * mass,
        "crofton_rel_err": abs(lhs - np.pi * mass) / (np.pi * mass),
        "area": area,
        "L_min": lmin,
        "pu_lower_bound": 2 / np.pi * lmin**2,
        "pu_ratio": area / (2 / np.pi * lmin**2),
        "scaled_area_over_2pi": k**2 * area / (2 * np.pi),
        "stability_slack": k**2 * area - (2 * np.pi + area_and_mass(lambda z: k * rho(z))[2]),
    }


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--trials", type=int, default=20)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--out", default="benchmarks/pu_crofton_check.json")
    args = ap.parse_args()
    rng = np.random.default_rng(args.seed)
    t0 = time.time()
    round_case = trial(lambda z: np.ones(z.shape))
    rows = [trial(make_rho(rng)) for _ in range(args.trials)]
    summary = {
        "round": round_case,
        "trials": rows,
        "max_crofton_rel_err": max(r["crofton_rel_err"] for r in rows),
        "min_pu_ratio": min(r["pu_ratio"] for r in rows),
        "min_scaled_area_over_2pi": min(r["scaled_area_over_2pi"] for r in rows),
        "min_stability_slack": min(r["stability_slack"] for r in rows),
        "seconds": time.time() - t0,
        "note": "L_min is a minimum over a 61x61 grid of lines, so it can only overestimate the "
                "true minimum; pu_ratio >= 1 is therefore a meaningful check of the direction "
                "of the inequality, not a proof.",
    }
    Path(args.out).write_text(json.dumps(summary, indent=2) + "\n")
    print(f"round metric: area = {round_case['area']:.10f} (2 pi = {2 * np.pi:.10f}), "
          f"L_min = {round_case['L_min']:.10f} (pi = {np.pi:.10f})")
    print(f"Crofton max relative error over {args.trials} random rho: "
          f"{summary['max_crofton_rel_err']:.2e}")
    print(f"min area / ((2/pi) L_min^2) = {summary['min_pu_ratio']:.6f}  (Pu: >= 1)")
    print(f"min scaled area / 2pi       = {summary['min_scaled_area_over_2pi']:.6f}  (>= 1)")
    print(f"min stability slack         = {summary['min_stability_slack']:.3e}  (>= 0)")
    print(f"wrote {args.out} in {summary['seconds']:.1f} s")


if __name__ == "__main__":
    main()
