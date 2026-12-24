#!/usr/bin/env python3
"""Why Züst's program stays away from 2 pi: the coverage lemma, tested on the exact sphere.

Dual side of the program: a measure mu on the 1-Lipschitz functions u with u(a + pi) = -u(a) whose
pair marginals (u(a), u(b)) have density >= 1 on R_{b-a} for all a < b < a + pi bounds every value of
the program by its mass.  The hemisphere functions u_x = d(x, .) - pi/2 with area measure have mass
2 pi and density 1/sin(phi), phi the angle at x between the directions to a and b.  This equals 1
only where phi = 90 degrees.  Wiggled functions
    u = u_x + (delta / K) cos(th) sin(K th + omega),     K = 2 mod 4,  omega uniform,
th = direction at x measured from the nearest rim point, have at phi = 90 degrees the density
    1 + (delta^2 / 2) (cot(lat) sin(th) cos(th))^2 + O(delta^3) + o(1)  as K -> infinity,
more than 1.  So 2 pi can be undercut.  This script measures that density by solving for x.

    .venv/bin/python3 scripts/zust_lp/gap_lemma.py
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np

OUT = Path(__file__).resolve().parents[2] / "results" / "zust_lp"


def direction(mu, lat, a):
    """Direction at x = (lon mu, latitude lat) towards the rim point a, 0 = nearest rim point."""
    return np.arctan2(np.sin(a - mu), np.sin(lat) * np.cos(a - mu))


def u(mu, lat, a, delta, K, om):
    th = direction(mu, lat, a)
    return (np.arccos(np.clip(np.cos(lat) * np.cos(a - mu), -1, 1)) - math.pi / 2
            + delta / K * np.cos(th) * np.sin(K * th + om))


def grad(mu, lat, a, delta, K, om):
    """Derivatives of u in mu and lat (closed form)."""
    x = a - mu
    c = np.cos(lat) * np.cos(x)
    sd = np.sqrt(1 - c * c)
    d_mu, d_lat = -np.cos(lat) * np.sin(x) / sd, np.sin(lat) * np.cos(x) / sd
    S, C, sl = np.sin(x), np.cos(x), np.sin(lat)
    r2 = S * S + (sl * C) ** 2
    t_mu, t_lat = -sl / r2, -S * C * np.cos(lat) / r2
    th = np.arctan2(S, sl * C)
    w = delta * (np.cos(th) * np.cos(K * th + om) - np.sin(th) * np.sin(K * th + om) / K)
    return d_mu + w * t_mu, d_lat + w * t_lat


def lipschitz_budget(lat):
    """Largest delta (as K -> infinity) for which every wiggled function stays 1-Lipschitz."""
    a = np.linspace(1e-4, math.pi - 1e-4, 4001)
    sd = np.sqrt(1 - (np.cos(lat) * np.cos(a)) ** 2)
    slope = np.cos(lat) * np.sin(a) / sd                      # |u_x'|
    th = np.arctan2(np.sin(a), np.sin(lat) * np.cos(a))
    rate = np.sin(lat) / (np.sin(a) ** 2 + (np.sin(lat) * np.cos(a)) ** 2)
    return float(((1 - slope) / (np.abs(np.cos(th)) * rate + 1e-300)).min())


def density(lat, th, delta, K, phase=0.0, samples=4000):
    """Density of (u(a), u(b)) at the target seen from x0 under directions th and th + 90 deg +
    phase/K, averaged over omega.  a, b are rim points; x runs over the exact hemisphere."""
    rim = lambda t: math.atan2(math.sin(t) * math.sin(lat), math.cos(t))  # noqa: E731
    a, b = rim(th), rim(th + math.pi / 2 + phase / K)
    om = (np.arange(samples) + 0.5) / samples * 2 * math.pi
    s0, t0 = u(0.0, lat, a, 0, K, 0.0), u(0.0, lat, b, 0, K, 0.0)
    mu, la = np.zeros(samples), np.full(samples, lat)
    for _ in range(200):                                      # Newton with the exact Jacobian
        A, B = grad(mu, la, a, delta, K, om), grad(mu, la, b, delta, K, om)
        r, q = u(mu, la, a, delta, K, om) - s0, u(mu, la, b, delta, K, om) - t0
        J = A[0] * B[1] - A[1] * B[0]
        dm, dl = (r * B[1] - q * A[1]) / J, (A[0] * q - B[0] * r) / J
        mu, la = mu - dm, la - dl
        if max(np.abs(dm).max(), np.abs(dl).max()) < 1e-14:
            break
    res = max(np.abs(u(mu, la, a, delta, K, om) - s0).max(),
              np.abs(u(mu, la, b, delta, K, om) - t0).max())
    assert res < 1e-11, res
    A, B = grad(mu, la, a, delta, K, om), grad(mu, la, b, delta, K, om)
    J = np.abs(A[0] * B[1] - A[1] * B[0]) / np.cos(la)        # per unit of area
    return float((1 / J).mean())


def predicted(lat, th, delta):
    return 1 + delta ** 2 / 2 * (math.sin(th) * math.cos(th) / math.tan(lat)) ** 2


if __name__ == "__main__":
    rows = []
    print(" lat   th   budget  delta   measured-1   predicted-1")
    for lat in (0.25, 0.5, 0.8):
        D = lipschitz_budget(lat)
        for th in (0.3, 0.6, math.pi / 4, 1.1, 2.0):
            for f in (0.25, 0.5, 0.9):
                m = density(lat, th, f * D, 4002)
                p = predicted(lat, th, f * D)
                rows.append(dict(lat=lat, th=th, budget=D, delta=f * D, measured=m, predicted=p))
                print(f"{lat:.2f} {th:.2f}  {D:.4f}  {f*D:.4f}  {m-1:.3e}   {p-1:.3e}")
    lat, th = 0.5, math.pi / 4
    D = 0.9 * lipschitz_budget(lat)
    ph = np.linspace(-9, 9, 181)
    prof = [density(lat, th, D, 4002, q, 1000) for q in ph]
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "gap_lemma.json").write_text(json.dumps(dict(
        rows=rows, profile=dict(lat=lat, th=th, delta=D, K=4002, phase=ph.tolist(), density=prof)))
        + "\n")
