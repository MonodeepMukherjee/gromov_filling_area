#!/usr/bin/env python3
"""Flat slices of the cross-polytope, checked against every number in the proposal."""
from __future__ import annotations

import json
from math import pi, sin, sqrt, tan

import numpy as np

from core import RES, bh_density, ht_density, norm, regular_slice, self_perimeter, unit_ball


def shortest_ratio(A, m=720):
    """min over rim pairs of (chord / arc), for the ball of A, both in the norm of A."""
    p = unit_ball(A)
    q = np.roll(p, -1, 0)
    t = (np.arange(m // len(p) + 1) / (m // len(p) + 1))[:, None, None]
    c = ((1 - t) * p + t * q).transpose(1, 0, 2).reshape(-1, 2)
    seg = norm(A[None], np.roll(c, -1, 0) - c)
    s, L = np.concatenate([[0], np.cumsum(seg)[:-1]]), seg.sum()
    d = np.abs((c[:, None] - c[None]) @ A.T).sum(-1)
    a = np.abs(s[:, None] - s[None])
    a = np.minimum(a, L - a)
    np.fill_diagonal(a, 1)
    np.fill_diagonal(d, 1)
    return float((d / a).min())


def main():
    rng, out = np.random.default_rng(0), []
    for n in (2, 3, 4, 5, 6, 7, 8, 12, 16, 24, 32, 64):
        A = regular_slice(n)
        L, p = float(self_perimeter(A)), unit_ball(A)
        exact = 4 * n * (tan(pi / (2 * n)) if n % 2 == 0 else sin(pi / (2 * n)))
        G = np.linalg.qr(rng.normal(size=(300, n, 2)))[0]
        r = np.linalg.norm(p, axis=1)
        out.append(dict(
            n=n, perimeter=L, perimeter_formula=exact, radius_max=float(r.max()),
            radius_min=float(r.max() * np.cos(pi / (2 * n))),
            radius_equal_tilt_limit=pi / sqrt(8 * n), radius_claimed=sqrt(pi / (2 * n)),
            radius_random_mean=float(np.sqrt(1 / bh_density(G)).mean()),
            # scaled so that the rim has length 2 pi
            bh_area=pi * (2 * pi / L) ** 2,
            ht_area=float(pi * (2 * pi / L) ** 2 * ht_density(A) / bh_density(A)),
            antipodal_distance=4 * pi / L, worst_chord_over_arc=shortest_ratio(A)))
        print({k: round(v, 5) for k, v in out[-1].items()})
    (RES / "slices.json").write_text(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    main()
