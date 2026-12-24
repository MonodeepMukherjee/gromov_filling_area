#!/usr/bin/env python3
"""How round must the unit balls be before a cheap Finsler filling gives a cheap Riemannian one?

For a norm with unit ball B whose polar has at most 2N vertices, and John ellipse the unit disc:
    John / HT = pi / |B0| >= pi / (N sin(pi/N)),      John / BH = |B| / pi,
the first with equality only for the regular 2N-gon, because B0 is a 2N-gon inscribed in the disc.
This script checks both formulas numerically and compares them with the multi-turn Finsler
fillings of visualizations/finsler, which reach 0.93397 of 2 pi.
"""
from __future__ import annotations

import json
import math

import numpy as np

from hemisphere import OUT
from john_core import densities

CEILING = 0.93397


def regular(N):
    t = np.arange(N) * math.pi / N
    return np.stack([np.cos(t), np.sin(t)], 1)


if __name__ == "__main__":
    rng = np.random.default_rng(3)
    rows = []
    for N in range(2, 17):
        J, BH, HT = densities(regular(N))
        ht = math.pi / (N * math.sin(math.pi / N))
        bh = N * 2 / math.pi * math.tan(math.pi / (2 * N))
        assert abs(J - 1) < 1e-12 and abs(J / HT - ht) < 1e-12 and abs(J / BH - bh) < 1e-12
        rows.append({"N": N, "john_over_ht": ht, "john_over_bh": bh,
                     "finsler_ceiling_after_transfer": ht * CEILING})
        print(N, round(ht, 5), round(bh, 5), "transfer", round(ht * CEILING, 5))
    cloud = []
    for _ in range(4000):
        N = int(rng.integers(2, 9))
        A = rng.normal(size=(N, 2))
        if rng.random() < 0.6:                              # near-regular samples as well
            A = regular(N) * (1 + 0.25 * rng.normal(size=(N, 1))) + 0.1 * rng.normal(size=(N, 2))
        J, BH, HT = densities(A)
        assert J / HT >= math.pi / (N * math.sin(math.pi / N)) - 1e-9
        assert 1 - 1e-9 <= J / BH <= 4 / math.pi + 1e-9 and J / HT <= math.pi / 2 + 1e-9
        cloud.append([N, J / HT, J / BH])
    print("4000 random norms: bounds hold")
    (OUT / "budget.json").write_text(json.dumps({"regular": rows, "random": cloud}) + "\n")
