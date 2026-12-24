#!/usr/bin/env python3
"""Areas of the lune domes D_n, and how far their rims are from isometric."""
from __future__ import annotations

import json
from math import pi

import numpy as np

from core import RES, dome_area, floor, rim


def rim_ratio(n, per=24):
    s = np.arange(2 * n * per) * pi / (n * per)
    d = np.abs(rim(n, s)[:, None] - rim(n, s)[None]).sum(-1)
    a = np.abs(s[:, None] - s[None])
    a = np.minimum(a, 2 * pi - a)
    np.fill_diagonal(a, 1)
    np.fill_diagonal(d, 1)
    return float((d / a).min())


def main():
    out = []
    for n in (2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 24, 32, 48, 64):
        bh, ht = dome_area(n)
        bh2, _ = dome_area(n, 100, 40)
        out.append(dict(n=n, bh=float(bh), ht=float(ht), bh_quadrature_change=float(abs(bh - bh2)), floor=floor(n),
                        rim_ratio=rim_ratio(n) if n <= 16 else 1 - 1 / n,
                        square_hemisphere_bh=pi ** 3 / 4 * (1 - 1 / n)))
        print({k: round(v, 7) for k, v in out[-1].items()}, flush=True)
    (RES / "domes.json").write_text(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    main()
