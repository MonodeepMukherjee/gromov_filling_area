"""Where does the CLZ bound 14 zeta(3)/pi lose against 2 pi on the round hemisphere?

For the hemisphere filling of the circle of length 2 pi, with boundary point p(theta) on the
equator, set f_x(theta) = d(x, p(theta)) and G_k(x) = (1/2pi) int f_x(theta) e^{-ik theta}.
(The boundary trace of G_1 is the circle of radius 2/pi, as in `BoundaryWinding`.)

The CLZ argument chains two inequalities, summed over modes k:

  (coverage)  int_M |J G_k|  >=  enclosed area of G_k(boundary) = 4 / (pi k^3)   (k odd)
  (frame)     4 * sum_k |J G_k|(x)  <=  1   pointwise (area density)

Summing gives 4 * sum_{k odd} 4/(pi k^3) = 14 zeta(3)/pi <= Area. This script measures
both slacks on the hemisphere (area 2 pi), which is the conjectured extremal filling:
the per-mode coverage ratio, and the pointwise frame ratio 4 sum_k |J G_k|.

Usage:  python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 \
            scripts/clz_gap_hemisphere.py
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

import numpy as np

ZETA3 = 1.2020569031595942


def mode_fields(n_lat: int, n_lon: int, n_theta: int, k_max: int):
    """G_k on a (lat, lon) grid of the upper hemisphere, computed one latitude row at a time."""
    lat = (np.arange(n_lat) + 0.5) / n_lat * (np.pi / 2)  # 0 = equator, pi/2 = pole
    lon = np.arange(n_lon) / n_lon * 2 * np.pi
    th = np.arange(n_theta) / n_theta * 2 * np.pi
    G = np.empty((n_lat, n_lon, k_max), dtype=np.complex128)
    for i, a in enumerate(lat):
        # <x, p(theta)> = cos(a) cos(lon - theta)
        dot = np.cos(a) * np.cos(lon[:, None] - th[None, :])
        f = np.arccos(np.clip(dot, -1.0, 1.0))
        c = np.fft.fft(f, axis=1) / n_theta
        G[i] = c[:, 1:k_max + 1]
    return lat, lon, G


def jacobians(lat, lon, G):
    """|J G_k| relative to the round area element cos(lat) dlat dlon."""
    dlat, dlon = lat[1] - lat[0], lon[1] - lon[0]
    u, v = G.real, G.imag
    du_a, dv_a = np.gradient(u, dlat, axis=0), np.gradient(v, dlat, axis=0)
    du_b = (np.roll(u, -1, 1) - np.roll(u, 1, 1)) / (2 * dlon)
    dv_b = (np.roll(v, -1, 1) - np.roll(v, 1, 1)) / (2 * dlon)
    jac = np.abs(du_a * dv_b - dv_a * du_b) / np.cos(lat)[:, None, None]
    w = np.broadcast_to(np.cos(lat)[:, None] * dlat * dlon, jac.shape[:2])  # area
    return jac, w


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--n-lat", type=int, default=160)
    ap.add_argument("--n-lon", type=int, default=320)
    ap.add_argument("--n-theta", type=int, default=512)
    ap.add_argument("--k-max", type=int, default=15)
    ap.add_argument("--out", default="benchmarks/clz_gap_hemisphere.json")
    ap.add_argument("--fig", default="docs/figures/clz_gap_hemisphere.png")
    args = ap.parse_args()

    lat, lon, G = mode_fields(args.n_lat, args.n_lon, args.n_theta, args.k_max)
    jac, w = jacobians(lat, lon, G)
    ks = np.arange(1, args.k_max + 1)
    mode_int = np.array([(jac[:, :, j] * w).sum() for j in range(args.k_max)])
    enclosed = np.where(ks % 2 == 1, 4 / (np.pi * ks.astype(float) ** 3), 0.0)
    frame = 4 * jac.sum(axis=2)  # pointwise; <= 1 is the frame inequality
    frame_by_lat = (frame * w).sum(axis=1) / w.sum(axis=1)

    area = float(w.sum())
    res = {
        "grid": [args.n_lat, args.n_lon, args.n_theta], "k_max": args.k_max,
        "area_numeric": area, "two_pi": 2 * np.pi,
        "clz_riemannian": 14 * ZETA3 / np.pi,
        "clz_over_two_pi": 14 * ZETA3 / np.pi / (2 * np.pi),
        "mode_integral": mode_int.tolist(), "enclosed_area": enclosed.tolist(),
        "four_sum_mode_integrals": float(4 * mode_int.sum()),
        "four_sum_enclosed": float(4 * enclosed.sum()),
        "frame_max": float(frame.max()), "frame_mean": float((frame * w).sum() / area),
    }
    Path(args.out).write_text(json.dumps(res, indent=2))
    print(json.dumps({k: v for k, v in res.items() if not isinstance(v, list)}, indent=2))

    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    blue, orange, ink, ink2 = "#257de0", "#f47230", "#191919", "#666666"
    fig, (a1, a2) = plt.subplots(1, 2, figsize=(11, 4.2))
    odd = ks % 2 == 1
    ratio = mode_int[odd] / enclosed[odd]
    a1.plot(ks[odd], ratio, color=blue, lw=2, marker="o", ms=8,
            label=r"$\int_M |JG_k|$ / enclosed area")
    a1.axhline(1.0, color=ink2, lw=1, ls="--", label="tight = 1")
    a1.set_ylim(0.95, 1.05)
    a1.set_xlabel("Fourier mode k", color=ink)
    a1.set_title("Coverage step, odd modes (even modes vanish)", color=ink, loc="left")
    a1.legend(frameon=False)
    a2.plot(np.degrees(lat), frame_by_lat, color=blue, lw=2,
            label=r"$4\sum_k |JG_k|$ (lat. average)")
    a2.axhline(1.0, color=ink2, lw=1, ls="--", label="frame bound = 1")
    a2.set_xlabel("latitude (deg; 0 = boundary)", color=ink)
    a2.set_title("Frame step, pointwise density", color=ink, loc="left")
    a2.legend(frameon=False)
    for a in (a1, a2):
        a.spines[["top", "right"]].set_visible(False)
        a.grid(alpha=0.2)
    fig.suptitle(f"CLZ on the round hemisphere: 14ζ(3)/π = {res['clz_riemannian']:.3f} "
                 f"vs 2π = {2 * np.pi:.3f}", color=ink, x=0.01, ha="left")
    fig.tight_layout()
    fig.savefig(args.fig, dpi=300)


if __name__ == "__main__":
    main()
