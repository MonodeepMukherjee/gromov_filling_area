#!/usr/bin/env python3
"""The minimiser in l-infinity^3 is flat near each anchor.

At an anchor the two rim directions differ in the sign of one coordinate, so they span a plane
with shadows (x, x, 0): a sharp point of the unit ball in figure 1.  This script measures how
much of the surface has such a face, and how flat the pieces are."""
from __future__ import annotations

import json
import math

import numpy as np

from minimise import ROOT, rim

RES = ROOT / "results" / "john"
SHARP = np.array([[a, b, c] for a in (-1, 0, 1) for b in (-1, 0, 1) for c in (-1, 0, 1)
                  if abs(a) + abs(b) + abs(c) == 2]) / math.sqrt(2)


def sharp_angle(V, T):
    """Angle in degrees from the 2-vector of each face to the nearest sharp direction."""
    n = np.cross(V[T[:, 1]] - V[T[:, 0]], V[T[:, 2]] - V[T[:, 0]])
    n /= np.maximum(np.linalg.norm(n, axis=1, keepdims=True), 1e-15)
    return np.degrees(np.arccos(np.clip((n @ SHARP.T).max(1), -1, 1)))


def main():
    from john_core import john_density
    d = np.load(RES / "disc_n3.npz")
    V, T = d["V"], d["T"]
    J = np.array([john_density(np.stack([V[b] - V[a], V[c] - V[a]], 1))[0] / 2 for a, b, c in T])
    ang = sharp_angle(V, T)
    out = {"triangles": len(T), "area": J.sum(),
           "share_within_deg": {str(k): float(J[ang < k].sum() / J.sum()) for k in (1, 2, 3, 5)}}
    # distance from the plane of the rim corner, among vertices of the flat faces near anchor k
    mid = V[T].mean(1)
    h = 1e-3
    dev, areas = [], []
    for k in range(6):
        s = k * math.pi / 3
        p, q, r = rim(3, [s, s + h, s - h])
        n = np.cross(q - p, r - p)
        n /= np.linalg.norm(n)
        near = (ang < 3) & (np.linalg.norm(mid - p, axis=1) < 0.9)
        dev.append(float(np.abs((V[np.unique(T[near])] - p) @ n).max()))
        areas.append(float(J[near].sum()))
    out |= {"corner_plane_deviation": dev, "corner_area": areas}
    print(json.dumps(out, indent=1))
    (RES / "corners.json").write_text(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    main()
