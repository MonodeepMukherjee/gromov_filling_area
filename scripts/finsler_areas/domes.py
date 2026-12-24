"""Ray-traced hemispheres with the one-way metric F = g + s d(latitude).

``dome`` covers the hemisphere with unit balls. A forward ball of radius r around p is
{q : d_g(p, q) + s (lat q - lat p) <= r}: a round disk without wind, and with wind a drop, short
uphill and long downhill. The balls are packed in rows, and each row is as full as the exact balls
allow, so the number of balls is a measurement of the Busemann-Hausdorff area.

``race`` colours every point by its distance from the left end of the rim. On the rim the latitude
is 0, so there the times do not depend on the wind.
"""

from __future__ import annotations

import numpy as np
from matplotlib.colors import LinearSegmentedColormap

DROP = LinearSegmentedColormap.from_list(
    "drop", ["#fffbe6", "#ffe08a", "#ffb03a", "#ff7a1a", "#f04a12", "#b92c12"])
# lightness rises steadily from early to late
TIME = LinearSegmentedColormap.from_list(
    "time", ["#3a1078", "#6a1fb0", "#b0269c", "#ea3f6e", "#ff6f3c", "#ffa62b", "#ffd95a", "#fffbd6"])
NIGHT = np.array([0.105, 0.135, 0.25])
ELEV = 33.0


def packing(s, r):
    """Rows (latitude of the centres, number of balls, phase) and the distance between rows."""
    up, down = r / (1 + s), r / (1 - s)
    K = int((np.pi / 2 - down) / (up + down))
    step = (np.pi / 2 - down) / K
    rows = []
    for k in range(K):
        lat = k * step + down
        q = np.linspace(lat - down, lat + up, 4001)[1:-1]
        d = r - s * (q - lat)
        c = (np.cos(d) - np.sin(lat) * np.sin(q)) / (np.cos(lat) * np.cos(q))
        half = np.arccos(np.clip(c, -1, 1)).max()
        rows.append((lat, int(np.pi / half), 0.5 * (k % 2)))
    return rows, step


def count(s, r):
    """Number of balls in the packing; the last one sits on the pole."""
    return 1 + sum(m for _, m, _ in packing(s, r)[0])


def trace(shade, width, over=2):
    """RGBA image of the hemisphere seen from elevation ELEV; also its data extent.

    ``shade(lat, lon, lam)`` gives the colours at points of brightness lam.
    """
    e = np.radians(ELEV)
    lo, hi = -np.sin(e) - 0.012, 1.012
    W = width * over
    H = int(round(W * (hi - lo) / 2.024))
    a = np.linspace(-1.012, 1.012, W, dtype=np.float32)
    light = np.array([-0.45, -0.55, 0.85])
    light /= np.linalg.norm(light)
    out = np.zeros((H, W, 4), np.float32)
    for y0 in range(0, H, 256):
        b = np.linspace(hi, lo, H, dtype=np.float32)[y0:y0 + 256, None]
        c2 = 1 - a[None] ** 2 - b**2
        c = np.sqrt(np.maximum(c2, 0))
        X = np.broadcast_to(a[None], c.shape)
        Y = b * np.sin(e) - c * np.cos(e)
        Z = b * np.cos(e) + c * np.sin(e)
        on = (c2 > 0) & (Z >= 0)
        lam = np.clip(X * light[0] + Y * light[1] + Z * light[2], 0, 1)
        rgb = shade(np.arcsin(np.clip(Z, 0, 1)), np.arctan2(Y, X), lam)
        out[y0:y0 + 256, :, :3] = np.clip(rgb, 0, 1) * on[..., None]
        out[y0:y0 + 256, :, 3] = on
    H2 = H // over * over
    out = out[:H2].reshape(H2 // over, over, width, over, 4).mean((1, 3))
    out[..., :3] /= np.maximum(out[..., 3:], 1e-6)
    return np.clip(out, 0, 1), (-1.012, 1.012, lo, hi)


def night(lam):
    return NIGHT * (0.55 + 0.95 * lam[..., None])


def dome(s, r, width, over=2, fill=0.93):
    """The hemisphere covered by balls of radius r for the wind s, drawn at ``fill`` of their size."""
    rows, step = packing(s, r)
    lat0 = np.array([q[0] for q in rows] + [np.pi / 2])
    num = np.array([q[1] for q in rows] + [1])
    pha = np.array([q[2] for q in rows] + [0.0])

    def shade(lat, lon, lam):
        k = np.minimum((lat / step).astype(int), len(rows))
        pitch = 2 * np.pi / num[k]
        dlon = lon / pitch - pha[k]
        dlon = np.where(k < len(rows), (dlon - np.round(dlon)) * pitch, 0)
        cosd = np.sin(lat0[k]) * np.sin(lat) + np.cos(lat0[k]) * np.cos(lat) * np.cos(dlon)
        rho = (np.arccos(np.clip(cosd, -1, 1)) + s * (lat - lat0[k])) / r
        col = DROP(np.clip(rho / fill, 0, 1))[..., :3] * (0.62 + 0.42 * lam[..., None])
        return np.where((rho <= fill)[..., None], col, night(lam))

    return trace(shade, width, over)


def arrival(s, lat, lon):
    """Distance from the rim point of longitude pi in the one-way metric."""
    return np.arccos(np.clip(-np.cos(lat) * np.cos(lon), -1, 1)) + s * lat


def race(s, t, width, over=2, bands=12):
    """Points reached by time t, coloured by arrival time in bands of pi / bands."""

    def shade(lat, lon, lam):
        T = arrival(s, lat, lon)
        k = np.floor(T / np.pi * bands * (1 - 1e-6))
        col = TIME((k + 0.5) / bands)[..., :3] * (0.72 + 0.34 * lam[..., None])
        u = T / np.pi * bands
        col = col * (1 - 0.45 * np.exp(-((u - np.round(u)) / 0.035) ** 2))[..., None]
        glow = np.exp(-((T - t) / 0.02) ** 2)[..., None] if t < np.pi else 0.0
        rgb = np.where((T <= t)[..., None], col, night(lam))
        return rgb * (1 - glow) + np.array([1.0, 1.0, 0.97]) * glow

    return trace(shade, width, over)
