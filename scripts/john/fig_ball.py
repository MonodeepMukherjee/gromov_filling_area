#!/usr/bin/env python3
"""Figure 1: the unit ball of the John area on 2-vectors of l-infinity^3, ray traced."""
from __future__ import annotations

import math

import numba as nb
import numpy as np

from style import AQUA, BLUE, INK, INK2, ORANGE, contact_colour, heading, plt, save

E = np.array([1.0, 0.56, 0.66])
E = E / np.linalg.norm(E)
UP = np.array([0, 0, 1.0])
RIGHT = np.cross(UP, E) / np.linalg.norm(np.cross(UP, E))
TOP = np.cross(E, RIGHT)
HALF = 1.62


@nb.njit(cache=True)
def J(x, y, z):
    p, q, r = x * x, y * y, z * z
    if p >= q + r or q >= p + r or r >= p + q:
        return math.sqrt(max(p, q, r))
    s = 2 * (p * q + q * r + r * p) - p * p - q * q - r * r
    return math.sqrt(4 * p * q * r / s)


@nb.njit(cache=True)
def hit(o, d, t0, t1):
    """First point of the convex ball on the ray, or -1.  J is convex along the ray."""
    def f(t):
        return J(o[0] + t * d[0], o[1] + t * d[1], o[2] + t * d[2])
    a, b = t0, t1
    for _ in range(60):
        u, v = a + (b - a) / 3, b - (b - a) / 3
        fu, fv = f(u), f(v)
        if fu < 1 or fv < 1:
            a = u if fu < 1 else v
            break
        if fu < fv:
            b = v
        else:
            a = u
    if f(a) >= 1:
        return -1.0
    lo, hi = t0, a
    for _ in range(45):
        m = (lo + hi) / 2
        if f(m) < 1:
            hi = m
        else:
            lo = m
    return hi


@nb.njit(cache=True, parallel=True)
def trace(W, half, E, R, T):
    P, N = np.zeros((W, W, 3)), np.zeros((W, W, 3))
    mask = np.zeros((W, W), nb.boolean)
    for i in nb.prange(W):
        for j in range(W):
            u, v = (2 * (j + .5) / W - 1) * half, (1 - 2 * (i + .5) / W) * half
            if u * u + v * v > 3.05:
                continue
            o = R * u + T * v + E * 3
            t = hit(o, -E, 1.0, 5.0)
            if t < 0:
                continue
            p = o - E * t
            mask[i, j] = True
            P[i, j] = p
            h = 1e-5
            g = np.array([J(p[0] + h, p[1], p[2]) - J(p[0] - h, p[1], p[2]),
                          J(p[0], p[1] + h, p[2]) - J(p[0], p[1] - h, p[2]),
                          J(p[0], p[1], p[2] + h) - J(p[0], p[1], p[2] - h)])
            N[i, j] = g / np.linalg.norm(g)
    return P, N, mask


def weights(P):
    p, q, r = (P[..., k] ** 2 for k in range(3))           # squared shadows 23, 31, 12
    s = 2 * (p * q + q * r + r * p) - p * p - q * q - r * r
    c = np.stack([2 * p * (q + r - p), 2 * q * (r + p - q), 2 * r * (p + q - r)], -1)
    with np.errstate(all="ignore"):
        c = c / s[..., None]
    acute = (p < q + r) & (q < p + r) & (r < p + q)
    big = np.argmax(np.stack([p, q, r], -1), -1)
    two = 1.0 - np.eye(3)[big]
    return np.where(acute[..., None], np.nan_to_num(c), two), acute


def shade(P, N, col):
    L1 = np.array([0.35, 0.25, 0.90]) / np.linalg.norm([0.35, 0.25, 0.90])
    L2 = RIGHT * 0.9 + TOP * 0.1 + E * 0.5
    L2 /= np.linalg.norm(L2)
    dif = 0.70 + 0.32 * np.clip(N @ L1, 0, 1) + 0.16 * np.clip(N @ L2, 0, 1)
    H = (L1 + E) / np.linalg.norm(L1 + E)
    sp = 0.30 * np.clip(N @ H, 0, 1) ** 60
    rimlight = 0.18 * (1 - np.clip(N @ E, 0, 1)) ** 3
    return np.clip(col * dif[..., None] + sp[..., None] + rimlight[..., None], 0, 1)


def ball_image(W=4800, down=2):
    P, N, mask = trace(W, HALF, E, RIGHT, TOP)
    c, acute = weights(P)
    img = np.ones((W, W, 4))
    img[..., :3] = shade(P, N, contact_colour(c))
    # white hairline where the third contact starts
    k = np.stack([np.where(acute, 3, np.argmax(P ** 2, -1))] * 1, -1)[..., 0]
    edge = np.zeros_like(mask)
    for s in range(1, 5):
        for ax in (0, 1):
            edge |= (k != np.roll(k, s, ax)) & mask & np.roll(mask, s, ax)
    img[edge, :3] = 0.25 * img[edge, :3] + 0.75
    img[~mask] = [1, 1, 1, 0]
    a = img[..., 3:]
    img[..., :3] *= a
    img = img.reshape(W // down, down, W // down, down, 4).mean((1, 3))
    img[..., :3] = np.where(img[..., 3:] > 0, img[..., :3] / np.maximum(img[..., 3:], 1e-9), 1)
    return img


def screen(p):
    return np.array([np.dot(p, RIGHT), np.dot(p, TOP)])


def main():
    fig = plt.figure(figsize=(14, 10.6))
    heading(fig, "The price of a tilted face, as a solid",
            "Unit ball of the John area for 2-vectors of ℓ∞³. A face with shadows (x, y, z) on the "
            "three coordinate planes costs\nthe diameter of the smallest disc that holds a triangle "
            "with sides |x|, |y|, |z|. The surface of this solid is “cost 1”.", top=0.965, gap=0.045)
    ax = fig.add_axes([0.02, 0.06, 0.66, 0.80])
    ax.imshow(ball_image(), extent=[-HALF, HALF, -HALF, HALF], interpolation="lanczos")
    ax.set_aspect("equal")
    ax.axis("off")
    for v, name, off in (((1, 0, 0), "x", (-.06, -.09)), ((0, 1, 0), "y", (.08, -.06)),
                         ((0, 0, 1), "z", (0, .08))):
        a, b = screen(np.array(v) * 1.0), screen(np.array(v) * 1.72)
        ax.annotate("", b, a, arrowprops=dict(arrowstyle="-|>", color=INK2, lw=1.4,
                                              shrinkA=0, shrinkB=0))
        ax.text(*(b + off), f"${name}$", fontsize=16, color=INK, ha="center", va="center")
    ax.set_xlim(-1.62, 1.62)
    ax.set_ylim(-1.62, 1.72)
    # keys
    x0 = 0.685
    items = [((1, 0, 0), 1, "Six flat discs: two contacts",
              "One shadow dominates (x² ≥ y² + z²).\nThe unit ball touches John’s ellipse at two\n"
              "pairs of points, and the cost is just the\nlongest shadow."),
             ((1, 1, 1), math.sqrt(3) / 2, "Curved part: three contacts",
              "The triangle is acute. Three pairs of points\ntouch, and the cost is the circumdiameter\n"
              "2R. In the middle, where all shadows agree,\nthe unit ball is a regular hexagon and\n"
              "x = y = z = √3/2."),
             ((1, 1, 0), 1, "Twelve sharp points",
              "Two discs meet where two shadows are equal\nand the third is 0. The area is not smooth\n"
              "there, which is what makes descent hard.")]
    y = 0.80
    for v, s, t, body in items:
        c, _ = weights(np.array(v, float)[None])
        cols = {(1, 0, 0): [BLUE, ORANGE, AQUA], (1, 1, 1): [contact_colour(c)[0]]}.get(v, [])
        for m, col in enumerate(cols):
            h = 0.018 / len(cols)
            fig.patches.append(plt.Rectangle((x0, y - 0.018 + m * h), 0.012, h, lw=0, color=col,
                                             transform=fig.transFigure))
        if not cols:
            fig.lines.append(plt.Line2D([x0 + .006], [y - .009], marker="o", ms=8, mfc="white",
                                        mec=INK, mew=1.4, transform=fig.transFigure))
        fig.text(x0 + 0.02, y, t, fontsize=14, fontweight="semibold", va="top")
        fig.text(x0 + 0.02, y - 0.032, body, fontsize=11.5, color=INK2, va="top", linespacing=1.5)
        p = screen(np.array(v, float) * s)
        ax.plot(*p, "o", ms=8, mfc="white", mec=INK, mew=1.4, zorder=5)
        y -= 0.215 if v != (1, 1, 1) else 0.235
    ax.annotate("flat disc", screen(np.array([1, 0, 0])), (-1.0, -1.42), fontsize=12, color=INK,
                ha="center", arrowprops=dict(arrowstyle="-", color=INK2, lw=1))
    ax.annotate("hexagon", screen(np.array([1, 1, 1]) * math.sqrt(3) / 2), (1.32, 1.12),
                fontsize=12, color=INK, ha="center",
                arrowprops=dict(arrowstyle="-", color=INK2, lw=1))
    ax.annotate("sharp point", screen(np.array([1, 1, 0])), (0.95, -1.42), fontsize=12, color=INK,
                ha="center", arrowprops=dict(arrowstyle="-", color=INK2, lw=1))
    fig.text(x0, 0.150, "The solid is convex, so flat faces are optimal", fontsize=14,
             fontweight="semibold", va="top")
    fig.text(x0, 0.118, "A constant 2-form touches it at every point. By Stokes,\nno handle glued "
             "into a flat face can save area.", fontsize=11.5, color=INK2, va="top",
             linespacing=1.5)
    save(fig, "01_john_ball")


if __name__ == "__main__":
    main()
