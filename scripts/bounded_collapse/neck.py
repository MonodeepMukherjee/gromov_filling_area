"""Handles of bounded curvature on the unit hemisphere.

Two caps of angular radius rho are replaced by a neck f(t) = a cosh(kappa t), |t| <= T, of
curvature -kappa^2, joined C^1 to the sphere: f(T) = sin rho, f'(T) = cos rho.
"""
import numpy as np


def neck(rho, a):
    """Curvature scale kappa and half length T of the neck with waist radius a."""
    kappa = np.cos(rho) / np.sqrt(np.sin(rho) ** 2 - a ** 2)
    return kappa, np.arccosh(np.sin(rho) / a) / kappa


def cost(rho, a):
    """Area of the neck minus area of the two caps (Lean: handle_cost_eq)."""
    return 4 * np.pi * (1 - np.cos(rho) - a ** 2) / np.cos(rho)


def crossing(rho, a, dtheta):
    """Exact distance across the neck between boundary points at angle offset dtheta."""
    kappa, T = neck(rho, a)
    s = np.abs((dtheta + np.pi) % (2 * np.pi) - np.pi) * a * kappa
    c = np.cosh(kappa * T) ** 2 * np.cosh(s) + np.sinh(kappa * T) ** 2
    return np.arccosh(np.maximum(c, 1.0)) / kappa


def frame(c):
    """Oriented orthonormal frame of the tangent plane of the sphere at c."""
    e = np.array([0.0, 0.0, 1.0]) if abs(c[2]) < 0.9 else np.array([1.0, 0.0, 0.0])
    x = e - (e @ c) * c
    x /= np.linalg.norm(x)
    return x, np.cross(c, x)


def leg(P, c, other, rho, ang):
    """Lengths of great arcs from rim points P to mouth points; inf if a mouth is in the way."""
    x, y = frame(c)
    U = np.cos(rho) * c + np.sin(rho) * (np.cos(ang)[:, None] * x + np.sin(ang)[:, None] * y)
    pu = np.clip(P @ U.T, -1, 1)
    d = np.arccos(pu)
    blocked = (P @ c)[:, None] - np.cos(rho) * pu > 1e-12
    # The other mouth: is the point of the great circle nearest to it on the arc, and too near?
    n = np.cross(P[:, None], U[None])
    n /= np.maximum(np.linalg.norm(n, axis=2, keepdims=True), 1e-15)
    h = n @ other
    foot = other - h[..., None] * n
    on = (np.einsum("ijk,ijk->ij", np.cross(P[:, None], foot), n) > 0) & (
        np.einsum("ijk,ijk->ij", np.cross(foot, U[None]), n) > 0)
    blocked |= on & (np.abs(h) < np.sin(rho))
    return np.where(blocked, np.inf, d)


def worst_shortcut(rho, a, c1, c2, twist, nrim=72, nmouth=48):
    """Largest saving (rim arc minus path) over sampled paths rim -> neck -> rim.

    Every sampled path lies on the surface, so a positive value is a genuine shortcut.
    Zero or less only means that no sampled path is one.
    """
    th = 2 * np.pi * np.arange(nrim) / nrim
    ang = 2 * np.pi * np.arange(nmouth) / nmouth
    P = np.stack([np.cos(th), np.sin(th), 0 * th], 1)
    A, B = leg(P, c1, c2, rho, ang), leg(P, c2, c1, rho, ang)
    # Orientable gluing reverses the sense of rotation: theta is joined to twist - theta.
    H = crossing(rho, a, twist - ang[:, None] - ang[None, :])
    AH = (A[:, :, None] + H[None]).min(1)
    D = (AH[:, None, :] + B[None]).min(2)
    arc = np.abs((th[:, None] - th[None] + np.pi) % (2 * np.pi) - np.pi)
    return float((arc - D).max())
