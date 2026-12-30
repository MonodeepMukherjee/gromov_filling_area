"""Numerical checks of the individual claims in the Strategy B outline (about ten seconds)."""
import json
import os

import numpy as np

from flux_core import PI, comass, hemisphere_ceiling, hemisphere_density, rim

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../results/equivariant_flux")
RHO, DEL, SLOW = .28, .8, 1.6        # radius and distance from the pole of the bump, slowdown


def parity():
    """Rim integral of alpha = |y|^-2 sum c_ij (y_i dy_j - y_j dy_i) (A* alpha = +alpha), and of
    alpha' = y_1 alpha (A* alpha' = -alpha'), over both half circles."""
    s = np.linspace(0, 2 * PI, 600001)
    y = 2 * rim(3, s) - PI
    m, d = (y[1:] + y[:-1]) / 2, np.diff(y, axis=0)
    c = np.array([1., -.5, .8])
    k = (c * np.stack([m[:, 0] * d[:, 1] - m[:, 1] * d[:, 0], m[:, 0] * d[:, 2] - m[:, 2] * d[:, 0],
                       m[:, 1] * d[:, 2] - m[:, 2] * d[:, 1]], 1)).sum(1) / (m**2).sum(1)
    h = len(k) // 2
    return {name: [float(v[:h].sum()), float(v[h:].sum())]
            for name, v in (("A*alpha=+alpha", k), ("A*alpha=-alpha", k * m[:, 0]))}


def cross_bound():
    """max |u x v| over admissible Jacobians of Phi, n = 3: 4 sqrt(sum sin^2) of three angles."""
    a = np.linspace(0, PI, 1201)
    A, B = np.meshgrid(a, a)
    return float(4 * np.sqrt(np.sin(A)**2 + np.sin(B)**2 + np.sin(A + B)**2).max())


def singular_comass():
    """Comass (in Phi coordinates) of d alpha for the homogeneous alpha, on small spheres."""
    r = np.random.default_rng(0)
    y = r.normal(size=(4000, 3))
    y /= np.linalg.norm(y, axis=1)[:, None]
    C = np.array([[0, 1, -.5], [-1, 0, .8], [.5, -.8, 0]])
    out = []
    for e in (1., .3, .1, .03, .01):
        z = e * y
        q = (z * z).sum(1)
        cy = z @ C                                    # alpha = q^-1 sum_j cy_j dy_j
        # (d alpha)_ij = d_i a_j - d_j a_i
        D = 2 * C[None] / q[:, None, None]
        D = D - 2 * (z[:, :, None] * cy[:, None] - cy[:, :, None] * z[:, None]) / q[:, None, None]**2
        b = 4 * D[:, [0, 0, 1], [1, 2, 2]]
        out.append([e, float(comass(b, 3, 6, 20)[0].max())])
    return out


# ---- a filling whose image misses the origin ------------------------------------------------
def unit(r, t):
    return np.stack([np.sin(r) * np.cos(t), np.sin(r) * np.sin(t), np.cos(r)], -1)


C0 = unit(np.array(DEL), np.array(0.))


def dist(p, x):
    """Distance outside the bump: great circle, or round the bump if that is in the way."""
    ang = lambda a, b: np.arctan2(np.linalg.norm(np.cross(a, b), axis=-1), (a * b).sum(-1))
    d, D, X = ang(p, x), ang(p, C0), np.maximum(ang(x, C0), RHO)
    u = p - (p @ C0) * C0
    v = x - (x @ C0)[..., None] * C0
    psi = ang(np.broadcast_to(u, v.shape), v)
    beta = lambda z: np.arccos(np.clip(np.tan(RHO) / np.tan(z), -1, 1))
    tang = lambda z: np.arccos(np.clip(np.cos(z) / np.cos(RHO), -1, 1))
    extra = psi - beta(D) - beta(X)
    return np.where(extra > 0, tang(D) + tang(X) + np.sin(RHO) * extra, d)


def phi_bump(x):
    """Phi (n = 3) for the hemisphere with lengths multiplied by SLOW inside the bump."""
    ang = lambda a, b: np.arccos(np.clip(a @ b.T, -1, 1))
    inside = ang(x, C0[None])[:, 0] < RHO
    e1 = np.cross([0, 1., 0], C0)
    t = np.linspace(0, 2 * PI, 721)[:-1]
    ring = np.cos(RHO) * C0 + np.sin(RHO) * (np.cos(t)[:, None] * e1 + np.sin(t)[:, None]
                                             * np.array([0, 1., 0]))
    out = []
    for k in range(3):
        f = []
        for s in (0, PI):
            p = unit(np.array(PI / 2), np.array(k * PI / 3 + s))
            d = dist(p, x)
            if inside.any():
                d[inside] = (dist(p, ring) + SLOW * ang(x[inside], ring)).min(1)
            f.append(d)
        out.append(f[0] - f[1])
    return np.stack(out, -1), inside, ring


def missing_origin(h=.006):
    r = np.arange(h / 2, PI / 2 + h, h).clip(0, PI / 2)
    P = [(0., 0.)] + [(a, b) for a in r
                      for b in np.arange(0, 2 * PI, h / max(np.sin(a), h))]
    P = np.array(P)
    x = unit(P[:, 0], P[:, 1])
    F, inside, ring = phi_bump(x)
    m = np.abs(F).max(1)
    out = m[~inside]
    # every point outside is within h of a sample; there Phi_k is 2-Lipschitz for the length
    # metric of the outside, which is at most pi/2 times the round distance
    Fr = phi_bump(ring)[0]
    k = out.argmin()
    low = float(min(out.min(), np.abs(Fr).max(1).min()))
    return dict(bump_radius=RHO, bump_distance=DEL, slowdown=SLOW, spacing=h,
                phi_at_pole=F[0].tolist(), min_max_outside=low,
                at=P[~inside][k].tolist(), lipschitz_margin=low - PI * h,
                phi2_on_bump_rim_max=float(Fr[:, 1].max()),
                area=float(2 * PI + (SLOW**2 - 1) * 2 * PI * (1 - np.cos(RHO))))


def ceilings():
    ns = [*range(2, 17), 18, 21, 24, 32, 48]
    r = np.linspace(.005, 1, 200) * PI / 2
    out = []
    for n in ns:
        R, T = np.meshgrid(r, np.linspace(0, PI / n, 21 if n > 24 else 41), indexing="ij")
        d = hemisphere_density(n, R, T)
        w = np.sin(R)
        out.append(dict(n=n, ceiling=float(hemisphere_ceiling(n, 80 if n > 24 else 160, 12)),
                        lossy_fraction=float((w * (d < 1 - 1e-9)).sum() / w.sum())))
    return out


if __name__ == "__main__":
    res = dict(parity=parity(), cross_max=cross_bound(), singular=singular_comass(),
               missing_origin=missing_origin(), ceilings=ceilings())
    json.dump(res, open(os.path.join(OUT, "claims.json"), "w"), indent=1)
    print(json.dumps(res, indent=1))
