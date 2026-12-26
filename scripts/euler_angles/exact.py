#!/usr/bin/env python3
"""Exact geometry behind the search: metric, boundary loop, topology, tori, gimbal lock, Crofton.

Each block checks one claim of the brief (or its correction) and stores the numbers."""
import numpy as np

from core import (E2, E3, L0, L1, R, TWO_PI, areas, euler, frame, hemisphere, loop,
                  normalize, quat, save_json, surface)

rng = np.random.default_rng(0)


def metric_tensor():
    """4 x (round metric) pulled back by q(a,b,c) against da2+db2+dc2+2cos(b)da dc."""
    worst, h = 0., 1e-5
    for a, b, c in rng.uniform([0, .1, 0], [6.2, 3.0, 6.2], (200, 3)):
        J = np.stack([(quat(*(np.array([a, b, c]) + h * e)) - quat(*(np.array([a, b, c]) - h * e)))
                      / (2 * h) for e in np.eye(3)])
        G = 4 * J @ J.T
        X = np.array([[1, 0, np.cos(b)], [0, 1, 0], [np.cos(b), 0, 1]])
        worst = max(worst, np.abs(G - X).max())
    return dict(max_error=float(worst))


def boundary():
    """The brief's loop in SO(3), for several beta0: isometric for every beta0, not null-homotopic."""
    out = []
    t = np.linspace(0, TWO_PI, 361)
    D = np.abs(t[:, None] - t[None])
    circ = np.minimum(D, TWO_PI - D)
    for b in (0., np.pi / 6, np.pi / 4, np.pi / 2, 2.5):
        q = quat(t, b, 0.)
        so3 = 2 * np.arccos(np.clip(np.abs(q @ q.T), 0, 1))      # rotation angle of p^-1 q
        out.append(dict(beta0=float(b), max_dist_error=float(np.abs(so3 - circ).max()),
                        lift_end_dot_start=float(q[-1] @ q[0])))
    return out


def linking(curve, plane):
    """Linking number of a loop with the great circle orthogonal to the 2-plane `plane`."""
    z = curve @ plane.T
    ang = np.unwrap(np.arctan2(z[:, 1], z[:, 0]))
    return int(round((ang[-1] - ang[0]) / TWO_PI))


def gimbal_linking():
    s = np.linspace(0, TWO_PI, 2001)
    c = loop(s)
    e = np.eye(4)
    return dict(beta_0=linking(c, e[[1, 2]]), beta_pi=linking(c, e[[0, 3]]))


def gimbal_condition():
    b = np.linspace(.001, np.pi - .001, 400)
    return dict(beta=b.tolist(), cond=((1 + np.abs(np.cos(b))) / (1 - np.abs(np.cos(b)))).tolist())


def tori():
    """Area of the Euler torus beta = beta0 in the unit S^3: 2 pi^2 sin(beta0)."""
    out = []
    m = 96
    A, C = np.meshgrid(np.arange(m), np.arange(m), indexing="ij")
    f = lambda i, j: ((i % m) * m + j % m).ravel()
    F = np.concatenate([np.stack([f(A, C), f(A + 1, C), f(A + 1, C + 1)], 1),
                        np.stack([f(A, C), f(A + 1, C + 1), f(A, C + 1)], 1)])
    for b in np.linspace(.05, np.pi - .05, 25):
        V = quat(TWO_PI * (A + C) / m, b, TWO_PI * (A - C) / m).reshape(-1, 4)
        out.append(dict(beta0=float(b), area=float(areas(V, F, np.ones(3)).sum()),
                        exact=float(2 * np.pi ** 2 * np.sin(b))))
    return out


def squash_loop():
    """Ambient distance between antipodes of the loop: pi * min(l) / l1 of the loop's own arc."""
    out = []
    t = np.linspace(0, np.pi, 4001)
    for lam in ((1, 1.4, 1.2), (1, .7, 1), (1, .75, .75), (1, .6, 1.5)):
        ends, L = [], []
        for m in range(3):
            c = np.cos(t)[:, None] * L0 + np.sin(t)[:, None] * (R[m] @ L0)
            ends.append(float(np.linalg.norm(c[-1] + L0)))
            mid = normalize(c[1:] + c[:-1])
            L.append(float(np.linalg.norm(frame(mid, np.diff(c, axis=0)) * np.array(lam), axis=1).sum()))
        out.append(dict(lam=lam, all_reach_antipode=max(ends) < 1e-9, lengths=L))
    return out


def crofton(V, F, trials=3000, seed=1):
    """Intersections of a surface with random great circles.  Area = 2 pi x mean count."""
    r = np.random.default_rng(seed)
    P = V[F]
    cnt = np.zeros(trials, int)
    for i in range(trials):
        n = np.linalg.qr(r.normal(size=(4, 2)))[0]
        z = P @ n                               # circle = {z = 0}; count 0 in the projected triangle
        a, b, c = z[:, 0], z[:, 1], z[:, 2]
        x = lambda u, v: u[:, 0] * v[:, 1] - u[:, 1] * v[:, 0]
        s = np.stack([x(a, b), x(b, c), x(c, a)], 1)
        cnt[i] = int(((s > 0).all(1) | (s < 0).all(1)).sum())
    return cnt


def euler_chart_descent():
    """Same area descent on a bumpy hemisphere, in Euler coordinates and in quaternions.

    The page is turned so that a mesh vertex starts next to gimbal lock (every filling has to
    cross it: see gimbal_linking)."""
    phi = min(np.linspace(0, np.pi, 4001),
              key=lambda p: np.sin(euler(hemisphere(12, p)[0])[1]).min())
    V, F, rim = hemisphere(12, phi)
    inner = np.setdiff1d(np.arange(len(V)), rim)
    V = V.copy()
    V[inner] = normalize(V[inner] + .1 * np.sin(5 * V[inner] @ L0)[:, None] * (np.cos(phi) * E3 - np.sin(phi) * E2))
    a, b, c = euler(V)                       # slide the closest vertex to sin(beta) = 1e-3
    v = int(np.argmin(np.where(np.isin(np.arange(len(V)), rim), 9, np.sin(b))))
    V[v] = quat(a[v], 1e-3 if b[v] < 1.5 else np.pi - 1e-3, c[v])
    lam = np.ones(3)

    def grad_q(V):
        a, b, c = V[F[:, 0]], V[F[:, 1]], V[F[:, 2]]
        u, v = b - a, c - a
        uu, vv, uv = (u * u).sum(1), (v * v).sum(1), (u * v).sum(1)
        A = .5 * np.sqrt(np.maximum(uu * vv - uv ** 2, 1e-18))
        gu, gv = (vv[:, None] * u - uv[:, None] * v), (uu[:, None] * v - uv[:, None] * u)
        k = 1 / (4 * A)[:, None]
        G = np.zeros_like(V)
        np.add.at(G, F[:, 1], k * gu)
        np.add.at(G, F[:, 2], k * gv)
        np.add.at(G, F[:, 0], -k * (gu + gv))
        G -= (G * V).sum(1, keepdims=True) * V
        G[rim] = 0
        return G

    out = {}
    step, iters = .1, 500
    W, h = V.copy(), []
    for _ in range(iters):
        h.append(float(areas(W, F, lam).sum()))
        W = normalize(W - step * grad_q(W))
    out["quaternion"] = h
    # Riemannian gradient in the chart: x' = x - step * G^-1 dA/dx, then map back
    for name in ("euler (metric gradient)", "euler (raw gradient)"):
        out[name] = chart_run(V, F, rim, lam, grad_q, step, iters, "raw" in name)
    out["min_sin_beta_start"] = float(np.sin(euler(V)[1]).min())
    return out


def chart_run(V, F, rim, lam, grad_q, step, iters, raw):
    W, h = V.copy(), []
    a, b, c = euler(W)
    for _ in range(iters):
        W = quat(a, b, c)
        W[rim] = V[rim]
        h.append(float(areas(W, F, lam).sum()))
        g, e = grad_q(W), 1e-6
        Ja, Jb, Jc = (quat(a + e, b, c) - quat(a - e, b, c)) / (2 * e), (
            quat(a, b + e, c) - quat(a, b - e, c)) / (2 * e), (
            quat(a, b, c + e) - quat(a, b, c - e)) / (2 * e)
        da, db, dc = (Ja * g).sum(1), (Jb * g).sum(1), (Jc * g).sum(1)
        if raw:
            a, b, c = a - 4 * step * da, b - 4 * step * db, c - 4 * step * dc
            continue
        s2, cb = np.maximum(np.sin(b) ** 2, 1e-12), np.cos(b)
        a = a - step * 4 * (da - cb * dc) / s2
        b = b - step * 4 * db
        c = c - step * 4 * (dc - cb * da) / s2
    return h


def main():
    out = dict(metric=metric_tensor(), boundary=boundary(), linking=gimbal_linking(),
               condition=gimbal_condition(), tori=tori(), squash=squash_loop(),
               chart=euler_chart_descent())
    cr = {}
    for kind in ("disk", "handle2", "torus1", "crosscap"):
        V, F, rim = surface(kind, 12)
        c = crofton(V, F)
        cr[kind] = dict(counts=np.bincount(c).tolist(), mean=float(c.mean()),
                        area_over_2pi=float(areas(V, F, np.ones(3)).sum() / TWO_PI),
                        all_odd=bool((c % 2 == 1).all()))
    out["crofton"] = cr
    save_json("exact", out)
    for k in ("metric", "boundary", "linking", "squash", "crofton"):
        print(k, out[k])
    ch = out["chart"]
    print("chart", ch["min_sin_beta_start"],
          [(k, ch[k][0], min(ch[k]), ch[k][-1], max(ch[k])) for k in ch if "min" not in k])
    print("tori err", max(abs(t["area"] / t["exact"] - 1) for t in out["tori"]))


if __name__ == "__main__":
    main()
