#!/usr/bin/env python3
"""Approach 3: hyperbolic metrics, glide-reflection systole.

N_k (k = 2g+1 odd) as a regular 2k-gon in H^2 with one-vertex side pairing, angle sum 2 pi.
Area(N) = 2 pi (k-2) by Gauss-Bonnet, so (*) says the shortest orientation-reversing geodesic
is at most pi sqrt(k-2).  Side pairings are matrices in O(2,1); an element with det = -1 is a
glide reflection with trace 2 cosh(l) - 1.  We enumerate words in the group out to the
displacement needed for the current best systole and sample gluing patterns.
"""
import math

import numpy as np

from common import (BLUE, INK2, ORANGE, PI, bound_line, plt_setup, rho, save_fig, save_json)


def rot(a):
    c, s = math.cos(a), math.sin(a)
    return np.array([[c, -s, 0], [s, c, 0], [0, 0, 1.]])


def boost(d):
    c, s = math.cosh(d), math.sinh(d)
    return np.array([[c, 0, s], [0, 1, 0], [s, 0, c]])


FX, FY = np.diag([-1., 1, 1]), np.diag([1., -1, 1])


def polygon(k):
    """Apothem and circumradius of the regular 2k-gon with angle sum 2 pi."""
    n = 2 * k
    ap = math.acosh(math.cos(PI / (2 * k)) / math.sin(PI / n))
    R = math.acosh(1 / (math.tan(PI / n) * math.tan(PI / (2 * k))))
    return ap, R


def gens(k, pairing):
    """pairing: list of (i, j, rev); rev=True is an orientation-reversing side pairing."""
    ap, R = polygon(k)
    out = []
    for i, j, rev in pairing:
        # frame at midpoint of side i (outward x-axis) -> frame at side j (inward x-axis)
        A = rot(PI * i / k) @ boost(ap)
        B = rot(PI * j / k) @ boost(ap)
        g = B @ (FX if rev else FX @ FY) @ np.linalg.inv(A)
        out += [g, np.linalg.inv(g)]
    return np.array(out)


def one_vertex(k, pairing):
    """Number of vertex classes of the glued polygon."""
    n = 2 * k
    par = list(range(n))

    def find(a):
        while par[a] != a:
            a = par[a]
        return a
    for i, j, rev in pairing:            # side i joins corners i, i+1
        a = (j, (j + 1) % n) if rev else ((j + 1) % n, j)
        for p, q in zip((i, (i + 1) % n), a):
            par[find(p)] = find(q)
    return len({find(a) for a in range(n)}) == 1


def random_pairing(k, rng):
    while True:
        p = rng.permutation(2 * k).reshape(-1, 2)
        pr = [(int(min(a)), int(max(a)), bool(r)) for a, r in zip(p, rng.random(k) < .6)]
        if any(r for *_, r in pr) and one_vertex(k, pr):
            return pr


def rev_systole(k, pairing, cap=60000, extra=0.):
    """Shortest glide reflection: search elements moving the centre by <= 2R + best."""
    G = gens(k, pairing)
    R = polygon(k)[1]
    det = np.sign(np.linalg.det(G))
    ell = lambda M: np.arccosh(np.maximum((np.trace(M, axis1=1, axis2=2) + 1) / 2, 1))
    best = ell(G[det < 0]).min()
    front, fd = np.eye(3)[None], np.ones(1)
    seen = {(0, 0, 1000)}
    total = 1
    while len(front) and total < cap:
        M = np.einsum("aij,bjk->abik", front, G).reshape(-1, 3, 3)
        d = np.multiply.outer(fd, det).ravel()
        ok = np.arccosh(np.maximum(M[:, 2, 2], 1)) <= 2 * R + best + extra
        M, d = M[ok], d[ok]
        key = np.round(M[:, :, 2] * 1000).astype(np.int64)
        keep = [i for i, t in enumerate(map(tuple, key)) if not (t in seen or seen.add(t))]
        front, fd = M[keep], d[keep]
        total += len(front)
        if (fd < 0).any():
            best = min(best, ell(front[fd < 0]).min())
    return float(best), total < cap


def main():
    rng = np.random.default_rng(0)
    rows, words = [], {}
    for k, count in ((3, 300), (5, 2200), (7, 500), (9, 150)):
        for _ in range(count):
            pr = random_pairing(k, rng)
            s, done = rev_systole(k, pr)
            rows.append(dict(k=k, genus_M=(k - 1) // 2, sys_rev=s, complete=done,
                             rho=rho(2 * PI * (k - 2), s)))
            if k not in words or s > words[k][0]:
                words[k] = (s, pr)
        q = [r for r in rows if r["k"] == k]
        b = min(q, key=lambda r: r["rho"])
        print(k, len(q), "best", b, "all searches complete:", all(r["complete"] for r in q),
              flush=True)
    checks = {}
    for k, (s, pr) in words.items():              # wider search guards against pruned prefixes
        checks[k] = rev_systole(k, pr, cap=400000, extra=1.)
        print("recheck", k, s, checks[k], flush=True)
    save_json("a03_hyperbolic", dict(rows=rows, recheck=checks, best={k: dict(sys=v[0], pairing=v[1])
                                                      for k, v in words.items()}))
    plt = plt_setup()
    fig, ax = plt.subplots(1, 3, figsize=(12.5, 4))
    k, pr = 5, words[5][1]
    r = math.tanh(polygon(k)[1] / 2)
    a = np.arange(2 * k) * PI / k - PI / (2 * k)
    ax[0].add_patch(plt.Circle((0, 0), 1, fill=False, color=INK2, lw=1))
    C = []
    for i in range(2 * k):
        p, q = [r * np.exp(1j * a[(i + e) % (2 * k)]) for e in (0, 1)]
        t = np.linspace(0, 1, 40) * abs((q - p) / (1 - np.conj(p) * q))
        w = t * (q - p) / (1 - np.conj(p) * q) / abs((q - p) / (1 - np.conj(p) * q))
        z = (w + p) / (1 + np.conj(p) * w)
        ax[0].plot(z.real, z.imag, color="#c2c2c2", lw=2)
        C.append(z[20])
    for i, j, rev in pr:
        t = np.linspace(0, 1, 30)
        z = (1 - t) ** 2 * C[i] + t ** 2 * C[j]
        ax[0].plot(z.real, z.imag, color=ORANGE if rev else BLUE, lw=2)
    ax[0].plot([], [], color=ORANGE, label="reversing pairing")
    ax[0].plot([], [], color=BLUE, label="preserving pairing")
    ax[0].legend(loc="upper center", bbox_to_anchor=(.5, 0), ncol=2)
    ax[0].set_aspect("equal"); ax[0].set_axis_off()
    ax[0].set_title("Best 10-gon gluing found: N₅ (genus-2 filling)")
    for k in (3, 5, 7, 9):
        q = np.array([r["rho"] for r in rows if r["k"] == k])
        ax[1].scatter((k - 1) // 2 + rng.uniform(-.2, .2, len(q)), q, s=8, color=BLUE, alpha=.35,
                      lw=0)
        ax[1].text((k - 1) // 2, q.min() / 1.12, f"min {q.min():.2f}", ha="center", va="top",
                   color=INK2)
    ax[1].set_yscale("log"); ax[1].set_ylim(.8, None); bound_line(ax[1])
    ax[1].set_xticks([1, 2, 3, 4]); ax[1].set_xlabel("genus of filling M")
    ax[1].set_ylabel("ρ (log scale)"); ax[1].set_title("Sampled gluings of regular 2k-gons")
    g = np.arange(1, 5)
    ax[2].plot(g, PI * np.sqrt(2 * g - 1), color=INK2, ls="--", label="needed to beat ρ = 1")
    ax[2].plot(g, [words[2 * i + 1][0] for i in g], color=BLUE, marker="o", ms=8,
               label="best found")
    ax[2].set_xticks(g); ax[2].set_ylim(0, None); ax[2].legend(loc="upper left")
    ax[2].set_xlabel("genus of filling M"); ax[2].set_ylabel("sys_rev")
    ax[2].set_title("Reversing systole falls far short")
    fig.tight_layout(); save_fig(fig, "a03_hyperbolic")


if __name__ == "__main__":
    main()
