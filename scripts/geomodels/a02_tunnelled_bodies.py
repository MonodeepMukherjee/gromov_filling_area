#!/usr/bin/env python3
"""Approach 2: centrally symmetric bodies in R^3 drilled by antipodal pairs of tunnels.

X = boundary of a body B = -B with 0 in its interior.  x -> -x is free on X and reverses its
orientation.  Tunnels avoiding 0 come in +- pairs, so genus(X) is even and chi(N) is odd:
exactly the topology of a filling.  p tunnel pairs <-> filling of genus p.  Random search over
ellipsoid axes, tunnel offsets, directions and radii.
"""
import numpy as np

from common import (BLUE, ORANGE, bound_line, components, displacement, euler, heron, marching,
                    path, plt_setup, rho, save_fig, save_json, steiner, surf3d)
import itertools


def grid(n, R=1.35):
    """Kuhn triangulation of [-R,R]^3, invariant under x -> -x."""
    g = np.arange(-n, n)
    base = np.stack(np.meshgrid(g, g, g, indexing="ij"), -1).reshape(-1, 3)
    m, T = 2 * n + 1, []
    for perm in itertools.permutations(range(3)):
        c = [base.copy()]
        for a in perm:
            q = c[-1].copy(); q[:, a] += 1; c.append(q)
        T.append(np.stack([(q + n) @ [m * m, m, 1] for q in c], 1))
    G = np.arange(-n, n + 1)
    P = np.stack(np.meshgrid(G, G, G, indexing="ij"), -1).reshape(-1, 3) * (R / n)
    return P, np.concatenate(T)


def body(P, axes, tun):
    """Implicit function, > 0 inside.  Each tunnel (offset vector c, direction u, radius r)."""
    f = 1 - np.linalg.norm(P / axes, axis=1)
    for c, u, r in tun:
        for s in (1, -1):
            q = P - s * c
            d = np.linalg.norm(q - np.outer(q @ u, u), axis=1) - r
            h = .06                                      # smooth minimum
            t = np.clip(.5 + .5 * (d - f) / h, 0, 1)
            f = d * (1 - t) + f * t - h * t * (1 - t)
        # smooth min is order dependent by O(h^2); symmetrised below
    return f


def measure(P, T, axes, tun, k=1):
    f = body(P, axes, tun)
    f = .5 * (f + f[::-1])                                # grid order: P[::-1] = -P
    f = f + 1e-9
    V, F = marching(P, T, f)
    if components(len(V), F) != 1:
        return None, None
    L = np.stack([np.linalg.norm(V[F[:, (a + 1) % 3]] - V[F[:, a]], axis=1) for a in range(3)], 1)
    L = np.maximum(L, 1e-9)
    from common import antipodal_perm
    tau = antipodal_perm(V)
    G, E = steiner(len(V), F, L, k)
    s, arg = displacement(G, tau, np.flatnonzero(np.arange(len(V)) < tau), net=48)
    A = heron(L).sum() / 2
    return dict(area_N=A, sys_rev=s, rho=rho(A, s), chi_X=int(euler(len(V), F)),
                axes=list(axes)), (V, F, G, tau, arg, E)


def rand_tunnel(rng):
    u = rng.normal(size=3); u /= np.linalg.norm(u)
    c = rng.normal(size=3); c -= (c @ u) * u
    r = rng.uniform(.09, .2)
    return c / np.linalg.norm(c) * rng.uniform(r + .12, .72), u, r


def main():
    P, T = grid(10)
    rng = np.random.default_rng(2)
    cal, _ = measure(P, T, np.ones(3), [])
    print("round sphere", cal, flush=True)
    rows, best = [], {}
    for p in (1, 2, 3):
        for _ in range(60):
            if p in best and rng.random() < .6:
                ax, tun = best[p][1]
                ax = np.clip(ax * np.exp(rng.normal(size=3) * .05), .7, 1.25)
                tun = [(c + (lambda w: w - (w @ u) * u)(rng.normal(size=3) * .05), u,
                        float(np.clip(r + rng.normal() * .02, .08, .25))) for c, u, r in tun]
            else:
                ax, tun = rng.uniform(.85, 1.2, 3), [rand_tunnel(rng) for _ in range(p)]
            r, mesh = measure(P, T, ax, tun)
            if r is None or r["chi_X"] < 2 - 8 * p or (r["chi_X"] // 2) % 2 == 0:
                continue
            g = (2 - r["chi_X"]) // 4
            r["genus_M"], r["tunnels"] = g, p
            rows.append(r)
            if g == p and (p not in best or r["rho"] < best[p][0]):
                best[p] = (r["rho"], (ax, tun), mesh, r)
        print(p, "pairs:", len([r for r in rows if r["tunnels"] == p]), "best",
              best[p][3] if p in best else None, flush=True)
    save_json("a02_tunnels", dict(calibration=cal, rows=rows))
    plt = plt_setup()
    fig = plt.figure(figsize=(12.5, 4))
    for i, p in enumerate((1, 2)):
        ax = fig.add_subplot(1, 3, i + 1, projection="3d")
        V, F, G, tau, arg, E = best[p][2]
        surf3d(ax, V, F, alpha=.55)
        pt = path(G, arg, tau[arg])
        X = np.array([V[q] if q < len(V) else V[E[q - len(V)]].mean(0) for q in pt])
        ax.plot(*(X * 1.02).T, color=ORANGE, lw=3, zorder=10)
        ax.set_title(f"Best body, filling genus {p}: ρ = {best[p][0]:.3f}\n"
                     "orange: shortest x → −x path")
    ax = fig.add_subplot(133)
    gs = sorted({r["genus_M"] for r in rows})
    for g in gs:
        q = np.array([r["rho"] for r in rows if r["genus_M"] == g])
        ax.scatter(g + rng.uniform(-.18, .18, len(q)), q, s=16, color=BLUE, alpha=.5, lw=0)
    bound_line(ax); ax.set_xticks(gs)
    ax.set_xlabel("genus of filling M"); ax.set_ylabel("ρ"); ax.set_ylim(.9, None)
    ax.set_title(f"{len(rows)} random and refined bodies")
    fig.tight_layout(); save_fig(fig, "a02_tunnels")


if __name__ == "__main__":
    main()
