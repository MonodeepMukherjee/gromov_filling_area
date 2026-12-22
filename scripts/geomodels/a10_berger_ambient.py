#!/usr/bin/env python3
"""Approach 10: change the ambient space -- odd surfaces in Berger spheres and ellipsoids.

On the round S^3 the Crofton formula forces rho >= 1 (approach 1).  Squash S^3 along the Hopf
fibres by t (Berger metric), or replace it by a centrally symmetric ellipsoid: Crofton is gone,
-1 is still a free isometry and odd zero sets still have the topology of fillings.  sys_rev is
the INTRINSIC one of the surface, so anisotropy may help.  For every ambient metric we compare
the linear (genus 0) surfaces with cubic ones, including the Lawson-type genus-4 cover.
"""
import numpy as np

from a01_odd_quadrics_s3 import lawson, s3_tets, surface
from common import AQUA, BLUE, INK2, ORANGE, bound_line, plt_setup, save_fig, save_json

J = np.array([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0.]])


def berger(t):
    def metric(V, F, d):
        out = []
        for e in range(3):
            a, b = V[F[:, e]], V[F[:, (e + 1) % 3]]
            mid = (a + b) / np.linalg.norm(a + b, axis=1, keepdims=True)
            v = np.sum(d[:, e] * (mid @ J.T), 1)
            c2 = np.sum(d[:, e] ** 2, 1)
            out.append(np.sqrt(np.maximum(c2 + (t * t - 1) * v * v, 1e-20)))
        return np.stack(out, 1)
    return metric


def ellipsoid(ax):
    return lambda V, F, d: np.linalg.norm(d * np.asarray(ax), axis=2)


def main():
    P, T = s3_tets(4)
    L3 = lawson(3)
    lin1, lin2 = np.array([1, 0, 0, 0.]), np.array([.6, 0, .8, 0])
    fam = {"linear": lambda p: p @ lin1,
           "Lawson cubic": L3,
           "linear + cubic": lambda p: .5 * (p @ lin2) + .5 * L3(p)}
    B, E = [], []
    for t in (.4, .55, .7, .85, 1, 1.2, 1.5):
        for n, f in fam.items():
            r, _ = surface(P, T, f, 1, berger(t))
            B.append(dict(t=t, family=n, **r))
        print("Berger", t, [(b["family"], round(b["rho"], 4), b["genus_X"]) for b in B[-3:]],
              flush=True)
    rng = np.random.default_rng(3)
    for i in range(18):
        ax = np.exp(rng.uniform(-.45, .45, 4))
        for n, f in fam.items():
            r, _ = surface(P, T, f, 1, ellipsoid(ax))
            E.append(dict(axes=ax.tolist(), family=n, aniso=float(ax.max() / ax.min()), **r))
    for n in fam:
        q = [r for r in E if r["family"] == n]
        print("ellipsoids", n, "min rho", min(r["rho"] for r in q), flush=True)
    save_json("a10_berger", dict(berger=B, ellipsoids=E))
    plt = plt_setup()
    fig, ax = plt.subplots(1, 2, figsize=(11.5, 4.2))
    st = {"linear": (BLUE, "o", "linear (filling genus 0)"),
          "Lawson cubic": (ORANGE, "s", "Lawson cubic (genus 2)"),
          "linear + cubic": (AQUA, "^", "linear + cubic")}
    for n, (c, mk, lab) in st.items():
        q = [r for r in B if r["family"] == n]
        ax[0].plot([r["t"] for r in q], [r["rho"] for r in q], color=c, marker=mk, ms=7,
                   label=lab)
        q = [r for r in E if r["family"] == n]
        ax[1].scatter([r["aniso"] for r in q], [r["rho"] for r in q], s=45, color=c, marker=mk,
                      edgecolor="#ffffff", label=lab)
    for a in ax:
        a.set_yscale("log"); bound_line(a); a.set_ylabel("ρ (log scale)")
    ax[0].legend(loc="upper center", ncol=1)
    ax[0].set_xlabel("Hopf fibre scale t (1 = round)")
    ax[0].set_title("Berger spheres"); ax[1].set_title("Random 3-ellipsoids")
    ax[1].set_xlabel("longest / shortest axis")
    fig.tight_layout(); save_fig(fig, "a10_berger")


if __name__ == "__main__":
    main()
