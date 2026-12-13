#!/usr/bin/env python3
"""Tensor sweep companion to GromovFillingArea/TensorAreaCalibration.lean.

Illustrative numerics only (small, block-free sizes; RAM-safe on the 8 GB host):
  (a) genus 0..9 model fillings: area vs. HM-of-eigenvalue lower bound and the
      Gauss-Bonnet budget 2*pi*(1-2g) for the boundary geodesic curvature;
  (b) trace-free Hopf tensor and Gauss curvature K = R_1212 / det g on a
      hemisphere-type genus-0 filling and a bumped genus-2-like chart;
  (c) min-cut weight across boundary bipartitions of a discretized S^1(2*pi)
      in a planar grid network (Ryu-Takayanagi-style area law).
Nothing here is a proof; figures carry no claim beyond the plotted model data.
"""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

OUT = os.path.join(os.path.dirname(__file__), "..", "docs", "figures")
TWO_PI = 2 * np.pi
rng = np.random.default_rng(0)


def metric_field(x, y, genus):
    """Positive-definite metric on the unit-disk chart with random genus-like bumps."""
    g11 = np.ones_like(x)
    g22 = np.ones_like(x)
    g12 = np.zeros_like(x)
    r2 = x**2 + y**2
    conf = 4.0 / (1.0 + r2) ** 2          # hemisphere conformal factor
    for _ in range(genus):
        cx, cy = rng.uniform(-0.5, 0.5, 2)
        s = 0.12 + 0.05 * rng.random()
        b = np.exp(-((x - cx) ** 2 + (y - cy) ** 2) / (2 * s * s))
        g11 = g11 + 0.8 * b
        g12 = g12 + 0.4 * b * rng.uniform(-1, 1)
    return conf * g11, conf * g12, conf * g22


def gauss_curvature(g11, g22, h):
    """K of the conformal part lambda = sqrt(det g): K = -Lap(log lambda) / (2 lambda)."""
    lam = np.sqrt(np.maximum(g11 * g22, 1e-12))
    ll = np.log(lam)
    lap = (np.roll(ll, 1, 0) + np.roll(ll, -1, 0) + np.roll(ll, 1, 1)
           + np.roll(ll, -1, 1) - 4 * ll) / h**2
    return -lap / (2 * lam)


def fig_a():
    n = 161
    xs = np.linspace(-1, 1, n)
    h = xs[1] - xs[0]
    X, Y = np.meshgrid(xs, xs)
    mask = X**2 + Y**2 <= 1
    gs = np.arange(10)
    area, hm, gb = [], [], []
    for g in gs:
        g11, g12, g22 = metric_field(X, Y, g)
        det = g11 * g22 - g12**2
        tr = g11 + g22
        area.append(np.sum(np.sqrt(det)[mask]) * h * h)
        hm.append(np.sum((2 * det / tr)[mask]) * h * h)
        gb.append(TWO_PI * (1 - 2 * g))
    fig, ax = plt.subplots(figsize=(7, 4.2))
    ax.plot(gs, area, "o-", label=r"model area $\int\sqrt{\det g}$")
    ax.plot(gs, hm, "s--", label=r"HM bound $\int 2\det g/\mathrm{tr}\,g$")
    ax.plot(gs, gb, "^:", label=r"$K\leq0$ budget: $\int k_g\geq 2\pi(1-2g)$")
    ax.axhline(TWO_PI, color="k", lw=1, label=r"$2\pi$")
    ax.set_xlabel("genus g")
    ax.set_ylabel("value")
    ax.set_title("Metric-tensor area bounds on model fillings (illustrative)")
    ax.legend(fontsize=8)
    fig.tight_layout()
    fig.savefig(os.path.join(OUT, "tensor_metric_determinant_bounds_g0_9.png"), dpi=300)
    plt.close(fig)


def fig_b():
    n = 121
    xs = np.linspace(-1, 1, n)
    h = xs[1] - xs[0]
    X, Y = np.meshgrid(xs, xs)
    mask = X**2 + Y**2 <= 1
    fig, axes = plt.subplots(2, 2, figsize=(9, 8))
    for row, g in enumerate([0, 2]):
        g11, g12, g22 = metric_field(X, Y, g)
        T1, T2 = (g11 - g22) / 2, -g12
        tn = np.where(mask, np.hypot(T1, T2), np.nan)
        K = np.where(mask, gauss_curvature(g11, g22, h), np.nan)
        a = axes[row, 0]
        im = a.imshow(tn, extent=[-1, 1, -1, 1], origin="lower", cmap="viridis")
        th = 0.5 * np.arctan2(T2, T1)
        s = slice(None, None, 10)
        a.quiver(X[s, s], Y[s, s], np.cos(th)[s, s], np.sin(th)[s, s],
                 headwidth=0, pivot="mid", color="w", scale=25)
        a.set_title(f"genus {g}: |T| and principal axes")
        fig.colorbar(im, ax=a, fraction=0.046)
        b = axes[row, 1]
        vmax = np.nanpercentile(np.abs(K), 98)
        im = b.imshow(K, extent=[-1, 1, -1, 1], origin="lower", cmap="RdBu_r",
                      vmin=-vmax, vmax=vmax)
        b.set_title(f"genus {g}: Gauss curvature K")
        fig.colorbar(im, ax=b, fraction=0.046)
    fig.tight_layout()
    fig.savefig(os.path.join(OUT, "stress_energy_hopf_tensor_field.png"), dpi=300)
    plt.close(fig)


def fig_c():
    m = 24                                   # boundary vertices on S^1(2*pi)
    R = 8
    idx = {(r, k): (r - 1) * m + k for r in range(1, R + 1) for k in range(m)}
    c, S, T = R * m, R * m + 1, R * m + 2
    edges = []
    for r in range(1, R + 1):
        for k in range(m):
            edges.append((idx[(r, k)], idx[(r, (k + 1) % m)], TWO_PI * (r / R) / m))
            if r > 1:
                edges.append((idx[(r, k)], idx[(r - 1, k)], TWO_PI / (4 * R)))
    for k in range(m):
        edges.append((idx[(1, k)], c, 1e3))
    scale = 1e6
    sizes, cuts = [], []
    for L in range(1, m):
        e2 = edges + [(S if k < L else T, idx[(R, k)], 1e3) for k in range(m)]
        rows, cols, caps = [], [], []
        for u, v, w in e2:
            q = int(round(w * scale))
            rows += [u, v]; cols += [v, u]; caps += [q, q]
        A = csr_matrix((np.array(caps, dtype=np.int32), (rows, cols)), shape=(T + 1, T + 1))
        val = maximum_flow(A, S, T).flow_value / scale
        sizes.append(TWO_PI * L / m)
        cuts.append(val)
    fig, ax = plt.subplots(figsize=(7, 4.2))
    ax.plot(sizes, cuts, "o-", label="min-cut weight (grid network)")
    ax.axvline(np.pi, color="gray", ls=":", label=r"antipodal split (arc $\pi$)")
    ax.set_xlabel("boundary region arc length")
    ax.set_ylabel("min-cut weight")
    ax.set_title("Tensor-network minimal cuts across S^1(2π) bipartitions (model)")
    ax.legend(fontsize=8)
    fig.tight_layout()
    fig.savefig(os.path.join(OUT, "tensor_network_cut_area_law.png"), dpi=300)
    plt.close(fig)


if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    fig_a()
    fig_b()
    fig_c()
    print("wrote 3 figures to", os.path.abspath(OUT))
