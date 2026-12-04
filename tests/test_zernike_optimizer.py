"""Tests for src/zernike_optimizer.py: Zernike recurrences, analytic gradients, objective."""

from math import comb

import jax
import jax.numpy as jnp
import numpy as np
import pytest

from zernike_optimizer import (TWO_PI, Config, Problem, ZernikeField, optimize,
                               zernike_basis, zernike_indices)

N = 8
RNG = np.random.default_rng(0)
PTS = np.vstack([[[0.0, 0.0], [1.0, 0.0], [0.0, -1.0], [1e-9, 0.0]],
                 RNG.uniform(-0.7, 0.7, size=(40, 2))])


def _radial_closed_form(n: int, m: int, r: np.ndarray) -> np.ndarray:
    m = abs(m)
    return sum((-1) ** k * comb(n - k, k) * comb(n - 2 * k, (n - m) // 2 - k)
               * r ** (n - 2 * k) for k in range((n - m) // 2 + 1))


def _closed_form(x: np.ndarray) -> np.ndarray:
    r = np.hypot(x[:, 0], x[:, 1])
    th = np.arctan2(x[:, 1], x[:, 0])
    cols = []
    for n, m in zernike_indices(N):
        ang = np.cos(m * th) if m >= 0 else np.sin(-m * th)
        cols.append(_radial_closed_form(n, m, r) * ang)
    return np.stack(cols, axis=1)


def test_index_count_and_order():
    idx = zernike_indices(N)
    assert len(idx) == (N + 1) * (N + 2) // 2 == 45
    assert idx[:6] == [(0, 0), (1, -1), (1, 1), (2, -2), (2, 0), (2, 2)]


@pytest.mark.parametrize("xp", [np, jnp])
def test_values_match_closed_form(xp):
    Z = np.asarray(zernike_basis(xp.asarray(PTS), N, xp, with_grad=False))
    np.testing.assert_allclose(Z, _closed_form(PTS), atol=2e-5)


def test_values_bounded_and_one_on_boundary_for_cosine_terms():
    Z = zernike_basis(np.array([[1.0, 0.0]]), N, np, with_grad=False)[0]
    for (n, m), z in zip(zernike_indices(N), Z):
        assert z == pytest.approx(1.0 if m >= 0 else 0.0, abs=1e-12)


def test_orthogonality_on_disk():
    from siren_optimizer import disk_quadrature
    pts, w = disk_quadrature(32, 64)
    Z = zernike_basis(pts, N, np, with_grad=False)
    G = (Z * w[:, None]).T @ Z
    norms = np.array([np.pi / (2 * n + 2) * (2 if m == 0 else 1)
                      for n, m in zernike_indices(N)])
    np.testing.assert_allclose(G, np.diag(norms), atol=1e-10)


def test_recurrence_gradient_matches_autodiff():
    """The analytic grad (recurrences) equals jax.grad of the value in x."""
    def z_at(p):
        return zernike_basis(p[None], N, jnp, with_grad=False)[0]

    pts = jnp.asarray(PTS[4:])
    jac = jax.vmap(jax.jacfwd(z_at))(pts)            # (P, K, 2)
    _, (gx, gy) = zernike_basis(pts, N, jnp)
    np.testing.assert_allclose(np.asarray(gx), np.asarray(jac[..., 0]), atol=1e-4)
    np.testing.assert_allclose(np.asarray(gy), np.asarray(jac[..., 1]), atol=1e-4)


def test_numpy_gradient_matches_finite_differences_including_origin():
    h = 1e-6
    _, (gx, gy) = zernike_basis(PTS, N, np)
    zxp = zernike_basis(PTS + [h, 0], N, np, with_grad=False)
    zxm = zernike_basis(PTS - [h, 0], N, np, with_grad=False)
    zyp = zernike_basis(PTS + [0, h], N, np, with_grad=False)
    zym = zernike_basis(PTS - [0, h], N, np, with_grad=False)
    np.testing.assert_allclose(gx, (zxp - zxm) / (2 * h), atol=1e-6)
    np.testing.assert_allclose(gy, (zyp - zym) / (2 * h), atol=1e-6)


def test_field_gradient_includes_hemisphere_base():
    f = ZernikeField(N, "hemisphere")
    c = RNG.normal(scale=0.1, size=f.n_coeffs)
    x = PTS[5]
    gx, gy = f.grad_u(c, x, np)
    h = 1e-6
    fd = [(f.u(c, x + e, np) - f.u(c, x - e, np)) / (2 * h)
          for e in (np.array([h, 0]), np.array([0, h]))]
    assert (gx, gy) == pytest.approx(fd, abs=1e-6)


def _small(**kw) -> Config:
    base = dict(n_grid=24, n_sources=8, n_r=32, n_theta=64, shoot_thetas=4,
                shoot_alphas=5)
    return Config(**{**base, **kw})


@pytest.mark.parametrize("base, exact", [("flat", np.pi), ("hemisphere", TWO_PI)])
def test_area_at_zero_coefficients(base, exact):
    prob = Problem(_small(base=base))
    c = jnp.zeros(prob.field.n_coeffs)
    assert float(prob.area(c)) == pytest.approx(exact, rel=1e-5)
    assert float(prob.dirichlet(c)) == pytest.approx(0.0, abs=1e-12)


def test_area_gradient_of_piston_term():
    """dArea/dc_{0,0} = 2 Area, since Z_0^0 = 1 scales the metric by e^{2c}."""
    prob = Problem(_small(base="flat"))
    c = jnp.zeros(prob.field.n_coeffs)
    g = jax.grad(prob.area)(c)
    assert float(g[0]) == pytest.approx(2 * np.pi, rel=1e-5)


def test_dirichlet_energy_of_tilt():
    """u = Z_1^1 = x has iint |grad u|^2 = pi."""
    prob = Problem(_small(base="flat"))
    c = jnp.zeros(prob.field.n_coeffs).at[2].set(1.0)
    assert float(prob.dirichlet(c)) == pytest.approx(np.pi, rel=1e-5)


def test_hemisphere_graph_candidate_is_refuted_by_shooting():
    """On the graph the hemisphere looks slightly better than 2 pi; shooting refutes it."""
    prob = Problem(_small(base="hemisphere"))
    c = jnp.zeros(prob.field.n_coeffs)
    ev = prob.evaluate(c)
    assert ev["area_norm"] <= TWO_PI * (1 + 1e-6)
    ex = prob.shoot_check(c, ev["area"], ev["lambda"])
    assert ex["lambda_shoot"] == pytest.approx(1.0, abs=1e-6)
    assert ex["refuted"]


def test_short_run_logs_plots_and_refutes_candidates(tmp_path):
    """Force the candidate path with a loose threshold: every check logs a candidate,
    new bests are shoot-checked and plotted, and none survives (A_norm >= 2 pi)."""
    cfg = _small(base="hemisphere", steps=40, log_every=20, check_every=20,
                 init_scale=0.02, lr=1e-2, threshold=100.0, max_plots=2)
    result, c, _ = optimize(cfg, out_dir=tmp_path, plot=True, verbose=False)
    assert c.shape == (45,)
    lines = (tmp_path / "candidates.jsonl").read_text().splitlines()
    assert len(lines) == result["n_candidates"] == 3      # steps 0, 20 and final
    assert result["n_shoot_checked"] >= 1
    assert result["n_not_refuted"] == 0
    assert 1 <= len(list(tmp_path.glob("candidate_step*.png"))) <= 2
