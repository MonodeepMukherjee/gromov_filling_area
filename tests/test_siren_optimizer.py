"""Tests for src/siren_optimizer.py: quadrature, grid Dijkstra, Danskin gradients."""

import jax
import jax.numpy as jnp
import numpy as np
import pytest

from siren_optimizer import (TWO_PI, Config, Problem, _pad, init_siren, optimize)


def _problem(base: str, n_grid: int = 32) -> Problem:
    return Problem(Config(n_grid=n_grid, n_sources=8, base=base))


def _base_params():
    """SIREN output exactly zero, so u = u_base."""
    return init_siren(jax.random.PRNGKey(0), hidden=16, depth=2, out_scale=0.0)


@pytest.mark.parametrize("base, exact", [("flat", np.pi), ("hemisphere", TWO_PI)])
def test_area_quadrature(base, exact):
    assert float(_problem(base).area(_base_params())) == pytest.approx(exact, rel=1e-5)


def test_flat_distances_bracket_euclidean_chords():
    prob = _problem("flat")
    g = prob.graph
    d = g.dijkstra(np.asarray(prob.edge_weights(_base_params()), np.float64),
                   return_paths=False)
    chord = 2.0 * np.sin(g.target / 2.0)
    assert np.all(d >= chord * (1 - 1e-6))    # polygonal paths are never shorter (f32)
    m = g.target > 0
    assert np.max(d[m] / chord[m]) < 1.06     # and only slightly longer


def test_path_lengths_match_dijkstra():
    prob = _problem("hemisphere")
    params = init_siren(jax.random.PRNGKey(1), hidden=16, depth=2, out_scale=0.1)
    g = prob.graph
    dist, (pids, eids) = g.dijkstra(np.asarray(prob.edge_weights(params), np.float64))
    pp, ee = _pad(pids, eids, g.n_pairs)
    d = np.asarray(prob.path_distances(params, pp, ee))
    np.testing.assert_allclose(d, dist, rtol=1e-5, atol=1e-6)


def test_danskin_gradient_of_scale():
    """u -> u + c0 scales every length by e^{c0}, so d(d)/d(c0) = d exactly."""
    prob = _problem("flat")
    params = _base_params()
    g = prob.graph
    _, (pids, eids) = g.dijkstra(np.asarray(prob.edge_weights(params), np.float64))
    pp, ee = _pad(pids, eids, g.n_pairs)
    f = lambda p: jnp.sum(prob.path_distances(p, pp, ee))
    val, grad = jax.value_and_grad(f)(params)
    assert float(grad["c0"]) == pytest.approx(float(val), rel=1e-5)


def test_hemisphere_is_nearly_feasible():
    ev = _problem("hemisphere").evaluate(_base_params())
    assert ev["area_norm"] == pytest.approx(TWO_PI, rel=0.03)
    assert ev["lambda"] <= 1.0 + 1e-6         # graph overestimates, never underestimates


def test_short_run_moves_flat_start_toward_feasibility():
    cfg = Config(n_grid=24, n_sources=8, hidden=16, depth=2, steps=120, lr=1e-2,
                 log_every=40, refresh=2)
    result, _, _ = optimize(cfg, verbose=False)
    ini, fin = result["initial"], result["final"]
    assert ini["area_norm"] == pytest.approx(np.pi**3 / 4, rel=0.05)
    assert fin["lambda"] < ini["lambda"]
    assert fin["area_norm"] < ini["area_norm"]


def test_basis_terms_evaluate_closed_form():
    from siren_optimizer import basis_apply, init_basis
    params = init_basis(_base_params(), radial_terms=2, harmonic_terms=2)
    params["radial"] = jnp.array([0.3, -0.2])
    params["harmonic"] = jnp.array([[0.1, 0.0], [0.0, 0.5]])
    x = jnp.array([[0.3, 0.4], [-0.5, 0.1], [0.0, 0.0]])
    r = np.linalg.norm(np.asarray(x), axis=1)
    th = np.arctan2(np.asarray(x)[:, 1], np.asarray(x)[:, 0])
    want = 0.3 * r**2 - 0.2 * r**4 + 0.1 * r * np.cos(th) + 0.5 * r**2 * np.sin(2 * th)
    np.testing.assert_allclose(np.asarray(basis_apply(params, x)), want, atol=1e-6)


def test_basis_coefficients_receive_gradients():
    prob = Problem(Config(n_grid=16, n_sources=8, base="flat"))
    from siren_optimizer import init_basis
    params = init_basis(_base_params(), radial_terms=1, harmonic_terms=1)
    grad = jax.grad(prob.area)(params)
    assert float(grad["radial"][0]) == pytest.approx(np.pi, rel=1e-4)  # 2 iint r^2 = pi
    np.testing.assert_allclose(np.asarray(grad["harmonic"]), 0.0, atol=1e-5)
