"""Tests for src/geodesic_integrator.py against exact flat-disk and hemisphere geodesics."""

import numpy as np
import pytest

import geodesic_integrator as gi


def christoffel_from_metric(metric, x, y, h=1e-5):
    """Gamma^i_jk = 1/2 g^il (d_j g_lk + d_k g_lj - d_l g_jk), by central differences."""

    def g(px, py):
        return np.exp(2.0 * metric.u(px, py)) * np.eye(2)

    dg = np.stack([
        (g(x + h, y) - g(x - h, y)) / (2 * h),
        (g(x, y + h) - g(x, y - h)) / (2 * h),
    ])  # dg[l, i, j] = d_l g_ij
    ginv = np.linalg.inv(g(x, y))
    lower = 0.5 * (np.einsum("jlk->ljk", dg) + np.einsum("klj->ljk", dg) - dg)
    return np.einsum("il,ljk->ijk", ginv, lower)


@pytest.mark.parametrize("metric", [gi.flat_disk(), gi.round_hemisphere()],
                         ids=lambda m: m.name)
def test_analytic_christoffel_matches_metric(metric):
    for x, y in [(0.0, 0.0), (0.3, -0.4), (-0.7, 0.5)]:
        np.testing.assert_allclose(metric.christoffel(x, y),
                                   christoffel_from_metric(metric, x, y), atol=1e-8)


def test_radial_metric_matches_hemisphere_factory():
    radial = gi.radial_metric("hemi", lambda r: np.log(2 / (1 + r * r)),
                              lambda r: -2 * r / (1 + r * r))
    hemi = gi.round_hemisphere()
    for p in [(0.2, 0.1), (-0.5, 0.6)]:
        np.testing.assert_allclose(radial.grad_u(*p), hemi.grad_u(*p), atol=1e-15)


@pytest.mark.parametrize("alpha", [0.0, 0.5, -1.0, 1.45])
def test_flat_chords(alpha):
    res = gi.boundary_geodesic(gi.flat_disk(), 0.7, alpha)
    assert res.hit_boundary and res.t_exit > 0
    assert res.length == pytest.approx(2 * np.cos(alpha), abs=1e-12)
    np.testing.assert_allclose(res.exit_point, gi.flat_exit_point(0.7, alpha), atol=1e-12)


@pytest.mark.parametrize("method", gi.METHODS)
@pytest.mark.parametrize("alpha", [0.0, 0.8, -1.3])
def test_hemisphere_half_great_circles(method, alpha):
    res = gi.boundary_geodesic(gi.round_hemisphere(), 2.1, alpha, method=method)
    assert res.hit_boundary
    assert res.length == pytest.approx(np.pi, abs=1e-9)
    np.testing.assert_allclose(res.exit_point, gi.hemisphere_exit_point(2.1, alpha),
                               atol=1e-9)
    assert res.speed_drift < 1e-9


def test_interior_launch_reaches_boundary_at_spherical_distance():
    # From the pole (origin) every geodesic reaches the equator after length pi/2;
    # from the stereographic point at polar angle psi, radially outward it is pi/2 - psi.
    hemi = gi.round_hemisphere()
    res = gi.shoot(hemi, [0.0, 0.0], [1.0, 2.0])
    assert res.length == pytest.approx(np.pi / 2, abs=1e-9)
    psi = 0.4
    r0 = np.tan(psi / 2)
    res = gi.shoot(hemi, [r0, 0.0], [1.0, 0.0])
    assert res.length == pytest.approx(np.pi / 2 - psi, abs=1e-9)


def test_rejects_tangent_launch_and_bad_method():
    with pytest.raises(ValueError):
        gi.boundary_geodesic(gi.flat_disk(), 0.0, np.pi / 2)
    with pytest.raises(ValueError):
        gi.shoot(gi.flat_disk(), [0, 0], [1, 0], method="RK45")


def test_benchmark_rows():
    rows = gi.benchmark(n_theta=2, alphas=(0.0, 0.7), methods=("DOP853",), verbose=False)
    assert {r["metric"] for r in rows} == {"flat disk", "round hemisphere"}
    for r in rows:
        assert r["max_length_err"] < 1e-9
        assert r["max_exit_err"] < 1e-9
