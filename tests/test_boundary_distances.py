"""Tests for boundary distances in scripts/conformal_disk_sanity.py.

Two pipelines compute distances between points of S^1 for g = e^{2u(r)} |dz|^2:

  * RadialMetric (exact): a geodesic chord with Clairaut impact c spans angle theta(c) and has
    g-length L(c). Closed forms to check against:
      - hemisphere u = log(2 / (1 + r^2)): every chord is half a great circle, so
        theta(c) = pi and L(c) = pi for all c, and lambda = 1, A_norm = 2 pi;
      - flat disk u = 0: chords are straight lines at distance c from 0, so r* = c,
        theta(c) = 2 arccos(c), L(c) = 2 sqrt(1 - c^2), lambda = pi / 2, A_norm = pi^3 / 4;
      - scaling u -> u + log s multiplies L by s and leaves theta unchanged.
  * PolarGraph (Dijkstra cross-check): graph paths are genuine curves, so graph distance
    overestimates true distance; it must be a metric and close to the closed forms.
"""

import numpy as np
import pytest

from conformal_disk_sanity import (
    GRAPH_SPURIOUS,
    TWO_PI,
    PolarGraph,
    RadialMetric,
    area,
    evaluate,
    perturbed,
)

HEMI = perturbed([])


def flat(r: np.ndarray) -> np.ndarray:
    return np.zeros_like(np.asarray(r, dtype=float))


def scaled(u, s: float):
    return lambda r: u(r) + np.log(s)


IMPACTS = np.linspace(0.02, 0.98, 25)  # fractions of f(1)


# --- exact chord geometry --------------------------------------------------------------------

def test_hemisphere_chords_are_half_great_circles() -> None:
    m = RadialMetric(HEMI)
    theta, length = m.chords(IMPACTS * m.f1)
    np.testing.assert_allclose(theta, np.pi, rtol=1e-6)
    np.testing.assert_allclose(length, np.pi, rtol=1e-6)


def test_flat_chords_are_straight_lines() -> None:
    m = RadialMetric(flat)
    c = IMPACTS * m.f1
    theta, length = m.chords(c)
    np.testing.assert_allclose(theta, 2.0 * np.arccos(c), rtol=1e-6)
    np.testing.assert_allclose(length, 2.0 * np.sqrt(1.0 - c * c), rtol=1e-6)


def test_flat_turning_radius_is_impact() -> None:
    m = RadialMetric(flat)
    c = IMPACTS * m.f1
    np.testing.assert_allclose(m.turning_radius(c), c, atol=1e-9)


def test_hemisphere_turning_radius_inverts_f() -> None:
    m = RadialMetric(HEMI)
    c = IMPACTS * m.f1
    rs = m.turning_radius(c)
    np.testing.assert_allclose(2.0 * rs / (1.0 + rs * rs), c, atol=1e-9)


@pytest.mark.parametrize("s", [0.5, 2.0, 3.7])
def test_scaling_metric_scales_lengths_not_angles(s: float) -> None:
    base, big = RadialMetric(flat), RadialMetric(scaled(flat, s))
    t0, l0 = base.chords(IMPACTS * base.f1)
    t1, l1 = big.chords(IMPACTS * big.f1)  # same chords: impact scales with f
    np.testing.assert_allclose(t1, t0, rtol=1e-6)
    np.testing.assert_allclose(l1, s * l0, rtol=1e-6)


def test_chord_ratio_never_exceeds_scale() -> None:
    for u in (HEMI, flat, perturbed([0.1, -0.05, 0.02])):
        m = RadialMetric(u)
        lam, _ = m.scale()
        assert np.all(m.chord_ratio(IMPACTS * m.f1) <= lam * (1.0 + 1e-9))


# --- normalized area -------------------------------------------------------------------------

def test_hemisphere_normalized_area_is_two_pi() -> None:
    res = evaluate(HEMI)
    assert res["area"] == pytest.approx(TWO_PI, rel=1e-12)
    assert res["lambda"] == pytest.approx(1.0, rel=1e-6)
    assert res["area_norm"] == pytest.approx(TWO_PI, rel=1e-6)
    assert res["f_monotone"]


def test_flat_normalized_area_is_pi_cubed_over_four() -> None:
    res = evaluate(flat)
    assert res["area"] == pytest.approx(np.pi, rel=1e-12)
    assert res["lambda"] == pytest.approx(np.pi / 2.0, rel=1e-6)
    assert res["area_norm"] == pytest.approx(np.pi**3 / 4.0, rel=1e-6)


@pytest.mark.parametrize("s", [0.3, 1.0, 4.0])
def test_normalized_area_is_scale_invariant(s: float) -> None:
    u = perturbed([0.2, -0.1, 0.05])
    assert evaluate(scaled(u, s))["area_norm"] == pytest.approx(
        evaluate(u)["area_norm"], rel=1e-6)


@pytest.mark.parametrize("coeffs", [[0.1], [-0.1], [0.0, 0.2], [0.05, -0.03, 0.02],
                                    GRAPH_SPURIOUS])
def test_radial_perturbations_do_not_beat_hemisphere(coeffs) -> None:
    assert evaluate(perturbed(coeffs))["area_norm"] >= TWO_PI * (1.0 - 1e-6)


def test_area_matches_closed_form_for_scaled_flat() -> None:
    assert area(scaled(flat, 2.0)) == pytest.approx(4.0 * np.pi, rel=1e-12)


# --- Dijkstra graph cross-check --------------------------------------------------------------

def graph_distances(g: PolarGraph, u) -> np.ndarray:
    return g.boundary_distances(u)


@pytest.fixture(scope="module")
def graph() -> PolarGraph:
    return PolarGraph(20)


@pytest.fixture(scope="module")
def hemi_d(graph: PolarGraph) -> np.ndarray:
    return graph_distances(graph, HEMI)


def test_graph_boundary_on_unit_circle(graph: PolarGraph) -> None:
    np.testing.assert_allclose(np.linalg.norm(graph.pts[graph.bd], axis=1), 1.0, atol=1e-12)


def test_graph_distances_form_a_metric(graph: PolarGraph, hemi_d: np.ndarray) -> None:
    assert hemi_d.shape == (len(graph.src), len(graph.bd))
    assert np.all(np.isfinite(hemi_d)), "graph must be connected"
    rows = np.arange(len(graph.src))
    np.testing.assert_allclose(hemi_d[rows, graph.src], 0.0, atol=1e-12)
    sub = hemi_d[:, graph.src]
    np.testing.assert_allclose(sub, sub.T, rtol=1e-12, atol=1e-12)
    assert np.all(sub[:, None, :] <= sub[:, :, None] + sub[None, :, :] + 1e-10)


def test_graph_hemisphere_recovers_arc_length(graph: PolarGraph, hemi_d: np.ndarray) -> None:
    mask = graph.target > 0.1
    rel = hemi_d[mask] / graph.target[mask] - 1.0
    assert rel.min() > -1e-3  # only quadrature error can undershoot
    assert rel.max() < 0.05


def test_graph_flat_never_beats_chord(graph: PolarGraph) -> None:
    d = graph_distances(graph, flat)
    chord = 2.0 * np.sin(graph.target / 2.0)
    mask = graph.target > 0.1
    rel = d[mask] / chord[mask] - 1.0
    assert rel.min() > -1e-12  # straight lines are exact flat geodesics
    assert rel.max() < 0.05


def test_graph_distances_monotone_in_u(graph: PolarGraph, hemi_d: np.ndarray) -> None:
    bigger = graph_distances(graph, perturbed([0.3]))
    smaller = graph_distances(graph, perturbed([-0.2]))
    mask = graph.target > 0
    assert np.all(bigger[mask] > hemi_d[mask])
    ratio = smaller[mask] / hemi_d[mask]
    assert np.all(ratio <= 1.0 + 1e-12)
    assert np.all(ratio >= np.exp(-0.2) - 1e-12)  # delta u = -0.2 r^2 >= -0.2


def test_graph_area_norm_close_to_exact(graph: PolarGraph) -> None:
    assert graph.area_norm(HEMI) == pytest.approx(TWO_PI, rel=0.02)
    assert graph.area_norm(flat) == pytest.approx(np.pi**3 / 4.0, rel=0.02)


def test_graph_interior_error_is_small(graph: PolarGraph) -> None:
    eps = graph.interior_error()
    assert 0.0 <= eps < 0.05


def test_graph_refinement_reduces_hemisphere_error() -> None:
    errs = []
    for n in (10, 20, 30):
        g = PolarGraph(n)
        d = graph_distances(g, HEMI)
        mask = g.target > 0.1
        errs.append(np.max(np.abs(d[mask] / g.target[mask] - 1.0)))
    assert errs[2] < errs[0]
    assert errs[2] < 0.02


# --- reference values: disk areas and chordal distances on S^1 -------------------------------

def chordal(t: np.ndarray) -> np.ndarray:
    """Euclidean (chordal) distance between boundary points separated by arc length t."""
    return 2.0 * np.sin(np.asarray(t) / 2.0)


def test_flat_disk_area_is_pi() -> None:
    assert area(flat) == pytest.approx(np.pi, rel=1e-12)


def test_round_hemisphere_area_is_two_pi() -> None:
    assert area(HEMI) == pytest.approx(TWO_PI, rel=1e-12)


def test_flat_boundary_distance_is_chordal_distance() -> None:
    """In the flat disk the geodesic between p, q in S^1 spanning angle theta is the chord."""
    m = RadialMetric(flat)
    theta, length = m.chords(IMPACTS * m.f1)
    np.testing.assert_allclose(length, chordal(theta), rtol=1e-6)


def test_chordal_distance_matches_boundary_node_positions(graph: PolarGraph) -> None:
    p = graph.pts[graph.bd[graph.src]]
    q = graph.pts[graph.bd]
    euclid = np.linalg.norm(p[:, None, :] - q[None, :, :], axis=2)
    np.testing.assert_allclose(euclid, chordal(graph.target), atol=1e-12)


def test_arc_distance_on_s1_is_a_metric_bounded_by_pi(graph: PolarGraph) -> None:
    t = graph.target
    assert np.all((t >= 0.0) & (t <= np.pi + 1e-12))
    rows = np.arange(len(graph.src))
    np.testing.assert_allclose(t[rows, graph.src], 0.0, atol=1e-12)
    sub = t[:, graph.src]
    np.testing.assert_allclose(sub, sub.T, atol=1e-12)
    assert np.all(sub[:, None, :] <= sub[:, :, None] + sub[None, :, :] + 1e-12)


def test_chordal_distance_is_below_arc_and_tangent_at_zero() -> None:
    t = np.linspace(1e-3, np.pi, 200)
    assert np.all(chordal(t) < t)
    assert chordal(np.pi) == pytest.approx(2.0, rel=1e-15)  # antipodes: diameter
    assert chordal(1e-6) / 1e-6 == pytest.approx(1.0, rel=1e-9)
    assert np.max(t / chordal(t)) == pytest.approx(np.pi / 2.0, rel=1e-12)  # flat lambda
