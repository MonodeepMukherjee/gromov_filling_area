"""Tests for src/discrete_mesh_optimizer.py: mesh, Heron areas, Dijkstra/Danskin, optimizers."""

import numpy as np
import pytest

from discrete_mesh_optimizer import (
    TWO_PI, Config, Problem, boundary_distances, boundary_pairs, init_u, make_disk_mesh,
    optimize, total_area, triangle_slack)


@pytest.fixture(scope="module")
def mesh():
    return make_disk_mesh(n_boundary=24)


def test_mesh_structure(mesh):
    n_b = mesh.n_boundary
    # Euler characteristic of a disk: V - E + T = 1
    assert mesh.n_vertices - len(mesh.edges) + len(mesh.triangles) == 1
    assert np.allclose(np.linalg.norm(mesh.vertices[:n_b], axis=1), 1.0)
    assert np.all(np.linalg.norm(mesh.vertices[n_b:], axis=1) < 1.0)
    # no triangle has all three vertices on the boundary
    assert np.all((mesh.triangles >= n_b).any(axis=1))
    # all triangles CCW, and every boundary chord is a mesh edge
    p = mesh.vertices[mesh.triangles]
    e1, e2 = p[:, 1] - p[:, 0], p[:, 2] - p[:, 0]
    cross = e1[:, 0] * e2[:, 1] - e1[:, 1] * e2[:, 0]
    assert np.all(cross > 0)
    chords = {tuple(sorted((k, (k + 1) % n_b))) for k in range(n_b)}
    assert chords <= set(map(tuple, mesh.edges.tolist()))


def test_flat_area_is_boundary_polygon(mesh):
    n_b = mesh.n_boundary
    area, _ = total_area(mesh, init_u(mesh, "flat"))
    assert area == pytest.approx(0.5 * n_b * np.sin(TWO_PI / n_b), rel=1e-12)


def test_constant_u_scales_area(mesh):
    a0, _ = total_area(mesh, np.zeros(mesh.n_vertices))
    a1, g1 = total_area(mesh, np.full(mesh.n_vertices, 0.3))
    assert a1 == pytest.approx(np.exp(0.6) * a0, rel=1e-12)
    # Euler: d/dc Area(u + c) = 2 Area
    assert g1.sum() == pytest.approx(2.0 * a1, rel=1e-10)


def test_hemisphere_area_near_two_pi():
    m = make_disk_mesh(n_boundary=48)
    area, _ = total_area(m, init_u(m, "hemisphere"))
    assert area == pytest.approx(TWO_PI, rel=0.02)


def _fd_check(f, u, analytic, n_dirs=5, h=1e-6, rtol=1e-5):
    rng = np.random.default_rng(0)
    for _ in range(n_dirs):
        v = rng.standard_normal(u.shape)
        fd = (f(u + h * v) - f(u - h * v)) / (2 * h)
        assert np.allclose(fd, analytic @ v, rtol=rtol, atol=1e-8)


def test_area_gradient(mesh):
    u = init_u(mesh, "hemisphere") + 0.1 * np.random.default_rng(1).standard_normal(
        mesh.n_vertices)
    _, g = total_area(mesh, u)
    _fd_check(lambda x: total_area(mesh, x)[0], u, g)


def test_slack_jacobian(mesh):
    u = 0.1 * np.random.default_rng(2).standard_normal(mesh.n_vertices)
    _, j = triangle_slack(mesh, u)
    _fd_check(lambda x: triangle_slack(mesh, x)[0], u, j)


def test_distance_jacobian_danskin(mesh):
    pairs = boundary_pairs(mesh)
    u = 0.1 * np.random.default_rng(3).standard_normal(mesh.n_vertices)
    d, j = boundary_distances(mesh, pairs, u)
    # u -> u + c scales every edge, hence every path, by e^c: J @ 1 = d.
    assert np.allclose(j.sum(axis=1), d, rtol=1e-12)
    # Tiny perturbations do not change generic shortest paths.
    _fd_check(lambda x: boundary_distances(mesh, pairs, x, with_jac=False)[0], u, j,
              h=1e-8, rtol=1e-4)


def test_flat_distances_bracket_chords(mesh):
    pairs = boundary_pairs(mesh)
    d, _ = boundary_distances(mesh, pairs, np.zeros(mesh.n_vertices), with_jac=False)
    chord = 2.0 * np.sin(pairs.target / 2.0)
    assert np.all(d >= chord - 1e-12)
    assert np.all(d <= pairs.target * 1.25)


@pytest.mark.parametrize("method", ["SLSQP", "L-BFGS-B"])
def test_optimizer_reaches_near_feasible_filling(method):
    cfg = Config(n_boundary=16, init="flat", method=method, maxiter=100, stages=4)
    _, u, out = optimize(cfg, verbose=False)
    fin = out["final"]
    # Flat disk is infeasible (chords < arcs); the optimizer must fix that.
    assert out["init"]["min_dist_ratio"] < 0.7
    assert fin["min_dist_ratio"] > 0.95
    assert fin["invalid_triangles"] == 0
    # Sane band only. Values below 1 are the known edge-graph artifact (graph paths
    # overestimate distances), not a filling with area below 2 pi; see the module docstring.
    assert 0.4 < fin["area_normalized_over_2pi"] < 1.3
    assert np.all(np.isfinite(u))


def test_problem_cache_reuses_dijkstra(mesh):
    prob = Problem(mesh, Config())
    u = np.zeros(mesh.n_vertices)
    prob.dist_con(u)
    prob.dist_con_jac(u)
    assert prob.n_evals == 1
