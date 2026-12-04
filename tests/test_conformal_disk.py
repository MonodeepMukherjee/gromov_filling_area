"""Sanity tests for conformal disk fillings of the round circle of length 2 pi.

A metric g = lambda^2 (dx^2 + dy^2) on the closed unit disk D^2 is a filling of S^1 if
d_g(p, q) >= d_{S^1}(p, q) for all boundary points p, q. The round hemisphere,
lambda = 2 / (1 + r^2) in stereographic coordinates, is a filling with area 2 pi and
d_g = d_{S^1} on the boundary.

Exact boundary distances come from the Clairaut solver (RadialMetric) and graph distances
from the PolarGraph cross-check, both in scripts/conformal_disk_sanity.py.
"""

import sys
from pathlib import Path

import numpy as np
import pytest
from scipy.integrate import dblquad

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import conformal_disk_sanity as cds  # noqa: E402

HEMISPHERE = cds.perturbed([])  # c = 0 in u = u_hemi + sum c_k r^{2k}
MESH_TOL = 1e-3  # relative error of graph distances on a 20-ring mesh


def area_density_flat(x, y):
    return 1.0


def area_density_hemisphere(x, y):
    """sqrt(det g) = lambda^2 for g = lambda^2 delta, lambda = 2 / (1 + r^2)."""
    return (2.0 / (1.0 + x**2 + y**2)) ** 2


def compute_disk_area(area_density):
    r"""Area(D^2, g) = \iint_{D^2} \sqrt{\det g} \, dx \, dy."""
    area, _ = dblquad(
        lambda y, x: area_density(x, y),
        -1.0, 1.0,
        lambda x: -np.sqrt(max(0.0, 1.0 - x**2)),
        lambda x: np.sqrt(max(0.0, 1.0 - x**2)),
        epsabs=1e-9, epsrel=1e-9,
    )
    return area


@pytest.fixture(scope="module")
def mesh():
    return cds.PolarGraph(n_rings=20)


def boundary_ratio(mesh, coeffs):
    """d_g / d_{S^1} over all off-diagonal (source, boundary) pairs."""
    d = mesh.boundary_distances(cds.perturbed(coeffs))
    mask = mesh.target > 0
    return d[mask] / mesh.target[mask]


def test_flat_disk_area():
    assert compute_disk_area(area_density_flat) == pytest.approx(np.pi, rel=1e-6)


def test_hemisphere_area():
    assert compute_disk_area(area_density_hemisphere) == pytest.approx(2.0 * np.pi, rel=1e-6)


def test_hemisphere_area_matches_script_quadrature():
    assert cds.area(HEMISPHERE) == pytest.approx(
        compute_disk_area(area_density_hemisphere), rel=1e-9
    )


def test_mesh_boundary_lies_on_circle(mesh):
    radii = np.linalg.norm(mesh.pts[mesh.bd], axis=1)
    assert radii == pytest.approx(1.0, abs=1e-12)


def test_hemisphere_is_filling(mesh):
    """d_g >= d_{S^1} on the boundary (graph distances overestimate d_g)."""
    assert boundary_ratio(mesh, []).min() >= 1.0 - MESH_TOL


def test_hemisphere_is_isometric_on_boundary(mesh):
    """Equality case: boundary distances of the hemisphere equal d_{S^1}."""
    ratio = boundary_ratio(mesh, [])
    assert ratio == pytest.approx(1.0, rel=MESH_TOL)


def test_flat_disk_is_not_filling(mesh):
    """Flat disk: d = chord 2 sin(theta / 2) < theta; worst ratio 2 / pi at antipodes."""
    d = mesh.boundary_distances(lambda r: np.zeros_like(r))
    mask = mesh.target > 0
    ratio = d[mask] / mesh.target[mask]
    assert ratio.min() == pytest.approx(2.0 / np.pi, rel=MESH_TOL)


def test_shrunk_hemisphere_is_not_filling(mesh):
    """u = u_hemi - 0.3 r^2 shrinks the metric, so boundary distances drop below d_{S^1}."""
    shrunk = boundary_ratio(mesh, np.array([-0.3]))
    assert shrunk.min() < 1.0 - 10 * MESH_TOL


def test_normalized_area_of_hemisphere(mesh):
    """Scale-invariant area A * max(d_{S^1} / d_g)^2 recovers 2 pi."""
    assert mesh.area_norm(HEMISPHERE) == pytest.approx(2.0 * np.pi, rel=2 * MESH_TOL)
    assert cds.evaluate(HEMISPHERE)["area_norm"] == pytest.approx(2.0 * np.pi, rel=1e-12)


def test_graph_spurious_perturbation_is_rejected_by_exact_solver(mesh):
    """The graph scores this interior-shrinking perturbation below 2 pi; exactly it is above."""
    u = cds.perturbed(cds.GRAPH_SPURIOUS)
    assert cds.evaluate(u)["area_norm"] > 2.0 * np.pi * (1.0 + 1e-3)
