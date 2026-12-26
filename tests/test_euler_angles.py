"""Checks for scripts/euler_angles: the facts that the write-up rests on."""
import importlib.util
import os

import numpy as np
import pytest

_PATH = os.path.join(os.path.dirname(__file__), "..", "scripts", "euler_angles", "core.py")
_SPEC = importlib.util.spec_from_file_location("euler_angles_core", _PATH)
core = importlib.util.module_from_spec(_SPEC)      # own name: other test files import a "core" too
_SPEC.loader.exec_module(core)

KINDS = {"disk": (1, True, 0), "handle1": (-1, True, 1), "handle2": (-3, True, 2),
         "handle3": (-5, True, 3), "torus1": (-1, True, 1), "torus2": (-3, True, 2),
         "klein": (-1, False, 2), "crosscap": (0, False, 1)}


def test_euler_round_trip_and_metric():
    rng = np.random.default_rng(0)
    q = core.normalize(rng.normal(size=(50, 4)))
    assert np.allclose(core.quat(*core.euler(q)), q)
    a, b, c, h = .7, 1.2, -.4, 1e-5
    x = np.array([a, b, c])
    J = np.stack([(core.quat(*(x + h * e)) - core.quat(*(x - h * e))) / (2 * h)
                  for e in np.eye(3)])
    G = np.array([[1, 0, np.cos(b)], [0, 1, 0], [np.cos(b), 0, 1]])
    assert np.allclose(4 * J @ J.T, G, atol=1e-8)


def test_loop_is_not_closed_after_one_turn():
    assert np.allclose(core.quat(2 * np.pi, 1., 0.), -core.quat(0., 1., 0.))
    s = np.linspace(0, 6, 20)
    assert np.allclose(core.loop(s), core.quat(2 * s, np.pi / 2, 0.))


def test_loop_velocity_is_a_principal_axis():
    s = np.linspace(0, 6, 20)
    v = (core.loop(s + 1e-6) - core.loop(s - 1e-6)) / 2e-6
    assert np.allclose(core.frame(core.loop(s), v), [-1, 0, 0], atol=1e-6)


@pytest.mark.parametrize("kind", KINDS)
def test_topology(kind):
    V, F, rim = core.surface(kind, 12)
    t = core.topology(F, rim)
    assert (t["chi"], t["orientable"], t["genus"]) == KINDS[kind]


def test_hemisphere_calibration():
    e = core.evaluate(*core.hemisphere(12), (1, 1, 1), times=1, k=3)
    assert abs(e["rho"] - 1) < 2e-3


@pytest.mark.parametrize("kind", ["disk", "handle2", "torus1", "klein"])
def test_great_circles_meet_every_filling_an_odd_number_of_times(kind):
    V, F, _ = core.surface(kind, 12)
    rng = np.random.default_rng(3)
    for _ in range(100):
        z = V[F] @ np.linalg.qr(rng.normal(size=(4, 2)))[0]
        x = np.stack([z[:, i, 0] * z[:, (i + 1) % 3, 1] - z[:, i, 1] * z[:, (i + 1) % 3, 0]
                      for i in range(3)], 1)
        assert ((x > 0).all(1) | (x < 0).all(1)).sum() % 2 == 1


def test_left_invariant_comparison():
    """Area >= min(l_i l_j) x round area, face by face."""
    V, F, _ = core.surface("handle1", 12)
    lam = np.array([1, .6, 1.7])
    r = core.areas(V, F, lam) / core.areas(V, F, np.ones(3))
    assert r.min() >= .6 - 1e-9 and r.max() <= 1.7 + 1e-9


def test_metric_swap_symmetry_of_pages():
    a = core.evaluate(*core.hemisphere(12, .3), (1, .6, 1.4), times=0, k=3)
    b = core.evaluate(*core.hemisphere(12, np.pi / 2 - .3), (1, 1.4, .6), times=0, k=3)
    assert abs(a["area"] - b["area"]) < 1e-6 and abs(a["m"] - b["m"]) < 1e-2
