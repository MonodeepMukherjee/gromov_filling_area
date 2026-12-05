"""Tests for the wallsystem engine (src/wallsystem.py) and the C enumerator."""

import os
import subprocess
import sys

import pytest

ROOT = os.path.join(os.path.dirname(__file__), "..")
sys.path.insert(0, os.path.join(ROOT, "src"))
from wallsystem import Diagram, analyze, circ, pseudoline_disk  # noqa: E402


@pytest.mark.parametrize("n", range(2, 9))
def test_pseudoline_disk_is_isometric_hemisphere(n):
    D = pseudoline_disk(n)
    A = analyze(D)
    assert A.valid and A.isometric and A.genus == 0
    assert D.area == n * (n - 1) // 2
    for a in range(2 * n):
        for b in range(2 * n):
            assert A.dist[a][b] == circ(a, b, 2 * n)


@pytest.mark.parametrize("n", range(3, 7))
def test_side_path_lemma_on_disk(n):
    # every antipodal wall of the hemisphere model has exactly n - 1 crossings
    D = pseudoline_disk(n)
    assert all(len(seq) == n - 1 for _, _, seq in D.arcs)


def test_euler_characteristic_flip_changes_genus():
    D = pseudoline_disk(4)
    E = D.copy()
    E.signs = {k: -v for k, v in E.signs.items()}
    A = analyze(E)
    assert A.valid and A.genus > 0 and not A.isometric


def test_disconnected_loop_is_invalid():
    # a closed wall crossing only itself, never meeting the arcs, is a separate surface
    D = Diagram(2, [[0, 2, [0]], [1, 3, [0]]], [[1, 1]], {0: 1, 1: 1})
    assert not analyze(D).valid


def test_c_enumerator_matches_n3():
    binp = os.path.join(ROOT, "build", "wallenum")
    os.makedirs(os.path.dirname(binp), exist_ok=True)
    subprocess.run(["cc", "-O3", "-o", binp, os.path.join(ROOT, "scripts", "wallenum.c")],
                   check=True)
    for prune in (0, 1, 2):
        out = subprocess.run([binp, "3", "3", "0", str(prune), "0", "3", "1", "4", "2", "5"],
                             capture_output=True, text=True, check=True).stdout.split()
        assert out[1] == "2" and out[3] == "0:2"  # pseudoline arrangement and mirror
