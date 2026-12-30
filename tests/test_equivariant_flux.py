"""Checks for scripts/equivariant_flux: closed forms and surfaces for the distance map Phi."""
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "scripts", "equivariant_flux"))
import flux_claims  # noqa: E402
from flux_core import (PI, bivector, comass, gauge, hemisphere_ceiling, rim, rim_w,  # noqa: E402
                  sdp_comass, w_to_g)
from flux_field import Field, pairing  # noqa: E402
from flux_lower import OUT, solve  # noqa: E402
from flux_upper import area, disc, hemisphere_w  # noqa: E402
from flux_upper import solve as shrink  # noqa: E402

RNG = np.random.default_rng(0)


def load(name):
    return json.load(open(os.path.join(OUT, name)))


def test_rim_and_cube():
    s = RNG.uniform(0, 2 * PI, 200)
    for n in (2, 3, 4, 7):
        assert np.allclose(w_to_g(rim_w(n, s)), rim(n, s))
        assert np.allclose(rim_w(n, s + PI), -rim_w(n, s))
        assert abs(rim_w(n, s)).max() <= 1 + 1e-12
    # the corrected formula for Phi on the first rim edge, n = 3
    s = np.linspace(0, PI / 3, 9)
    want = np.stack([2 * s - PI, -PI / 3 - 2 * s, PI / 3 - 2 * s], 1)
    assert np.allclose(2 * rim(3, s) - PI, want)


def test_gauge_is_john_area():
    # against the multiplicative algorithm for the optimal weights
    for n in (3, 5):
        E = RNG.normal(size=(40, n, 2))
        lam = np.full((40, n), 1 / n)
        for _ in range(4000):
            M = np.einsum("mk,mka,mkb->mab", lam, E, E)
            lam *= np.einsum("mka,mab,mkb->mk", E, np.linalg.inv(M), E) / 2
        want = 2 * np.sqrt(np.linalg.det(np.einsum("mk,mka,mkb->mab", lam, E, E)))
        assert np.allclose(gauge(bivector(E), n), want, rtol=1e-3)
    A, B = RNG.normal(size=(2, 20000, 6))
    assert (gauge(A, 4) + gauge(B, 4) - gauge(A + B, 4)).min() > -1e-10


def test_comass_against_brute_force_and_sdp():
    for n in (3, 4):
        b = RNG.normal(size=(20, n * (n - 1) // 2))
        i, j = np.triu_indices(n, 1)
        t = RNG.uniform(0, 2 * PI, (200000, n))
        brute = (np.sin(t[:, j] - t[:, i]) @ b.T).max(0)
        v, _, up = comass(b, n)
        sdp = np.array([sdp_comass(x, n)[0] for x in b])
        assert (brute <= v + 1e-9).all() and (v - brute).max() < .2
        assert (v <= sdp + 1e-7).all() and (v <= up + 1e-9).all()


def test_two_points_gives_quarter_pi_squared():
    assert abs(solve(2, 2, log=False)["value"] - PI**2 / 2) < 1e-6
    assert abs(hemisphere_ceiling(2) - PI**2 / 2) < 1e-9


def test_both_sides_on_coarse_meshes():
    for n in (3, 4):
        lo = [solve(n, 2, log=False)["value"], load(f"lower_n{n}_N4_graded.json")["value"]]
        up = [shrink(n, m, iters=300)[0]["value"] for m in (4, 2)]
        assert lo[0] < lo[1] < min(up) and min(up) < shrink(n, 4, iters=1)[0]["hemisphere_mesh"]


def test_saved_forms_are_closed_and_admissible():
    for n, name in ((3, "lower_n3_N8_graded"), (4, "lower_n4_N4_graded")):
        F = Field(name)
        P, T, _ = disc(n, 8)
        w = hemisphere_w(n, P)
        v = w.copy()
        inner = P[:, 0] < PI / 2 - 1e-9
        v[inner] = np.clip(w[inner] + .15 * RNG.normal(size=(inner.sum(), n)), -1, 1)
        for x in (w, v):                 # two surfaces with one rim: the same integral
            flux, a = pairing(F, x, T, 10)
            assert abs(flux.sum() - F.value) < .02
            assert (flux <= a + 1e-6).all()


def test_saved_surfaces():
    for f, n in (("upper_n3_m32", 3), ("upper_n4_m16", 4)):
        d = np.load(os.path.join(OUT, f + ".npz"))
        w, T = d["w"], d["T"].astype(int)
        assert abs(area(w, T, n).sum() - load(f + ".json")["value"]) < 1e-9
        assert abs(w).max() <= 1 + 1e-12


def test_claims():
    p = flux_claims.parity()
    assert abs(sum(p["A*alpha=-alpha"])) < 1e-9 < abs(sum(p["A*alpha=+alpha"]))
    assert abs(flux_claims.cross_bound() - 6) < 1e-5
    s = np.array(flux_claims.singular_comass())
    assert np.allclose(s[:, 1] * s[:, 0]**2, s[0, 1])
    m = load("claims.json")["missing_origin"]
    assert m["lipschitz_margin"] > 0 > m["phi2_on_bump_rim_max"]
    m = flux_claims.missing_origin(.02)
    assert m["min_max_outside"] > .02 and m["phi2_on_bump_rim_max"] < 0
