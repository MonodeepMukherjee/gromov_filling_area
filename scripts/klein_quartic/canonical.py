"""Cost of the canonical metrics on the punctured surfaces, and of radial rescalings.

Every metric is restricted to the complement of the round hole of hyperbolic radius r and scaled
until no boundary pair has a shortcut; cost = area / 2 pi (the hemisphere costs 1).

    hyperbolic     curvature -1 (exact formula, round_hole.py)
    Bergman        sum |omega_j|^2 over orthonormal holomorphic one-forms
    Calabi flat    56 equilateral triangles, cone angle 7 pi/3 at the 24 flexes (Klein only)
    collar         hyperbolic metric times the best function of the distance to the puncture

    python3 canonical.py K R [R ...]      appends to results/klein_quartic/canonical.json
"""
import json
import math
import sys

import numpy as np

import conformal as cf
from geodesics import Geodesics, cost
from mesh import Mesh
from round_hole import OUT, cost_at
from surface import RC
from upper_bound import CuttingPlanes, audit


def fields(mesh):
    """Ratio to the hyperbolic density at the corners and edge midpoints of the wedge triangles."""
    w = mesh.w[mesh.tri]
    h = np.stack([1 + np.abs(w) ** 2, 2 * w.real, 2 * w.imag]) / (1 - np.abs(w) ** 2)
    m = np.stack([h[:, :, 1] + h[:, :, 2], h[:, :, 2] + h[:, :, 0], h[:, :, 0] + h[:, :, 1]], 2)
    m /= np.sqrt(m[0] ** 2 - m[1] ** 2 - m[2] ** 2)
    pts = np.concatenate([w, (m[1] + 1j * m[2]) / (1 + m[0])], 1)
    x, res = cf.x_of_w(pts.ravel())
    assert res < 1e-9
    x = x.reshape(pts.shape)
    x = np.where(~np.isfinite(x) | (np.abs(x) > 1e12), 1e12j, x)       # corner B is x = infinity
    x = np.where(np.abs(1 - x) < 1e-12, 1 + 1e-12j, x)                 # corner A is x = 1
    hyp = cf.hyperbolic(x)
    out = {"Bergman": cf.bergman(x, mesh.k) / hyp}
    if mesh.k == 5:
        out["Calabi flat"] = cf.calabi(x) / hyp
    return out


def radial_basis(mesh, knots):
    """Hat functions of the distance to the puncture."""
    d = 2 * np.arctanh(np.abs(mesh.w))
    return np.stack([np.interp(d, knots, e) for e in np.eye(len(knots))], 1)


def collar(mesh, seconds=20, p=10):
    """Best radial rescaling psi(d); returns the audited cost, the knots and the profile."""
    r = mesh.r
    knots = r + (RC - r) * np.linspace(0, 1, p) ** 1.5
    basis = radial_basis(mesh, knots)
    cp = CuttingPlanes(mesh, 5, basis)
    psi, _ = cp.run(np.full(mesh.nv, 1 / math.sinh(r)), seconds, mix=.5, gap=1e-3)
    val, lam = audit(mesh, psi)
    return val, knots, np.linalg.lstsq(basis, psi / lam, rcond=None)[0]


def row(k, r, seconds=20):
    geo = Geodesics(Mesh(k, r, 16, 1, 2), 5)
    out = {"k": k, "r": r, "hyperbolic": cost_at(k, 0, r)[0]}
    for name, f in fields(geo.mesh).items():
        out[name] = cost(geo, f)[0]
    if seconds:
        val, knots, prof = collar(Mesh(k, r, 12, 1, 2), seconds)
        out["collar"] = val
        out["collar_profile"] = [knots.round(4).tolist(), prof.round(4).tolist()]
    return out


if __name__ == "__main__":
    path, k = OUT / "canonical.json", int(sys.argv[1])
    seconds = 20 if k != 5 else 40
    for r in map(float, sys.argv[2:]):
        e = row(k, r, seconds)
        print({a: b if not isinstance(b, float) else round(b, 4) for a, b in e.items()}, flush=True)
        rows = json.loads(path.read_text()) if path.exists() else []
        rows = [x for x in rows if (x["k"], x["r"]) != (k, r)] + [e]
        rows.sort(key=lambda x: (x["k"], x["r"]))
        path.write_text("[\n" + ",\n".join(json.dumps(x, default=float) for x in rows) + "\n]\n")
