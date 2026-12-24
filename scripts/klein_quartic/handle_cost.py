"""The price of handles: exact inequalities, and their check on the Klein quartic.

M is an oriented filling of the circle of length 2 pi.  Glue the flat unit disc to M along arc
length; the result is a closed Riemann surface X with a coordinate w on the disc.  For an
orthonormal basis omega_j = (sum_m omega_{j,m} w^m) dw of its holomorphic one-forms put

    x_n = (pi/n) sum_j |omega_{j,n-1}|^2        (0 <= x_n < 1, all zero iff X is the sphere).

The harmonic function on X minus the centre with singularity Re(e^{-i theta} w^{-n}) shows that the
Dirichlet energy of the harmonic extension of cos n(t - theta), averaged over theta, is at least
pi n (1 + x_n)/(1 - x_n).  Distance functions of M are 1-Lipschitz with boundary values the
triangle wave, so averaging over base points gives

    Area(M) >= 14 zeta(3)/pi + (32/pi) sum_{n odd} x_n / (n^3 (1 - x_n)).

For the round hole |w| < s = tanh(r/2) at the centre of the 14-gon x_1 = pi B s^2 with
B = sum_j |omega_j(centre)|^2 known in closed form, and the energy itself equals
pi (1 + x_1)/(1 - x_1) up to terms of order s^14.

    python3 handle_cost.py        writes results/klein_quartic/handle_cost.json
"""
import json
import math

import numpy as np
from scipy.sparse.linalg import spsolve
from scipy.special import zeta

import conformal as cf
from lower_bound import lower_bound
from mesh import Mesh
from round_hole import OUT
from surface import PI

CLZ = 14 * zeta(3) / PI                                    # 5.3568, the constant without handles


def area_bound(x1):
    """The inequality above with only the first mode."""
    return CLZ + 32 / PI * x1 / (1 - x1)


# a filling cheaper than the hemisphere needs x_1 below this number
X_MAX = (2 * PI - CLZ) * PI / 32 / (1 + (2 * PI - CLZ) * PI / 32)


def excluded_radius(b):
    """Round holes of hyperbolic radius >= this cannot carry a filling of area < 2 pi."""
    return 2 * math.atanh(math.sqrt(X_MAX / PI / b))


def dirichlet(mesh, values):
    """Two-sided bounds for the Dirichlet energy with given boundary values.

    Upper: minimise over piecewise linear functions.  Lower: Dirichlet's dual principle over
    piecewise linear multivalued conjugate potentials."""
    lap = (mesh.Gf.T.multiply(mesh.W) @ mesh.Gf).tocsr()
    free = np.ones(mesh.nodes, bool)
    free[mesh.rim] = False
    f = np.zeros(mesh.nodes)
    f[mesh.rim] = values
    f[free] = spsolve(lap[free][:, free].tocsc(), -(lap[free][:, mesh.rim] @ values))
    up = f @ (lap @ f)
    lap = (mesh.Gd.T.multiply(mesh.W) @ mesh.Gd).tocsr()[1:][:, 1:]
    load = np.zeros(mesh.Gd.shape[1])
    load[mesh.rim] = (np.roll(values, 1) - np.roll(values, -1)) / 2
    return load[1:] @ spsolve(lap.tocsc(), load[1:]), up


def check_energy(k, r, n):
    """Energy of cos t divided by pi, against (1 + x)/(1 - x)."""
    m = Mesh(k, r, n, 0, n // 4)
    lo, up = (v / PI for v in dirichlet(m, np.cos(m.th)))
    x = PI * cf.bergman_at_centre(k) * math.tanh(r / 2) ** 2 if k > 1 else 0.
    return {"k": k, "r": r, "n": n, "x1": x, "fem_lower": lo, "fem_upper": up,
            "formula": (1 + x) / (1 - x)}


def slope(k, r, n, kind):
    """Certified (cost - 1)/s^2 at a small hole: circle data or the flat chord problem."""
    m = Mesh(k, r, n, 1 if kind == "circle" else 0, 4, half=True)
    val = lower_bound(m, 500, kind)[0] / (2 * PI if kind == "circle" else PI)
    return {"k": k, "r": r, "kind": kind, "bound": val,
            "slope": (val - 1) / math.tanh(r / 2) ** 2}


if __name__ == "__main__":
    out = {"x_max": X_MAX, "centres": {}, "energy": []}
    for k in (3, 5, 7):
        b = cf.bergman_at_centre(k)
        out["centres"][k] = {"B": b, "excluded_from_r": excluded_radius(b),
                             "small_hole_slope_bergman": 4 * PI * b}
    print(json.dumps(out, indent=1))
    for k in (3, 5, 7):
        for r in (.35, .82, 1.25):
            out["energy"].append(check_energy(k, r, 24))
            print(out["energy"][-1], flush=True)
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "handle_cost.json").write_text(json.dumps(out, indent=1) + "\n")
