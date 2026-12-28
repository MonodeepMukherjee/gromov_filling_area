"""The Bolza surface and its relatives as one regular hyperbolic octagon with different gluings.

The regular octagon with interior angles pi/4 has hyperbolic area 4 pi.  Side s is glued to side
partner[s] by an orientation-preserving isometry:

    sphere    s ~ s + 1 (s odd)      genus 0, control: the true least cost is 1
    torus     s ~ s + 3 (s odd)      genus 1, control: the least cost is >= 1 (BCIK 2005)
    bolza     s ~ s + 4              genus 2, the Bolza curve y^2 = x^5 - x
    chain, twist, slide              genus 2, the other one-vertex gluings up to dihedral symmetry

Same polygon, same hole, same area; only the gluing changes.  The mirror lines through the centre
cut the octagon into 8 triangles O A B with angles pi/4, pi/8, pi/8.  The upper half plane x maps to
one of them with x = 0, 1, infinity at O, A, B, and to the flat triangle with angles pi/4, 3pi/8,
3pi/8.  So the flat regular octagon with the same gluing is conformal to the hyperbolic surface.

    python3 octagon.py        checks: gluings, conformal maps, exact constants
"""
import math
import sys
from pathlib import Path

import numpy as np
from scipy.special import gamma as G

ROOT = Path(__file__).resolve().parents[2]
OUT, FIG = ROOT / "results" / "bolza", ROOT / "visualizations" / "bolza"
sys.path.append(str(ROOT / "scripts" / "klein_quartic"))
from conformal import _pwc, hyp2f1, pw  # noqa: E402

PI = math.pi
AP = math.acosh(1 + math.sqrt(2))                          # centre to side
RC = math.acosh(3 + 2 * math.sqrt(2))                      # centre to corner
RIN, TC = math.tanh(AP / 2), math.tanh(RC / 2)             # RIN^2 = sqrt 2 - 1

GLUE = {
    "sphere": (7, 2, 1, 4, 3, 6, 5, 0),
    "torus": (5, 4, 7, 6, 1, 0, 3, 2),
    "bolza": (4, 5, 6, 7, 0, 1, 2, 3),
}
SYMMETRIC = ("sphere", "torus", "bolza")                   # symmetry acts transitively on wedges


# ------------------------------------------------------------------------------ gluings
def corner_classes(p):
    par = list(range(8))                                   # corner c is the start of side c

    def find(a):
        while par[a] != a:
            a = par[a]
        return a
    for s in range(8):
        par[find(s)] = find((p[s] + 1) % 8)                # start of s = end of its partner
    return len({find(a) for a in range(8)})


def genus(p):
    return (2 - (corner_classes(p) - 3)) // 2


def one_vertex_gluings():
    """All genus-2 gluings of the octagon, one per orbit of the dihedral group."""
    def matchings(rest):
        if not rest:
            yield {}
            return
        a = rest[0]
        for b in rest[1:]:
            for m in matchings([c for c in rest[1:] if c != b]):
                yield {a: b, b: a, **m}
    reps, seen = [], set()
    for m in matchings(list(range(8))):
        p = tuple(m[s] for s in range(8))
        if corner_classes(p) != 1 or p in seen:
            continue
        reps.append(p)
        for r in range(8):
            for f in (1, -1):
                q = [0] * 8
                for s in range(8):
                    q[(f * s + r) % 8] = (f * p[s] + r) % 8
                seen.add(tuple(q))
    return reps


for _name, _p in zip(("chain", "twist", "slide"),
                     [p for p in one_vertex_gluings() if p != GLUE["bolza"]]):
    GLUE[_name] = _p


def rot(t):
    return np.array([[np.exp(.5j * t), 0], [0, np.exp(-.5j * t)]])


def boost(d):
    return np.array([[math.cosh(d / 2), math.sinh(d / 2)],
                     [math.sinh(d / 2), math.cosh(d / 2)]], complex)


def act(g, z):
    return (g[..., 0, 0] * z + g[..., 0, 1]) / (g[..., 1, 0] * z + g[..., 1, 1])


def pairings(p):
    """For side s (mid-direction 2 pi s / 8) the isometry onto the neighbour across partner[s]."""
    out = []
    for s in range(8):
        a = rot(2 * PI * s / 8) @ boost(AP)
        b = rot(2 * PI * p[s] / 8) @ boost(AP) @ rot(PI)
        out.append(b @ np.linalg.inv(a))
    return np.array(out)


def deck(p, radius):
    """Deck transformations moving the centre by at most `radius` (identity excluded)."""
    gens, lim = pairings(p), math.cosh(radius + RC)
    front, seen, out = np.eye(2, dtype=complex)[None], {(0, 0)}, []
    while len(front):
        m = np.einsum('aij,bjk->abik', front, gens).reshape(-1, 2, 2)
        m = m[np.abs(m[:, 0, 0]) ** 2 + np.abs(m[:, 0, 1]) ** 2 <= lim]
        x = 2 * m[:, 0, 0] * m[:, 0, 1]
        new = []
        for i, key in enumerate(zip(np.round(x.real * 1e3).astype(int).tolist(),
                                    np.round(x.imag * 1e3).astype(int).tolist())):
            if key not in seen:
                seen.add(key)
                new.append(i)
        front = m[new]
        out.append(front)
    e = np.concatenate(out)
    d = 2 * np.arctanh(np.minimum(np.abs(act(e, 0)), 1 - 1e-16))
    return e[(d <= radius) & (d > 1e-9)]


# ------------------------------------------------------------- conformal maps of the wedge O A B
def _tri(al, be):
    """w = k x^al F2/F1 maps the half plane to a hyperbolic triangle, angles al, be, ga = 1/8."""
    ga = 1 / 8 if (al, be) == (1 / 4, 1 / 8) else 1 / 8
    a, b, c = (1 - al - be - ga) / 2, (1 - al - be + ga) / 2, 1 - al
    ratio = (G(2 - c) * G(c - a) * G(c - b)) / (G(1 - a) * G(1 - b) * G(c))
    return a, b, c, ratio


_AO, _BO, _CO, _RO = _tri(1 / 4, 1 / 8)
_AA, _BA, _CA, _RA = _tri(1 / 8, 1 / 4)
KO, KA = TC / _RO, TC / _RA                                # both send y = 1 to distance RC


def _w(y, chart):
    a, b, c, k = (_AO, _BO, _CO, KO) if chart == 0 else (_AA, _BA, _CA, KA)
    f1 = hyp2f1(a, b, c, y)
    return k * pw(y, 1 - c) * hyp2f1(a - c + 1, b - c + 1, 2 - c, y) / f1, f1, c, k, a + b - c


def _solve(v, chart):
    """Newton inverse of the chart, started from the leading term."""
    c, k = (_CO, KO) if chart == 0 else (_CA, KA)
    y = pw(v / k, 1 / (1 - c))
    y = y - .5 * y ** 2
    y = np.where(np.abs(y) > 1, y / np.maximum(np.abs(y), 1e-300), y)
    for _ in range(60):
        y = np.minimum(y.real, .75) + 1j * np.maximum(y.imag, 0)
        f, f1, c, k, e = _w(y, chart)
        with np.errstate(all='ignore'):
            dy = k * (1 - c) * pw(y, -c) * _pwc(1 - y, -e - 1) / f1 ** 2
            step = np.where(np.isfinite(dy) & (dy != 0), (f - v) / dy, 0)
        lim = .3 * np.maximum(np.abs(y), .05)
        step = step * np.minimum(1, lim / np.maximum(np.abs(step), 1e-300))
        y = y - step
        if np.abs(step).max() < 1e-15:
            break
    y = y.real + 1j * np.maximum(y.imag, 0)
    return y, np.abs(_w(y, chart)[0] - v)


def flat_of_disc(w):
    """Flat wedge coordinate (corners 0, 1, e^{i pi/4}) of disc points in 0 <= arg w <= pi/4."""
    w = np.asarray(w, complex)
    e = np.exp(1j * PI / 4)
    far = np.angle(w * np.exp(-1j * PI / 8)) > 0           # nearer to B: use the mirror image
    v = np.where(far, e * np.conj(w), w)
    y0, r0 = _solve(v, 0)
    # frame at A = TC in which O lies on the positive real axis and the wedge above it
    va = np.conj((TC - v) / (1 - TC * v))
    y1, r1 = _solve(va, 1)
    use0 = np.where(np.abs(r0 - r1) < 1e-11, y0.real <= .5, r0 < r1)
    x0, x1 = y0, y1                                        # y1 = conj(1 - x) in the A chart
    c0 = G(5 / 8) / (G(5 / 4) * G(3 / 8))
    z0 = c0 * pw(x0, 1 / 4) * hyp2f1(1 / 4, 5 / 8, 5 / 4, x0)
    ca = c0 * (1 / 4) / (3 / 8)
    z1 = 1 - np.conj(ca * pw(x1, 3 / 8) * hyp2f1(3 / 8, 3 / 4, 11 / 8, x1))
    z = np.where(use0, z0, z1)
    return np.where(far, e * np.conj(z), z), np.where(use0, r0, r1).max()


# ------------------------------------------------------------------------- exact Bolza constants
NORM = PI / 2 * G(1 / 8) * G(3 / 8) / (G(7 / 8) * G(5 / 8))     # int |dx/y|^2 on y^2 = x^5 - x
KAPPA = RIN * G(7 / 8) ** 2 / (G(9 / 8) * G(5 / 8))        # w = KAPPA y + O(y^9) at x = 0
B_WEIERSTRASS = 4 / (NORM * KAPPA ** 2)                    # Bergman density at a Weierstrass point
B3 = 4 / (NORM * KAPPA ** 6)                               # |coefficient of w^2 dw|^2


def handle_masses(r):
    """x_1 and x_3 of the round hole of radius r at a Weierstrass point."""
    s = math.tanh(r / 2)
    return PI * B_WEIERSTRASS * s ** 2, PI / 3 * B3 * s ** 6


if __name__ == "__main__":
    for name, p in GLUE.items():
        print(f"{name:7s} {p}  corners {corner_classes(p)}  genus {genus(p)}")
    e = deck(GLUE["bolza"], 6)
    t = np.abs(np.trace(e, axis1=1, axis2=2)).real / 2
    print("Bolza systole", 2 * math.acosh(t.min()), " exact 2 arcosh(1+sqrt 2) =", 2 * AP)
    t = np.linspace(0, PI / 4, 41)
    side = np.tanh(np.arctanh(np.tanh(AP) / np.cos(t - PI / 8)) / 2) * np.exp(1j * t)
    z, res = flat_of_disc(side)
    print("residual", res, " side straight to",
          np.abs((z * np.exp(-1j * PI / 8)).real - math.cos(PI / 8)).max(), z[[0, -1]])
    rng = np.random.default_rng(0)
    w = rng.uniform(0, .97, 4000) * np.abs(side[rng.integers(0, 41, 4000)])
    w = w * np.exp(1j * rng.uniform(.01, PI / 4 - .01, 4000))
    lim = np.tanh(np.arctanh(np.tanh(AP) / np.cos(np.angle(w) - PI / 8)) / 2)
    w = w[np.abs(w) < .97 * lim]
    h = 1e-5
    f = [flat_of_disc(w + d)[0] for d in (h, -h, 1j * h, -1j * h)]
    dx, dy = (f[0] - f[1]) / 2 / h, (f[2] - f[3]) / 2 / h
    print("Cauchy-Riemann defect", np.abs(dx + 1j * dy).max(), " residual",
          flat_of_disc(w)[1])
    print("N", NORM, "kappa", KAPPA, "B(Weierstrass)", B_WEIERSTRASS, "B3", B3)
