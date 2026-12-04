r"""Exact curvature and area variations of conformal metrics around the round hemisphere.

Run:  sage scripts/verify_metric.sage [--json benchmarks/verify_metric.json]

Setting. A conformal metric g = e^{2u} (dx^2 + dy^2) on the unit disk D^2 (polar r, th) has

    Gaussian curvature   K(u)   = -e^{-2u} Delta u,
                                  Delta = d_rr + (1/r) d_r + (1/r^2) d_thth,
    boundary curvature   k_g(u) = e^{-u} (1/r + d_r u)        on r = 1,
    area                 A(u)   = iint_{D^2} e^{2u} dx dy,
    boundary length      L(u)   = int_0^{2 pi} e^{u(1, th)} dth.

The round hemisphere is u0 = log(2 / (1 + r^2)) (inverse stereographic projection from the
south pole). It has e^{2 u0} = 4 / (1 + r^2)^2, K = 1, k_g = 0 (the boundary is a great
circle), A = 2 pi and L = 2 pi.

Perturbations u = u0 + eps * phi. Exactly, using Delta u0 = -e^{2 u0}:

    K(u0 + eps phi) = e^{-2 eps phi} (1 - eps Delta_S phi),   Delta_S = e^{-2 u0} Delta,
    dK/deps   |_0   = -(Delta_S + 2) phi,
    d2K/deps2 |_0   = 4 phi^2 + 4 phi Delta_S phi,
    dA/deps   |_0   = 2 iint phi e^{2 u0},     d2A/deps2 |_0 = 4 iint phi^2 e^{2 u0},
    dL/deps   |_0   = int_0^{2 pi} phi(1, th) dth.

Delta_S is the Laplacian of the unit sphere. So the linearized curvature operator
-(Delta_S + 2) kills exactly the l = 1 spherical harmonics, which are the infinitesimal
Mobius motions. On an l = 2 harmonic it acts as multiplication by 4.

The script verifies each identity symbolically, falling back to a 200-bit numeric check at
random points when simplification is inconclusive. It then tabulates exact first and second
area variations for a fixed family of perturbations, and checks Gauss-Bonnet
iint K dA + int k_g ds = 2 pi to first order in eps for each one. Every tabulated value is
asserted against a closed form that was cross-checked independently with SymPy.

Scope. These are variations of area alone. A(u) is strictly convex in u, so its second
variation is positive for every phi != 0. Minimality of the hemisphere as a filling is a
constrained statement: it involves the boundary-distance constraint d_g >= d_{S^1}, whose
variations are not computed here. A positive d2A does not certify anything about the
filling problem by itself.
"""

import json
import sys

r, th, eps = var('r th eps')
assume(r > 0)
assume(r < 1)

PREC = 200
TOL = 2 ** -150


# ------------------------------------------------------------------ operators

def lap(f):
    return diff(f, r, 2) + diff(f, r) / r + diff(f, th, 2) / r ** 2


def curvature(u):
    return -exp(-2 * u) * lap(u)


def boundary_curvature(u):
    return (exp(-u) * (1 / r + diff(u, r))).subs(r=1)


def disk_integral(f):
    """iint_{D^2} f dx dy in polar coordinates."""
    return integrate(integrate(expand(f * r), th, 0, 2 * pi), r, 0, 1)


def simp(e):
    return e.canonicalize_radical().simplify_full()


u0 = log(2 / (1 + r ** 2))
LAM0 = 4 / (1 + r ** 2) ** 2           # e^{2 u0}, written without exp(log(.))


def lap_sphere(f):
    return lap(f) / LAM0


# ------------------------------------------------------------------ checks

SAMPLES = [(QQ(1) / 7, QQ(3) / 5), (QQ(1) / 2, QQ(2)), (QQ(5) / 6, QQ(-4) / 3),
           (QQ(9) / 10, QQ(1) / 3), (QQ(1) / 3, QQ(5))]


def is_zero(e):
    """Exact zero test with a high-precision numeric fallback at sample points."""
    try:
        if simp(e).is_zero():
            return True
    except (TypeError, ValueError, AttributeError):
        pass
    if not e.variables():
        return abs(e.n(prec=PREC)) < TOL
    for rv, tv in SAMPLES:
        val = e.subs(r=rv, th=tv, eps=QQ(1) / 11)
        if abs(val.n(prec=PREC)) >= TOL:
            return False
    return True


FAILURES = []


def check(label, ok):
    print(f"  [{'PASS' if ok else 'FAIL'}] {label}")
    if not ok:
        FAILURES.append(label)


# ------------------------------------------------------------------ 1. hemisphere

print("1. Round hemisphere u0 = log(2/(1+r^2))")
check("e^{2 u0} = 4/(1+r^2)^2", is_zero(exp(2 * u0) - LAM0))
check("K(u0) = 1", is_zero(curvature(u0) - 1))
check("Delta u0 = -e^{2 u0}", is_zero(lap(u0) + LAM0))
check("k_g(u0) = 0 on r = 1 (boundary is a great circle)", is_zero(boundary_curvature(u0)))
check("A(u0) = 2 pi", is_zero(disk_integral(LAM0) - 2 * pi))
check("L(u0) = 2 pi", is_zero(integrate(exp(u0.subs(r=1)), th, 0, 2 * pi) - 2 * pi))

# ------------------------------------------------------------------ 2. perturbations

Z = (1 - r ** 2) / (1 + r ** 2)         # height on S^2           (l = 1)
X = 2 * r * cos(th) / (1 + r ** 2)      # x-coordinate on S^2     (l = 1)
Y20 = (3 * Z ** 2 - 1) / 2              # zonal harmonic          (l = 2)

# name -> (phi, dA, d2A, dL, Delta_S-eigenvalue or None); values cross-checked with SymPy
LOG2 = log(2)
FAMILY = {
    "1 (scaling)": (SR(1), 4 * pi, 8 * pi, 2 * pi, None),
    "r^2": (r ** 2, 4 * pi * (2 * LOG2 - 1), 8 * pi * (3 - 4 * LOG2), 2 * pi, None),
    "r^4": (r ** 4, 4 * pi * (3 - 4 * LOG2), 8 * pi * (17 - 24 * LOG2) / 3, 2 * pi, None),
    "r cos th": (r * cos(th), 0, 4 * pi * (2 * LOG2 - 1), 0, None),
    "r^2 cos 2th": (r ** 2 * cos(2 * th), 0, 4 * pi * (3 - 4 * LOG2), 0, None),
    "Z  (l=1)": (Z, 2 * pi, 8 * pi / 3, 0, -2),
    "X  (l=1)": (X, 0, 8 * pi / 3, 0, -2),
    "Y20 (l=2)": (Y20, 0, 8 * pi / 5, -pi, -6),
}

rows = []
for name, (phi, dA_ref, d2A_ref, dL_ref, eig) in FAMILY.items():
    print(f"\n2. phi = {name}")
    u = u0 + eps * phi
    k_eps = curvature(u)
    dK = -2 * phi - lap_sphere(phi)
    d2K = 4 * phi ** 2 + 4 * phi * lap_sphere(phi)

    check("K(u0 + eps phi) = e^{-2 eps phi} (1 - eps Delta_S phi)",
          is_zero(k_eps - exp(-2 * eps * phi) * (1 - eps * lap_sphere(phi))))
    check("dK/deps|_0 = -(Delta_S + 2) phi", is_zero(diff(k_eps, eps).subs(eps=0) - dK))
    check("d2K/deps2|_0 = 4 phi^2 + 4 phi Delta_S phi",
          is_zero(diff(k_eps, eps, 2).subs(eps=0) - d2K))
    if eig is not None:
        check(f"Delta_S phi = {eig} phi (spherical harmonic)",
              is_zero(lap_sphere(phi) - eig * phi))
        check(f"dK/deps|_0 = {-(eig + 2)} phi", is_zero(dK + (eig + 2) * phi))

    a_eps = LAM0 * exp(2 * eps * phi)
    dA = disk_integral(2 * phi * LAM0)
    d2A = disk_integral(4 * phi ** 2 * LAM0)
    check("dA/deps|_0 = 2 iint phi e^{2u0} (differentiated under the integral)",
          is_zero(diff(a_eps, eps).subs(eps=0) - 2 * phi * LAM0))
    check(f"dA = {dA_ref}", is_zero(dA - dA_ref))
    check(f"d2A = {d2A_ref}", is_zero(d2A - d2A_ref))
    check("d2A > 0 (strict convexity of A in u)", bool(d2A.n(prec=PREC) > 0))

    dL = integrate(phi.subs(r=1), th, 0, 2 * pi)
    check(f"dL = {dL_ref}", is_zero(dL - dL_ref))

    # Gauss-Bonnet through first order: K e^{2u} = -Delta u, k_g e^{u} = 1 + u_r on r = 1
    check("K e^{2u} = -Delta u", is_zero(k_eps * exp(2 * u) - (-lap(u))))
    check("k_g ds = (1 + u_r) dth on r = 1",
          is_zero(boundary_curvature(u) * exp(u.subs(r=1)) - (1 + diff(u, r).subs(r=1))))
    gb = disk_integral(-lap(u)) + integrate(1 + diff(u, r).subs(r=1), th, 0, 2 * pi)
    check("Gauss-Bonnet: iint K dA + int k_g ds = 2 pi", is_zero(gb - 2 * pi))

    rows.append({"phi": name, "dK": str(simp(dK)), "dA": str(dA_ref), "d2A": str(d2A_ref),
                 "dA_num": float(dA.n()), "d2A_num": float(d2A.n()), "dL": str(dL_ref)})

# ------------------------------------------------------------------ report

print("\nSummary (variations at the hemisphere, u = u0 + eps phi)")
print(f"{'phi':14s} {'dA':>12s} {'d2A':>12s}  dK = -(Delta_S + 2) phi")
for row in rows:
    print(f"{row['phi']:14s} {row['dA_num']:12.6f} {row['d2A_num']:12.6f}  {row['dK']}")

if "--json" in sys.argv:
    path = sys.argv[sys.argv.index("--json") + 1]
    with open(path, "w") as fh:
        json.dump({"failures": FAILURES, "rows": rows}, fh, indent=2)
    print(f"wrote {path}")

if FAILURES:
    print(f"\n{len(FAILURES)} check(s) FAILED")
    sys.exit(1)
print("\nAll checks passed.")
