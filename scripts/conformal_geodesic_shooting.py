"""Geodesic shooting for conformal metrics g = exp(2u) (dx^2 + dy^2) on the unit disk.

Geodesics are launched with unit *metric* speed, so the integration time is the
Riemannian arc length. A shot that does not reach the boundary r = 1 within
`t_max` is reported as a miss rather than silently returning the last point.

Run directly to execute sanity tests against the round hemisphere
(u = ln(2 / (1 + r^2)), stereographic coordinates) and the flat disk.
"""

from dataclasses import dataclass
from typing import Callable, Tuple

import numpy as np
from scipy.integrate import solve_ivp

ScalarField = Callable[[float, float], float]
GradField = Callable[[float, float], Tuple[float, float]]


@dataclass
class ShotResult:
    hit: bool
    """True if the geodesic reached the boundary circle r = 1."""
    point: Tuple[float, float]
    """Boundary hit point (or last integrated point on a miss)."""
    length: float
    """Riemannian length travelled (equals integration time)."""
    max_speed_drift: float
    """max |metric speed - 1| along the solution; a numerical sanity check."""
    sol: object


def christoffel_symbols_conformal(grad_u: GradField, x: float, y: float):
    """Christoffel symbols of exp(2u)(dx^2 + dy^2).

    Returns (G_x, G_y) with G_x = (Γ^x_xx, Γ^x_xy, Γ^x_yy) and
    G_y = (Γ^y_xx, Γ^y_xy, Γ^y_yy).
    """
    ux, uy = grad_u(x, y)
    return (ux, uy, -ux), (-uy, ux, uy)


def geodesic_rhs(t, state, grad_u: GradField):
    """First-order system for x'' + Γ(x', x') = 0."""
    x, y, vx, vy = state
    (gxx, gxy, gyy), (hxx, hxy, hyy) = christoffel_symbols_conformal(grad_u, x, y)
    ax = -(gxx * vx**2 + 2 * gxy * vx * vy + gyy * vy**2)
    ay = -(hxx * vx**2 + 2 * hxy * vx * vy + hyy * vy**2)
    return [vx, vy, ax, ay]


def shoot_geodesic(
    p_start: Tuple[float, float],
    angle: float,
    u: ScalarField,
    grad_u: GradField,
    t_max: float = 10.0,
    rtol: float = 1e-10,
    atol: float = 1e-12,
) -> ShotResult:
    """Shoot a unit-speed geodesic from `p_start` in Euclidean direction `angle`."""
    x0, y0 = p_start
    if x0**2 + y0**2 >= 1.0:
        raise ValueError("p_start must lie strictly inside the unit disk")

    coord_speed = np.exp(-u(x0, y0))  # makes the metric speed exactly 1
    state0 = [x0, y0, coord_speed * np.cos(angle), coord_speed * np.sin(angle)]

    def boundary_event(t, state, *_args):  # solve_ivp passes `args` to events too
        return 1.0 - (state[0] ** 2 + state[1] ** 2)

    boundary_event.terminal = True
    boundary_event.direction = -1

    sol = solve_ivp(
        geodesic_rhs,
        (0.0, t_max),
        state0,
        args=(grad_u,),
        events=boundary_event,
        rtol=rtol,
        atol=atol,
        dense_output=True,
    )
    if sol.status == -1:
        raise RuntimeError(f"integration failed: {sol.message}")

    hit = sol.t_events[0].size > 0
    if hit:
        length = float(sol.t_events[0][0])
        xe, ye = sol.y_events[0][0][:2]
    else:
        length = float(sol.t[-1])
        xe, ye = sol.y[0, -1], sol.y[1, -1]

    ts = np.linspace(0.0, length, 2001)
    X = sol.sol(ts)
    speeds = np.exp([u(a, b) for a, b in zip(X[0], X[1])]) * np.hypot(X[2], X[3])
    drift = float(np.max(np.abs(speeds - 1.0)))

    return ShotResult(hit, (float(xe), float(ye)), length, drift, sol)


# --- Example metrics --------------------------------------------------------

def hemisphere_u(x, y):
    """Round unit hemisphere in stereographic coordinates."""
    return np.log(2.0 / (1.0 + x**2 + y**2))


def hemisphere_grad_u(x, y):
    factor = -2.0 / (1.0 + x**2 + y**2)
    return factor * x, factor * y


def flat_u(x, y):
    return 0.0


def flat_grad_u(x, y):
    return 0.0, 0.0


# --- Sanity tests -------------------------------------------------------------

def _check(name: str, got: float, want: float, tol: float = 1e-7) -> bool:
    ok = abs(got - want) <= tol
    print(f"  [{'ok' if ok else 'FAIL'}] {name}: got {got:.10f}, want {want:.10f}")
    return ok


def run_sanity_tests() -> bool:
    ok = True

    print("Hemisphere, from the pole (centre): every direction has length pi/2")
    for ang in np.linspace(0.0, 2 * np.pi, 7, endpoint=False):
        r = shoot_geodesic((0.0, 0.0), ang, hemisphere_u, hemisphere_grad_u)
        ok &= r.hit
        ok &= _check(f"angle {ang:.3f} length", r.length, np.pi / 2)
        ok &= _check(f"angle {ang:.3f} hit x", r.point[0], np.cos(ang))
        ok &= r.max_speed_drift < 1e-7

    print("Hemisphere, radial shots from rho = tan(theta/2): length pi/2 - theta")
    for theta in (0.3, 0.7, 1.2):
        rho = np.tan(theta / 2)
        r = shoot_geodesic((rho, 0.0), 0.0, hemisphere_u, hemisphere_grad_u)
        ok &= r.hit and _check(f"theta {theta}", r.length, np.pi / 2 - theta)

    print("Hemisphere, oblique shot: great circle meets the equator")
    # Reference answer: the great circle in R^3 through the start point with
    # the matching initial direction, followed until it reaches z = 0.
    theta, alpha = 0.8, 0.6
    rho = np.tan(theta / 2)
    r = shoot_geodesic((rho, 0.0), alpha, hemisphere_u, hemisphere_grad_u)
    # Point on sphere and unit tangent (stereographic from the south pole).
    p = np.array([np.sin(theta), 0.0, np.cos(theta)])
    e_out = np.array([np.cos(theta), 0.0, -np.sin(theta)])  # toward equator
    e_y = np.array([0.0, 1.0, 0.0])
    w = np.cos(alpha) * e_out + np.sin(alpha) * e_y
    d = np.arctan2(p[2], -w[2])  # first s > 0 where z(s) = 0
    q = np.cos(d) * p + np.sin(d) * w
    ok &= r.hit
    ok &= _check("oblique length", r.length, d)
    ok &= _check("oblique hit x", r.point[0], q[0])
    ok &= _check("oblique hit y", r.point[1], q[1])

    print("Flat disk: chord length from (0.3, 0.2) at angle 1.0")
    p0, ang = np.array([0.3, 0.2]), 1.0
    v = np.array([np.cos(ang), np.sin(ang)])
    s = -p0 @ v + np.sqrt((p0 @ v) ** 2 - (p0 @ p0 - 1.0))
    r = shoot_geodesic(tuple(p0), ang, flat_u, flat_grad_u)
    ok &= r.hit and _check("flat chord", r.length, s)

    print("Miss detection: t_max too small")
    r = shoot_geodesic((0.0, 0.0), 0.0, hemisphere_u, hemisphere_grad_u, t_max=0.5)
    miss_ok = not r.hit and abs(r.length - 0.5) < 1e-12
    print(f"  [{'ok' if miss_ok else 'FAIL'}] reported miss at length {r.length}")
    ok &= miss_ok

    print("[PASS]" if ok else "[FAIL]")
    return bool(ok)


if __name__ == "__main__":
    raise SystemExit(0 if run_sanity_tests() else 1)
