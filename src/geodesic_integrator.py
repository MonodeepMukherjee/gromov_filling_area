r"""High-precision geodesic integration on conformal disk metrics.

The metric on the closed unit disk is

    g = exp(2 u(x, y)) (dx^2 + dy^2).

For a conformal metric the Christoffel symbols are fixed by grad(u) alone:

    \Gamma^i_{jk} = \delta^i_j u_k + \delta^i_k u_j - \delta_{jk} u_i,

so the geodesic equation \ddot{x}^i + \Gamma^i_{jk} \dot{x}^j \dot{x}^k = 0 becomes

    \ddot{x} = |\dot{x}|^2 \nabla u - 2 (\nabla u \cdot \dot{x}) \dot{x}.

Geodesics are launched with unit g-speed (exp(u) |\dot{x}| = 1), so the parameter t is
g-arc length. The arc length L = \int exp(u) |\dot{x}| dt is also carried as a fifth state
component; |L - t| and the drift of the g-speed are reported as accuracy diagnostics.

Integration stops at the boundary event r = sqrt(x^2 + y^2) = 1, detected on the outward
crossing of r^2 - 1 so that a geodesic launched from the boundary is not stopped at t = 0.

Run ``python3 src/geodesic_integrator.py`` for the benchmark: boundary-to-boundary lengths on
the flat disk (chord 2 cos(alpha)) and on the round hemisphere in stereographic coordinates,
u = log(2 / (1 + r^2)), where every boundary-to-boundary geodesic is half a great circle of
length pi ending at the antipodal boundary point.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from typing import Callable

import numpy as np
from scipy.integrate import solve_ivp

RTOL = 1e-10
ATOL = 1e-12
METHODS = ("DOP853", "Radau")

ScalarField = Callable[[float, float], float]
GradField = Callable[[float, float], tuple[float, float]]


@dataclass(frozen=True)
class ConformalMetric:
    """g = exp(2 u) delta with an analytical gradient of the log-conformal factor u."""

    name: str
    u: ScalarField
    grad_u: GradField

    def christoffel(self, x: float, y: float) -> np.ndarray:
        r"""Gamma[i, j, k] = \delta_ij u_k + \delta_ik u_j - \delta_jk u_i at (x, y)."""
        du = np.asarray(self.grad_u(x, y), dtype=float)
        eye = np.eye(2)
        return (
            np.einsum("ij,k->ijk", eye, du)
            + np.einsum("ik,j->ijk", eye, du)
            - np.einsum("jk,i->ijk", eye, du)
        )

    def speed(self, x: float, y: float, vx: float, vy: float) -> float:
        """g-norm of the tangent vector (vx, vy) at (x, y)."""
        return float(np.exp(self.u(x, y)) * np.hypot(vx, vy))


def flat_disk() -> ConformalMetric:
    """Euclidean unit disk, u = 0."""
    return ConformalMetric("flat disk", lambda x, y: 0.0, lambda x, y: (0.0, 0.0))


def round_hemisphere() -> ConformalMetric:
    """Unit round hemisphere in stereographic coordinates, u = log 2 - log(1 + r^2)."""

    def u(x: float, y: float) -> float:
        return float(np.log(2.0) - np.log1p(x * x + y * y))

    def grad_u(x: float, y: float) -> tuple[float, float]:
        s = -2.0 / (1.0 + x * x + y * y)
        return s * x, s * y

    return ConformalMetric("round hemisphere", u, grad_u)


def radial_metric(name: str, u_of_r: Callable[[float], float],
                  du_dr: Callable[[float], float]) -> ConformalMetric:
    """Radial metric u = u(r) with grad u = u'(r) (x, y) / r (u'(0) must vanish)."""

    def grad_u(x: float, y: float) -> tuple[float, float]:
        r = float(np.hypot(x, y))
        if r == 0.0:
            return 0.0, 0.0
        s = du_dr(r) / r
        return s * x, s * y

    return ConformalMetric(name, lambda x, y: u_of_r(float(np.hypot(x, y))), grad_u)


def geodesic_rhs(metric: ConformalMetric) -> Callable[[float, np.ndarray], np.ndarray]:
    """First-order system for state (x, y, vx, vy, L)."""

    def rhs(_t: float, s: np.ndarray) -> np.ndarray:
        x, y, vx, vy, _ = s
        ux, uy = metric.grad_u(x, y)
        v2 = vx * vx + vy * vy
        dot = ux * vx + uy * vy
        return np.array([
            vx,
            vy,
            v2 * ux - 2.0 * dot * vx,
            v2 * uy - 2.0 * dot * vy,
            np.exp(metric.u(x, y)) * np.sqrt(v2),
        ])

    return rhs


def boundary_event(_t: float, s: np.ndarray) -> float:
    """r^2 - 1; terminal on the outward crossing of the unit circle."""
    return s[0] * s[0] + s[1] * s[1] - 1.0


boundary_event.terminal = True  # type: ignore[attr-defined]
boundary_event.direction = 1.0  # type: ignore[attr-defined]


@dataclass(frozen=True)
class GeodesicResult:
    hit_boundary: bool
    length: float          # integrated g-arc length to the exit point
    t_exit: float          # parameter at exit (equals length for unit-speed launch)
    start: np.ndarray
    exit_point: np.ndarray
    speed_drift: float     # |g-speed at exit - 1|
    nfev: int
    sol: object            # scipy OdeSolution (dense output), or None


def shoot(metric: ConformalMetric, p0, v0, *, method: str = "DOP853",
          rtol: float = RTOL, atol: float = ATOL, t_max: float = 50.0,
          dense_output: bool = False) -> GeodesicResult:
    """Integrate the geodesic from p0 in direction v0 (rescaled to unit g-speed)."""
    if method not in METHODS:
        raise ValueError(f"method must be one of {METHODS}")
    p0 = np.asarray(p0, dtype=float)
    v0 = np.asarray(v0, dtype=float)
    v0 = v0 / metric.speed(p0[0], p0[1], v0[0], v0[1])
    state0 = np.array([p0[0], p0[1], v0[0], v0[1], 0.0])
    sol = solve_ivp(geodesic_rhs(metric), (0.0, t_max), state0, method=method,
                    rtol=rtol, atol=atol, events=boundary_event,
                    dense_output=dense_output)
    if sol.status == -1:
        raise RuntimeError(f"solve_ivp failed: {sol.message}")
    hit = sol.status == 1 and len(sol.t_events[0]) > 0
    if hit:
        t_exit, s_exit = float(sol.t_events[0][0]), sol.y_events[0][0]
    else:
        t_exit, s_exit = float(sol.t[-1]), sol.y[:, -1]
    x, y, vx, vy, length = s_exit
    return GeodesicResult(
        hit_boundary=bool(hit),
        length=float(length),
        t_exit=t_exit,
        start=p0,
        exit_point=np.array([x, y]),
        speed_drift=abs(metric.speed(x, y, vx, vy) - 1.0),
        nfev=int(sol.nfev),
        sol=sol.sol,
    )


def boundary_geodesic(metric: ConformalMetric, theta: float, alpha: float,
                      **kwargs) -> GeodesicResult:
    """Geodesic from (cos theta, sin theta) at angle alpha to the inward normal.

    alpha in (-pi/2, pi/2); alpha = 0 heads straight through the centre.
    """
    if not abs(alpha) < np.pi / 2:
        raise ValueError("alpha must lie strictly inside (-pi/2, pi/2)")
    p0 = np.array([np.cos(theta), np.sin(theta)])
    phi = theta + np.pi + alpha
    return shoot(metric, p0, np.array([np.cos(phi), np.sin(phi)]), **kwargs)


# --------------------------------------------------------------------------- benchmark

def flat_chord_length(alpha: float) -> float:
    """Euclidean chord from a boundary point at angle alpha to the inward normal."""
    return 2.0 * np.cos(alpha)


def flat_exit_point(theta: float, alpha: float) -> np.ndarray:
    """The exit point sits at polar angle theta + pi + 2 alpha (inscribed-angle theorem)."""
    t = theta + np.pi + 2.0 * alpha
    return np.array([np.cos(t), np.sin(t)])


def hemisphere_length(_alpha: float) -> float:
    """Every boundary-to-boundary geodesic of the hemisphere is a half great circle."""
    return np.pi


def hemisphere_exit_point(theta: float, _alpha: float) -> np.ndarray:
    """Great circles meet the equator at antipodal points."""
    return -np.array([np.cos(theta), np.sin(theta)])


def benchmark(n_theta: int = 4, alphas=(0.0, 0.3, -0.6, 0.9, -1.2, 1.4),
              methods=METHODS, verbose: bool = True) -> list[dict]:
    """Compare computed boundary-to-boundary lengths and exit points with exact values."""
    cases = [
        (flat_disk(), flat_chord_length, flat_exit_point),
        (round_hemisphere(), hemisphere_length, hemisphere_exit_point),
    ]
    rows = []
    thetas = np.linspace(0.0, 2.0 * np.pi, n_theta, endpoint=False) + 0.1
    for metric, exact_len, exact_exit in cases:
        for method in methods:
            errs, exit_errs, drifts, nfev = [], [], [], 0
            for theta in thetas:
                for alpha in alphas:
                    res = boundary_geodesic(metric, theta, alpha, method=method)
                    if not res.hit_boundary:
                        raise RuntimeError(f"{metric.name}: no boundary hit at {theta}, {alpha}")
                    errs.append(abs(res.length - exact_len(alpha)))
                    exit_errs.append(np.linalg.norm(res.exit_point - exact_exit(theta, alpha)))
                    drifts.append(max(res.speed_drift, abs(res.length - res.t_exit)))
                    nfev += res.nfev
            row = {
                "metric": metric.name,
                "method": method,
                "n_geodesics": len(errs),
                "max_length_err": float(max(errs)),
                "max_exit_err": float(max(exit_errs)),
                "max_speed_drift": float(max(drifts)),
                "nfev": nfev,
            }
            rows.append(row)
    if verbose:
        head = f"{'metric':<18}{'method':<8}{'n':>4}{'|L-L*|':>12}{'|exit-exit*|':>14}"
        print(head + f"{'drift':>12}{'nfev':>9}")
        for r in rows:
            print(f"{r['metric']:<18}{r['method']:<8}{r['n_geodesics']:>4}"
                  f"{r['max_length_err']:>12.2e}{r['max_exit_err']:>14.2e}"
                  f"{r['max_speed_drift']:>12.2e}{r['nfev']:>9}")
    return rows


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--n-theta", type=int, default=4)
    ap.add_argument("--method", choices=METHODS, action="append")
    args = ap.parse_args()
    benchmark(n_theta=args.n_theta, methods=tuple(args.method or METHODS))


if __name__ == "__main__":
    main()
