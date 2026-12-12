#!/usr/bin/env python3
"""Bessel, symplectic and fan-genus Fourier calibrations for the filling area conjecture.

Companion to ``plans/bessel_symplectic_fourier.md``. All quantities use the conventions there.

M fills the circle of length 2*pi isometrically and f_p(t) = d(p, t) for boundary points t.

    Phi_k(p) = (1/pi) int f_p(t) e^{ikt} dt          k-th Fourier map M -> C
    u_p(t)   = grad_p d(p, t)                           unit vector of T_pM = C (oriented)
    J_k(p)   = det dPhi_k(p) = |u_p^(k)|^2 - |u_p^(-k)|^2          exact, pointwise
    int_M J_k dA = pi k R_k^2 = 16/(pi k^3) (k odd), 0 (k even)    Stokes, any genus

A constant 2-form sum_k c_k dx_k ^ dy_k proves Area >= sum_k c_k flux_k / sup_u sum_k c_k J_k(u),
the sup taken over the direction fields u that can occur. Uniform weights c_k = 1 give the
Bessel/Parseval bound 14 zeta(3)/pi; symplectic weights c_k = k r^(2k) give 2*pi, but only
for untwisted (monotone) fans.

Sections (``all`` runs them in order):
  hemisphere  closed-form coefficients of arccos(c cos t), Jacobians, Stokes fluxes, the exact
              loss profile and its split into L2 distortion and non-holomorphicity.
  symplectic  Rado-Kneser-Choquet area bound on monotone fans, the jump formula, and the
              symplectic comass of twisted fans of ribbon genus 1 and 2.
  profile     the literal "Bessel + antipodal" coefficient program: odd modes are blind to the
              antipodal constraint.
  weights     LP over Fourier weights c_k against classes of direction fields, by cutting
              planes: all unimodular fields, antipodally odd fields, fans of ribbon genus
              <= 0, 1, 2 (and antipodally symmetric fans).

The weights-LP values are search-based estimates, not certificates: the comass sup over a
class is only lower-estimated by random search plus local ascent.

8 GB host: run under the watchdog, e.g.
  python3 scripts/memguard.py --max-gb 1.5 -- .venv/bin/python3 \\
      scripts/bessel_fourier_filling.py all --out benchmarks/bessel_fourier_filling.json
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import time

import numpy as np
from scipy import special
from scipy.optimize import linprog

PI = math.pi
TWO_PI = 2.0 * math.pi
ZETA3 = float(special.zeta(3.0, 1.0))
CLZ = 14.0 * ZETA3 / PI  # uniform-weight (Bessel) bound
LOSS_HEMI = TWO_PI - CLZ  # what the uniform weights drop on the hemisphere


def flux(k: int) -> float:
    """Stokes flux int_M J_k = pi k R_k^2 with R_k = 4/(pi k^2) for odd k, 0 for even k."""
    return 16.0 / (PI * k**3) if k % 2 == 1 else 0.0


def log(msg: str) -> None:
    print(msg, flush=True)


# ----------------------------------------------------------------------------------------
# Hemisphere
# ----------------------------------------------------------------------------------------


def _beta_logc(k: int) -> float:
    # binom(k-1, (k-1)/2) / (4^(k-1) k)
    return (special.gammaln(k) - 2.0 * special.gammaln(0.5 * (k + 1))
            - (k - 1) * math.log(4.0) - math.log(k))


def beta_closed(k: int, c):
    """beta_k(c) in arccos(c cos t) = pi/2 - sum_{k odd} beta_k(c) cos(k t).

    beta_k(c) = binom(k-1, (k-1)/2) / (4^(k-1) k) * c^k * 2F1(k/2, k/2; k+1; c^2).
    """
    a = 0.5 * k
    c = np.asarray(c, dtype=float)
    return math.exp(_beta_logc(k)) * c**k * special.hyp2f1(a, a, k + 1.0, c * c)


def dbeta_closed(k: int, c):
    """d beta_k / dc (log-singular at c = 1, finite for c < 1)."""
    a = 0.5 * k
    c = np.asarray(c, dtype=float)
    x = c * c
    f0 = special.hyp2f1(a, a, k + 1.0, x)
    f1 = a * a / (k + 1.0) * special.hyp2f1(a + 1.0, a + 1.0, k + 2.0, x)
    return math.exp(_beta_logc(k)) * (k * c ** (k - 1) * f0 + 2.0 * c ** (k + 1) * f1)


def beta_fft(c: float, kmax: int, n: int = 1 << 16) -> np.ndarray:
    """beta_1..beta_kmax by FFT of arccos(c cos t) (independent check of the closed form)."""
    t = TWO_PI * np.arange(n) / n
    coef = np.fft.rfft(np.arccos(c * np.cos(t))) / n
    return -2.0 * coef.real[1:kmax + 1]


def radial_jacobian(k: int, c):
    """J_k at latitude r (c = cos r) from Phi_k = -beta_k(cos r) e^{ik alpha}."""
    c = np.asarray(c, dtype=float)
    return k * beta_closed(k, c) * dbeta_closed(k, c) * np.sqrt(1.0 - c * c) / c


def hemisphere_uhat(r: float, n: int = 1 << 14) -> np.ndarray:
    """FFT coefficients of u_p(t) = grad_p d(p, t), p at latitude r (distance r to the
    boundary), azimuth 0, in the oriented frame (east, north). Index m <-> frequency m,
    index n - m <-> frequency -m."""
    t = TWO_PI * np.arange(n) / n
    cr, sr = math.cos(r), math.sin(r)
    p = np.array([cr, 0.0, sr])
    q = np.stack([np.cos(t), np.sin(t), np.zeros(n)], axis=1)
    w = q - (q @ p)[:, None] * p[None, :]
    w /= np.linalg.norm(w, axis=1)[:, None]  # initial direction of the geodesic p -> q
    u = -w  # gradient of d(., q) at p
    e1 = np.array([0.0, 1.0, 0.0])
    e2 = np.array([-sr, 0.0, cr])
    return np.fft.fft(u @ e1 + 1j * (u @ e2)) / n


def loss_terms(U: np.ndarray) -> dict:
    """Pointwise quantities at one point from the coefficients U of its direction field."""
    n = len(U)
    h = n // 2
    k = np.arange(1, h)
    pos = np.abs(U[k]) ** 2
    neg = np.abs(U[n - k]) ** 2
    jk = pos - neg
    odd = k % 2 == 1
    total = float(np.sum(np.abs(U) ** 2))  # = 1 (Parseval on the grid)
    even_energy = float(np.abs(U[0]) ** 2 + np.sum(pos[~odd] + neg[~odd]) + np.abs(U[h]) ** 2)
    anti = float(np.sum(neg[odd]))
    sum_j_odd = float(np.sum(jk[odd]))
    sympl = float(np.sum(k * jk))
    a_vec = np.conj(U[k]) + U[n - k]  # dPhi(1)
    b_vec = 1j * (np.conj(U[k]) - U[n - k])  # dPhi(i)
    aa = float(np.sum(np.abs(a_vec) ** 2))
    bb = float(np.sum(np.abs(b_vec) ** 2))
    ab = float(np.real(np.sum(a_vec * np.conj(b_vec))))
    j_phi = math.sqrt(max(aa * bb - ab * ab, 0.0))  # 2-Jacobian of Phi into C^infinity
    return {
        "parseval": total,
        "loss_odd": total - sum_j_odd,  # D_odd = 1 - sum_{k odd} J_k
        "even_energy": even_energy,
        "anti_energy": anti,
        "sum_J_odd": sum_j_odd,
        "sympl": sympl,  # sum_k k J_k
        "J_Phi": j_phi,
    }


def hemisphere_section(n_fft: int) -> dict:
    out: dict = {}
    log("== Hemisphere ==")
    # (1) closed form of beta_k vs FFT, and boundary values 4/(pi k^2)
    ks = np.arange(1, 40, 2)
    err_closed = 0.0
    for c in (0.3, 0.7, 0.95):
        bf = beta_fft(c, int(ks[-1]))[ks - 1]
        bc = np.array([beta_closed(int(k), c) for k in ks])
        err_closed = max(err_closed, float(np.max(np.abs(bf - bc))))
    b1 = np.array([float(beta_closed(int(k), 1.0)) for k in ks])
    err_b1 = float(np.max(np.abs(b1 - 4.0 / (PI * ks**2))))
    even_fft = float(np.max(np.abs(np.fft.rfft(np.arccos(
        0.8 * np.cos(TWO_PI * np.arange(1 << 12) / (1 << 12)))).real[2:80:2]) / (1 << 12)))
    log(f"beta_k closed form vs FFT: max |diff| = {err_closed:.2e} (c = 0.3, 0.7, 0.95)")
    log(f"beta_k(1) vs 4/(pi k^2):   max |diff| = {err_b1:.2e};  even modes of f_p: "
        f"{even_fft:.1e}")
    out["beta_closed_vs_fft"] = err_closed
    out["beta_boundary_error"] = err_b1
    out["beta_table"] = {f"{c}": [float(beta_closed(k, c)) for k in (1, 3, 5, 7)]
                         for c in (0.25, 0.5, 0.75, 0.9, 1.0)}

    # (2) radial Jacobian vs the direction-field Jacobian (spherical geometry + FFT)
    err_j = 0.0
    for r in (0.15, 0.5, 1.0, 1.4):
        U = hemisphere_uhat(r, n_fft)
        nn = len(U)
        for k in (1, 3, 5, 7):
            jd = abs(U[k]) ** 2 - abs(U[nn - k]) ** 2
            err_j = max(err_j, abs(jd - float(radial_jacobian(k, math.cos(r)))))
    log(f"J_k radial formula vs direction-field FFT: max |diff| = {err_j:.2e}")
    out["jacobian_radial_vs_direction"] = err_j

    # (3) per-mode Stokes fluxes by quadrature of the radial Jacobian
    s, w = np.polynomial.legendre.leggauss(400)
    s = 0.5 * (s + 1.0)
    w = 0.5 * w
    r = 0.5 * PI * s**2
    jac_r = PI * s  # dr/ds
    rows = []
    for k in (1, 3, 5, 7, 9):
        val = TWO_PI * float(np.sum(w * jac_r * np.cos(r) * radial_jacobian(k, np.cos(r))))
        rows.append({"k": k, "flux_quadrature": val, "flux_exact": flux(k)})
    err_flux = max(abs(x["flux_quadrature"] - x["flux_exact"]) for x in rows)
    log(f"Stokes fluxes int J_k = 16/(pi k^3): max quadrature error = {err_flux:.2e}")
    out["flux_check"] = rows

    # (4) loss profile: integrate pointwise terms over the hemisphere (Gauss in s, r = pi/2 s^2)
    s, w = np.polynomial.legendre.leggauss(240)
    s = 0.5 * (s + 1.0)
    w = 0.5 * w
    terms = [loss_terms(hemisphere_uhat(0.5 * PI * si * si, n_fft)) for si in s]
    weight = TWO_PI * w * PI * s * np.cos(0.5 * PI * s**2)

    def integ(key: str) -> float:
        return float(np.sum(weight * np.array([t[key] for t in terms])))

    area = float(np.sum(weight))
    tot = {key: integ(key) for key in ("loss_odd", "even_energy", "anti_energy", "sum_J_odd",
                                       "sympl", "J_Phi", "parseval")}
    log(f"area (quadrature) = {area:.10f}   (2 pi = {TWO_PI:.10f})")
    log(f"int sum_k J_k     = {tot['sum_J_odd']:.8f}   (14 zeta(3)/pi = {CLZ:.8f})")
    log(f"int loss D_odd    = {tot['loss_odd']:.8f}   (2 pi - 14 zeta(3)/pi = {LOSS_HEMI:.8f})")
    log(f"  of which even/non-antipodal energy = {tot['even_energy']:.2e}, "
        f"2 x anti-holomorphic = {2 * tot['anti_energy']:.8f}")
    log(f"int sum_k k J_k   = {tot['sympl']:.8f}   (symplectic: equals area 2 pi)")
    log(f"int J_Phi         = {tot['J_Phi']:.8f}   (area of the Fourier image in C^inf)")
    log(f"  L2 distortion loss   2 pi - int J_Phi = {TWO_PI - tot['J_Phi']:.6f}")
    log(f"  non-holomorphic loss int (J_Phi - sum J) = {tot['J_Phi'] - tot['sum_J_odd']:.6f}")
    out["integrals"] = tot
    out["area_quadrature"] = area

    # pointwise profile and boundary layer (cumulative loss within distance t of the boundary)
    prof = []
    for rr in (0.01, 0.05, 0.1, 0.2, 0.4, 0.6, 0.8, 1.0, 1.2, 1.4, 1.55):
        lt = loss_terms(hemisphere_uhat(rr, n_fft))
        prof.append({"r": rr, "D": lt["loss_odd"], "anti2": 2 * lt["anti_energy"],
                     "sum_J": lt["sum_J_odd"], "sympl": lt["sympl"], "J_Phi": lt["J_Phi"]})
    log("pointwise:   r     D=1-sum J   2*anti    sum kJ_k   J_Phi")
    for row in prof:
        log(f"          {row['r']:5.2f}  {row['D']:9.6f}  {row['anti2']:9.6f}  "
            f"{row['sympl']:9.6f}  {row['J_Phi']:8.6f}")
    out["profile"] = prof

    sg = np.linspace(0.0, 1.0, 801)[1:]
    dvals = np.array([loss_terms(hemisphere_uhat(0.5 * PI * x * x, n_fft))["loss_odd"]
                      for x in sg])
    rg = 0.5 * PI * sg**2
    dens = TWO_PI * dvals * np.cos(rg) * PI * sg
    cum = np.concatenate([[0.0], np.cumsum(0.5 * (dens[1:] + dens[:-1]) * np.diff(sg))])
    cum += 0.5 * dens[0] * sg[0]
    layer = []
    for tdist in (0.1, 0.25, 0.5, 0.75, 1.0, PI / 2):
        frac = float(np.interp(tdist, rg, cum)) / float(cum[-1])
        area_frac = math.sin(tdist)  # hemisphere area within distance t of the boundary / 2 pi
        layer.append({"t": tdist, "loss_fraction": frac, "area_fraction": area_frac})
        log(f"  loss within distance {tdist:4.2f} of the boundary: {100 * frac:5.1f}% "
            f"(area there: {100 * area_frac:5.1f}%)")
    out["boundary_layer"] = layer

    # (5) per-mode budget and convergence of partial sums
    modes = []
    for k in range(1, 22, 2):
        modes.append({"k": k, "R_k": 4.0 / (PI * k * k), "bessel_flux": flux(k),
                      "symplectic_share": k * flux(k), "loss": (k - 1) * flux(k)})
    log(" k   flux 16/(pi k^3)   area share 16/(pi k^2)   loss (k-1) flux")
    for m in modes[:8]:
        log(f"{m['k']:2d}   {m['bessel_flux']:.6f}          {m['symplectic_share']:.6f}"
            f"                 {m['loss']:.6f}")
    out["modes"] = modes
    conv = []
    for nmax in (1, 3, 5, 9, 17, 33, 65, 129, 257, 1025):
        kk = np.arange(1, nmax + 1, 2, dtype=float)
        s_b = float(np.sum(16.0 / (PI * kk**3)))
        s_s = float(np.sum(16.0 / (PI * kk**2)))
        conv.append({"N": nmax, "bessel": s_b, "gap_bessel": CLZ - s_b,
                     "symplectic": s_s, "gap_symplectic": TWO_PI - s_s})
    log("  N     sum_{k<=N} 16/(pi k^3)  gap    sum 16/(pi k^2)  gap to 2 pi")
    for row in conv:
        log(f"{row['N']:5d}   {row['bessel']:.8f}  {row['gap_bessel']:.1e}   "
            f"{row['symplectic']:.6f}   {row['gap_symplectic']:.1e}")
    out["partial_sums"] = conv
    abel = []
    kk = np.arange(1, 400001, 2, dtype=float)
    for x in (0.5, 0.9, 0.99, 0.999):
        val = float(np.sum(16.0 / PI * x**kk / kk**2))
        abel.append({"r2": x, "flux": val})
    log("Abel-regularised symplectic flux (16/pi) sum r^(2k)/k^2: " + ", ".join(
        f"r^2={a['r2']}: {a['flux']:.5f}" for a in abel))
    out["abel_flux"] = abel
    return out


# ----------------------------------------------------------------------------------------
# Piecewise-linear phase maps ("fans") and their Fourier coefficients
# ----------------------------------------------------------------------------------------


def pieces_uhat(ell: np.ndarray, a: np.ndarray, s: np.ndarray, kmax: int) -> np.ndarray:
    """Coefficients u^(n), |n| <= kmax, of u = exp(i psi) with psi linear on consecutive
    pieces: piece j covers [t_j, t_j + ell_j) (t_0 = 0) and psi = s_j + (a_j/ell_j)(t - t_j).
    Inputs (B, P); output (B, 2 kmax + 1), column kmax + n <-> frequency n."""
    t0 = np.cumsum(ell, axis=1) - ell
    n = np.arange(-kmax, kmax + 1, dtype=float)
    x = a[:, :, None] - n[None, None, :] * ell[:, :, None]
    ph = s[:, :, None] - n[None, None, :] * t0[:, :, None] + 0.5 * x
    return (ell[:, :, None] * np.sinc(x / TWO_PI) * np.exp(1j * ph)).sum(axis=1) / TWO_PI


def jac_from_uhat(uh: np.ndarray, kmax: int) -> np.ndarray:
    """(B, 2 kmax + 1) coefficients -> (B, kmax) Jacobians J_k = |u^(k)|^2 - |u^(-k)|^2."""
    k = np.arange(1, kmax + 1)
    return np.abs(uh[:, kmax + k]) ** 2 - np.abs(uh[:, kmax - k]) ** 2


def fan_starts(a: np.ndarray, gap: np.ndarray, tau: np.ndarray) -> np.ndarray:
    """Direction starts: the arcs (a_j, then gap_j) are laid counterclockwise in tau order."""
    ag = np.take_along_axis(a + gap, tau, axis=1)
    s_t = np.cumsum(ag, axis=1) - ag
    s = np.empty_like(s_t)
    np.put_along_axis(s, tau, s_t, axis=1)
    return s


def ribbon_genus(order) -> int:
    """Genus of the ribbon graph (boundary circle + fan from p) of a cyclic pattern.

    Pieces 0..P-1 are in boundary order; ``order`` lists them in counterclockwise direction
    order at p. Identity order = planar (genus 0) fan."""
    P = len(order)
    succ = {order[i]: order[(i + 1) % P] for i in range(P)}

    def rev(d):
        kind, i = d
        if kind == 0:
            return (1, i)
        if kind == 1:
            return (0, i)
        if kind == 2:
            return (3, (i + 1) % P)
        return (2, (i - 1) % P)

    def rot(d):  # counterclockwise successor at the tail vertex
        kind, i = d
        if kind == 0:
            return (0, succ[i])
        return {2: (1, i), 1: (3, i), 3: (2, i)}[kind]

    seen: set = set()
    faces = 0
    for kind in range(4):
        for i in range(P):
            d = (kind, i)
            if d in seen:
                continue
            faces += 1
            while d not in seen:
                seen.add(d)
                d = rot(rev(d))
    twice = 1 + P - faces
    assert twice % 2 == 0 and twice >= 0
    return twice // 2


def base_patterns(mmax: int, gmax: int) -> list:
    pats = []
    for m in range(1, mmax + 1):
        for perm in itertools.permutations(range(1, m)):
            order = (0,) + perm
            g = ribbon_genus(order)
            if g <= gmax:
                pats.append((order, g))
    return pats


def odd_patterns(mh_max: int, gmax: int) -> list:
    """Antipodally symmetric fans: a half-fan on [0, pi) with linear direction order ``lin`` in
    [0, pi) and flips; block b + mh is the antipodal copy of b. Returns (lin, flips, genus)."""
    pats = []
    for mh in range(1, mh_max + 1):
        for lin in itertools.permutations(range(mh)):
            for flips in itertools.product((0, 1), repeat=mh):
                if flips[lin[0]] == 1:
                    continue  # global rotation by pi flips everything
                low = [b if flips[b] == 0 else b + mh for b in lin]
                high = [b + mh if flips[b] == 0 else b for b in lin]
                g = ribbon_genus(low + high)
                if g <= gmax:
                    pats.append((lin, flips, g))
    return pats


# ----------------------------------------------------------------------------------------
# Classes of direction fields: samplers and parametrised evaluators for local ascent
# ----------------------------------------------------------------------------------------


def _dirichlet(rng, alpha: float, size: int) -> np.ndarray:
    x = rng.gamma(alpha, 1.0, size=size) + 1e-12
    return x / x.sum()


class FanClass:
    """Fans of ribbon genus <= g: base pattern, blow-up into monotone sub-pieces, gaps."""

    def __init__(self, gmax: int, mmax: int, max_sub: int, odd: bool = False):
        self.odd = odd
        self.gmax = gmax
        self.max_sub = max_sub
        if odd:
            self.pats = odd_patterns(mmax, gmax)
        else:
            self.pats = base_patterns(mmax, gmax)
        by_m: dict = {}
        for p in self.pats:
            by_m.setdefault(len(p[0]), []).append(p)
        self.by_m = by_m
        self.ms = sorted(by_m)
        self.pmax = mmax * max_sub * (2 if odd else 1)

    def random_structure(self, rng):
        m = self.ms[rng.integers(len(self.ms))]
        pat = self.by_m[m][rng.integers(len(self.by_m[m]))]
        subs = rng.integers(1, self.max_sub + 1, size=m)
        return (pat, tuple(int(x) for x in subs))

    def tau_of(self, struct) -> np.ndarray:
        pat, subs = struct
        first = np.concatenate([[0], np.cumsum(subs)])
        if not self.odd:
            order = pat[0]
            tau = [j for b in order for j in range(first[b], first[b + 1])]
            return np.array(tau)
        lin, flips, _ = pat
        ph = int(first[-1])  # pieces in the first half
        low = [j if flips[b] == 0 else j + ph for b in lin for j in range(first[b], first[b + 1])]
        high = [j + ph if flips[b] == 0 else j for b in lin
                for j in range(first[b], first[b + 1])]
        return np.array(low + high)

    def nparams(self, struct) -> int:
        P = int(sum(struct[1]))
        return 3 * P

    def evaluate(self, struct, Z: np.ndarray, kmax: int) -> np.ndarray:
        """Z (B, 3P): logits of piece lengths, direction lengths, gaps -> J (B, kmax)."""
        P = int(sum(struct[1]))
        tau = self.tau_of(struct)
        e = np.exp(Z[:, :P] - Z[:, :P].max(axis=1, keepdims=True))
        ag = np.exp(Z[:, P:] - Z[:, P:].max(axis=1, keepdims=True))
        half = PI if self.odd else TWO_PI
        ell = half * e / e.sum(axis=1, keepdims=True)
        ag = half * ag / ag.sum(axis=1, keepdims=True)
        a, gap = ag[:, :P], ag[:, P:]
        if not self.odd:
            s = fan_starts(a, gap, np.broadcast_to(tau, a.shape).copy())
            return jac_from_uhat(pieces_uhat(ell, a, s, kmax), kmax)
        # odd fans: lay the half arcs in [0, pi) in tau-low order; copies at +pi
        B = Z.shape[0]
        a2 = np.concatenate([a, a], axis=1)
        g2 = np.concatenate([gap, gap], axis=1)
        tau2 = np.broadcast_to(tau, (B, 2 * P)).copy()
        s2 = fan_starts(a2, g2, tau2)
        s2 = s2 - s2[:, [tau[0]]]  # first arc of the circle starts at 0
        ell2 = np.concatenate([ell, ell], axis=1)
        return jac_from_uhat(pieces_uhat(ell2, a2, s2, kmax), kmax)

    def random_params(self, rng, struct) -> np.ndarray:
        P = int(sum(struct[1]))
        ae = rng.choice([0.3, 0.7, 1.5, 4.0])
        aa = rng.choice([0.3, 0.7, 1.5, 4.0])
        ell = _dirichlet(rng, ae, P)
        av = _dirichlet(rng, aa, P)
        mode = rng.random()
        if mode < 0.4:
            gap = np.full(P, 1e-9)
        elif mode < 0.7:
            gap = _dirichlet(rng, aa, P) * (rng.random(P) < 0.4) + 1e-9
        else:
            gap = _dirichlet(rng, aa, P)
        frac = rng.uniform(0.0, 0.6) if mode >= 0.4 else 0.0
        ag = np.concatenate([(1.0 - frac) * av, frac * gap / gap.sum() + 1e-12])
        return np.concatenate([np.log(ell), np.log(ag)])

    def sample_J(self, rng, n: int, kmax: int, batch: int = 256):
        """Random members, grouped by structure size for batched evaluation."""
        structs = [self.random_structure(rng) for _ in range(n)]
        Js = np.empty((n, kmax))
        groups: dict = {}
        for i, st in enumerate(structs):
            groups.setdefault(st, []).append(i)
        params = [None] * n
        for st, idx in groups.items():
            Z = np.stack([self.random_params(rng, st) for _ in idx])
            for i, z in zip(idx, Z):
                params[i] = z
            for b0 in range(0, len(idx), batch):
                sl = idx[b0:b0 + batch]
                Js[sl] = self.evaluate(st, Z[b0:b0 + batch], kmax)
        return Js, structs, params


class FreeClass:
    """Arbitrary unimodular fields (``odd``: with u(t + pi) = -u(t)): piecewise-linear phases
    with arbitrary slopes and offsets, plus pure modes and smooth phases."""

    def __init__(self, odd: bool, pieces: int = 10):
        self.odd = odd
        self.pieces = pieces

    def random_structure(self, rng):
        return (int(rng.integers(1, self.pieces + 1)),)

    def nparams(self, struct) -> int:
        return 3 * struct[0]

    def evaluate(self, struct, Z: np.ndarray, kmax: int) -> np.ndarray:
        P = struct[0]
        e = np.exp(Z[:, :P] - Z[:, :P].max(axis=1, keepdims=True))
        half = PI if self.odd else TWO_PI
        ell = half * e / e.sum(axis=1, keepdims=True)
        s = Z[:, P:2 * P]
        a = Z[:, 2 * P:]
        if self.odd:
            ell = np.concatenate([ell, ell], axis=1)
            s = np.concatenate([s, s + PI], axis=1)
            a = np.concatenate([a, a], axis=1)
        return jac_from_uhat(pieces_uhat(ell, a, s, kmax), kmax)

    def random_params(self, rng, struct) -> np.ndarray:
        P = struct[0]
        ell = _dirichlet(rng, rng.choice([0.3, 1.0, 3.0]), P)
        s = rng.uniform(0.0, TWO_PI, P)
        a = rng.normal(0.0, rng.choice([0.5, 2.0, 8.0]), P)
        return np.concatenate([np.log(ell), s, a])

    def structured_J(self, kmax: int, rng) -> np.ndarray:
        rows = []
        ks = range(1, kmax + 1, 2) if self.odd else range(1, kmax + 1)
        for k in ks:
            e = np.zeros(kmax)
            e[k - 1] = 1.0
            rows += [e, -e]  # u = e^{+ikt}, e^{-ikt}
        n = 1024
        t = TWO_PI * np.arange(n) / n
        for _ in range(400):
            w = int(rng.integers(-4, 5))
            if self.odd and w % 2 == 0:
                w += 1
            phi = w * t
            for m in range(1, 7):
                if self.odd and m % 2 == 1:
                    continue
                amp = rng.normal(0.0, 1.5 / m)
                phi = phi + amp * np.cos(m * t + rng.uniform(0, TWO_PI))
            U = np.fft.fft(np.exp(1j * phi)) / n
            k = np.arange(1, kmax + 1)
            rows.append(np.abs(U[k]) ** 2 - np.abs(U[n - k]) ** 2)
        return np.array(rows)

    def sample_J(self, rng, n: int, kmax: int, batch: int = 256):
        structs = [self.random_structure(rng) for _ in range(n)]
        Js = np.empty((n, kmax))
        params = [None] * n
        groups: dict = {}
        for i, st in enumerate(structs):
            groups.setdefault(st, []).append(i)
        for st, idx in groups.items():
            Z = np.stack([self.random_params(rng, st) for _ in idx])
            for i, z in zip(idx, Z):
                params[i] = z
            for b0 in range(0, len(idx), batch):
                Js[idx[b0:b0 + batch]] = self.evaluate(st, Z[b0:b0 + batch], kmax)
        return Js, structs, params


def hemisphere_rows(kmax: int, n_fft: int = 1 << 12) -> np.ndarray:
    """Direction fields of the hemisphere (monotone, odd) at several latitudes."""
    rows = []
    k = np.arange(1, kmax + 1)
    for r in np.linspace(0.05, 1.5, 30):
        U = hemisphere_uhat(float(r), n_fft)
        rows.append(np.abs(U[k]) ** 2 - np.abs(U[len(U) - k]) ** 2)
    return np.array(rows)


def ascend(rng, cls, struct, z0: np.ndarray, cvec: np.ndarray, kmax: int,
           iters: int = 120, pop: int = 32, sigma: float = 0.5):
    """(1, pop) evolution strategy maximising sum_k c_k J_k(u) within one structure."""
    z = z0.copy()
    fz = float(cls.evaluate(struct, z[None, :], kmax) @ cvec)
    for _ in range(iters):
        cand = z[None, :] + sigma * rng.standard_normal((pop, z.size))
        vals = cls.evaluate(struct, cand, kmax) @ cvec
        j = int(np.argmax(vals))
        if vals[j] > fz:
            z, fz = cand[j], float(vals[j])
            sigma *= 1.3
        else:
            sigma *= 0.8
        if sigma < 1e-4:
            break
    return z, fz


def solve_lp(rows: np.ndarray, fl: np.ndarray, cmax: float) -> tuple:
    res = linprog(-fl, A_ub=rows, b_ub=np.ones(len(rows)),
                  bounds=[(-cmax, cmax)] * len(fl), method="highs")
    if res.status != 0:
        raise RuntimeError(f"LP failed: {res.message}")
    return res.x, float(-res.fun)


def adversary(rng, cls, cvec, kmax, n_samples, n_refine, iters):
    Js, structs, params = cls.sample_J(rng, n_samples, kmax)
    vals = Js @ cvec
    order = np.argsort(-vals)
    found_J = [Js[i] for i in order[:200] if vals[i] > 1.0]
    found_meta = []
    best = float(vals[order[0]])
    best_meta = structs[order[0]]
    for i in order[:n_refine]:
        z, fz = ascend(rng, cls, structs[i], params[i], cvec, kmax, iters=iters)
        jrow = cls.evaluate(structs[i], z[None, :], kmax)[0]
        if fz > 1.0:
            found_J.append(jrow)
            found_meta.append((structs[i], fz))
        if fz > best:
            best, best_meta = fz, structs[i]
    return found_J, best, best_meta


def describe_struct(cls, st) -> str:
    if isinstance(cls, FreeClass):
        return f"{st[0]}-piece free phase"
    pat, subs = st
    if cls.odd:
        return f"odd: lin={pat[0]} flips={pat[1]} genus={pat[2]} subs={subs}"
    return f"order={pat[0]} genus={pat[1]} subs={subs}"


def weights_lp(name: str, cls, kmax: int, rng, rounds: int, n_samples: int, n_refine: int,
               iters: int, extra_rows: np.ndarray | None, cmax: float) -> dict:
    t_start = time.time()
    fl = np.array([flux(k) for k in range(1, kmax + 1)])
    rows, _, _ = cls.sample_J(rng, n_samples, kmax)
    if isinstance(cls, FreeClass):
        rows = np.vstack([rows, cls.structured_J(kmax, rng)])
    if extra_rows is not None:
        rows = np.vstack([rows, extra_rows])
    history = []
    cvec, val = solve_lp(rows, fl, cmax)
    for rd in range(rounds):
        found, best, _ = adversary(rng, cls, cvec, kmax, n_samples, n_refine, iters)
        history.append({"round": rd, "lp_value": val, "max_comass_found": best,
                        "rows": int(len(rows))})
        log(f"  [{name}] round {rd:2d}: LP {val:.6f}  comass found {best:.6f}  "
            f"rows {len(rows)}")
        if best <= 1.0 + 1e-7:
            break
        rows = np.vstack([rows] + [np.array(found)])
        cvec, val = solve_lp(rows, fl, cmax)
    # final check with a larger search
    _, best, meta = adversary(rng, cls, cvec, kmax, 3 * n_samples, 3 * n_refine, 2 * iters)
    best = max(best, 1.0)
    checked = val / best
    log(f"  [{name}] LP value {val:.6f}; final search comass {best:.6f}; "
        f"value/comass {checked:.6f} ({checked / TWO_PI:.4f} of 2 pi); "
        f"{time.time() - t_start:.1f}s")
    log(f"  [{name}] worst field found: {describe_struct(cls, meta)}")
    return {"class": name, "kmax": kmax, "lp_value": val, "final_comass_found": best,
            "value_over_comass": checked, "ratio_to_2pi": checked / TWO_PI,
            "uniform_ceiling": float(np.sum(fl)),
            "symplectic_ceiling": float(np.sum(fl * np.arange(1, kmax + 1))),
            "weights": [float(x) for x in cvec], "history": history,
            "worst_struct": describe_struct(cls, meta), "seconds": time.time() - t_start}


def weights_section(args) -> dict:
    log("== Weights LP (cutting planes; search-based estimates, not certificates) ==")
    rng = np.random.default_rng(args.seed)
    kmax = args.kmax
    out = {"kmax": kmax, "classes": []}
    fl = np.array([flux(k) for k in range(1, kmax + 1)])
    log(f"K = {kmax}: uniform ceiling sum flux_k = {fl.sum():.6f}, symplectic ceiling "
        f"sum k flux_k = {np.sum(fl * np.arange(1, kmax + 1)):.6f}")
    hemi = hemisphere_rows(kmax)
    specs = []
    want = args.classes.split(",")
    if "all" in want:
        specs.append(("all-unimodular", FreeClass(odd=False), None))
    if "odd" in want:
        specs.append(("odd-unimodular", FreeClass(odd=True), None))
    if "fan0" in want:
        specs.append(("fan-genus0", FanClass(0, 1, args.max_sub_mono), hemi))
    if "fan0odd" in want:
        specs.append(("fan-genus0-odd", FanClass(0, 2, args.max_sub, odd=True), hemi))
    if "fan1" in want:
        specs.append(("fan-genus<=1", FanClass(1, args.mmax, args.max_sub), hemi))
    if "fan2" in want:
        specs.append(("fan-genus<=2", FanClass(2, args.mmax, args.max_sub), hemi))
    if "fan2odd" in want:
        specs.append(("fan-genus<=2-odd", FanClass(2, 3, args.max_sub, odd=True), hemi))
    for name, cls, extra in specs:
        if isinstance(cls, FanClass):
            gs = [p[-1] for p in cls.pats]
            log(f" class {name}: {len(cls.pats)} base patterns, genus counts "
                f"{ {g: gs.count(g) for g in sorted(set(gs))} }")
        res = weights_lp(name, cls, kmax, rng, args.rounds, args.samples, args.refine,
                         args.iters, extra, cmax=4.0 * kmax)
        out["classes"].append(res)
    log("summary (estimates):  class            value/comass   of 2 pi   weights c_1..c_9")
    for r in out["classes"]:
        w = ", ".join(f"{x:.2f}" for x in r["weights"][:9])
        log(f"  {r['class']:18s} {r['value_over_comass']:.6f}   {r['ratio_to_2pi']:.4f}   {w}")
    return out


# ----------------------------------------------------------------------------------------
# Symplectic calibration checks
# ----------------------------------------------------------------------------------------


def sympl_W_formula(ell, a, s) -> float:
    """lim_{r->1} sum_n n r^(2|n|) |u^(n)|^2 = (sum a_j + sum_j sin(jump_j)) / 2 pi."""
    P = len(ell)
    jumps = [s[(j + 1) % P] - (s[j] + a[j]) for j in range(P)]
    return (float(np.sum(a)) + float(np.sum(np.sin(jumps)))) / TWO_PI


def symplectic_section(rng) -> dict:
    log("== Symplectic calibration sum_k k r^(2k) dx_k ^ dy_k ==")
    out: dict = {}
    # (1) RKC bound on monotone fans: W_r <= 1
    mono = FanClass(0, 1, 12)
    worst = {}
    for r2 in (0.5, 0.9, 0.98):
        kmax = {0.5: 60, 0.9: 300, 0.98: 1200}[r2]
        n = np.arange(-kmax, kmax + 1)
        wts = n * r2 ** np.abs(n)
        best = -1.0
        for _ in range(40):
            st = mono.random_structure(rng)
            Z = np.stack([mono.random_params(rng, st) for _ in range(25)])
            P = int(sum(st[1]))
            e = np.exp(Z[:, :P])
            ell = TWO_PI * e / e.sum(axis=1, keepdims=True)
            ag = np.exp(Z[:, P:])
            ag = TWO_PI * ag / ag.sum(axis=1, keepdims=True)
            a, gap = ag[:, :P], ag[:, P:]
            s = fan_starts(a, gap, np.broadcast_to(mono.tau_of(st), a.shape).copy())
            uh = pieces_uhat(ell, a, s, kmax)
            best = max(best, float(np.max(np.abs(uh) ** 2 @ wts)))
        worst[r2] = best
    log("RKC: max over 1000 random monotone fans of sum n r^(2|n|) |u^(n)|^2: " + ", ".join(
        f"r^2={k}: {v:.6f}" for k, v in worst.items()) + "  (theory: <= 1)")
    out["rkc_max_monotone"] = {str(k): v for k, v in worst.items()}

    # (2) jump formula vs symmetric partial sums
    checks = []
    configs = {
        "boundary point (2 jumps of pi)": ([PI, PI], [0.0, 0.0], [0.0, PI]),
        "monotone, 3 equal jumps": ([TWO_PI / 3] * 3, [0.0] * 3, [0.0, TWO_PI / 3, 2 * TWO_PI / 3]),
        "monotone, continuous + jumps": ([2.0, 2.5, TWO_PI - 4.5], [1.0, 1.5, 1.0],
                                         [0.0, 1.8, 4.0]),
        "3-reversal (genus 1)": ([TWO_PI / 3] * 3, [TWO_PI / 3] * 3,
                                 [4 * PI / 3, 2 * PI / 3, 0.0]),
    }
    for label, (ell, a, s) in configs.items():
        ell_a, a_a, s_a = (np.array([x]) for x in (ell, a, s))
        vals = []
        for nmax in (500, 5000, 50000):
            uh = pieces_uhat(ell_a, a_a, s_a, nmax)[0]
            n = np.arange(-nmax, nmax + 1)
            vals.append(float(np.sum(n * np.abs(uh) ** 2)))
        order = [int(np.argsort(s)[i]) for i in range(len(s))]
        g = ribbon_genus(order) if len(set(order)) == len(order) else None
        formula = sympl_W_formula(np.array(ell), np.array(a), np.array(s))
        checks.append({"config": label, "formula": formula, "partial_sums": vals, "genus": g})
        log(f"  {label:32s} formula {formula:.6f}  partial sums {vals[0]:.5f} {vals[1]:.5f} "
            f"{vals[2]:.6f}")
    out["jump_formula"] = checks

    # (3) symplectic comass on genus-1 and genus-2 fans (closed-form W, local ascent)
    res = {}
    for gmax in (1, 2):
        cls = FanClass(gmax, 6, 1)
        best, best_pat = 0.0, None
        for pat in cls.pats:
            if pat[1] != gmax:
                continue
            m = len(pat[0])
            st = (pat, (1,) * m)
            tau = cls.tau_of(st)

            def W(z, m=m, tau=tau):
                e = np.exp(z[:m] - z[:m].max())
                ell = TWO_PI * e / e.sum()
                ag = np.exp(z[m:] - z[m:].max())
                ag = TWO_PI * ag / ag.sum()
                a, gap = ag[:m], ag[m:]
                s = fan_starts(a[None], gap[None], tau[None])[0]
                return sympl_W_formula(ell, a, s)

            for _ in range(6):
                z = rng.normal(0, 1, 3 * m)
                fz = W(z)
                sig = 0.5
                for _ in range(300):
                    cand = z + sig * rng.standard_normal(3 * m)
                    fc = W(cand)
                    if fc > fz:
                        z, fz, sig = cand, fc, sig * 1.3
                    else:
                        sig *= 0.85
                    if sig < 1e-5:
                        break
                if fz > best:
                    best, best_pat = fz, pat[0]
        res[gmax] = {"max_W": best, "pattern": list(best_pat)}
        log(f"  max symplectic W over fans of genus exactly {gmax} (<= 6 blocks): {best:.6f} "
            f"pattern {best_pat}  -> symplectic form alone proves 2 pi / W = "
            f"{TWO_PI / best:.4f}")
    out["twisted_max_W"] = {str(k): v for k, v in res.items()}
    return out


# ----------------------------------------------------------------------------------------
# Literal profile program: odd modes are blind to the antipodal constraint
# ----------------------------------------------------------------------------------------


def profile_section() -> dict:
    log("== Profile LP: Fourier coefficients of 1-Lipschitz profiles, with/without antipodal ==")
    n = 360
    h = TWO_PI / n
    th = h * np.arange(n)
    rows, rhs = [], []
    for j in range(n):  # |f_{j+1} - f_j| <= h
        r1 = np.zeros(n)
        r1[(j + 1) % n], r1[j] = 1.0, -1.0
        rows += [r1, -r1]
        rhs += [h, h]
    lip_A, lip_b = np.array(rows), np.array(rhs)
    anti_A = np.zeros((n // 2, n))
    for j in range(n // 2):
        anti_A[j, j] = anti_A[j, j + n // 2] = -1.0
    anti_b = -PI * np.ones(n // 2)
    out = {"coefficients": [], "pinning": []}
    for k in range(1, 9):
        obj = -(h / PI) * np.cos(k * th)
        vals = []
        for anti in (False, True):
            A = np.vstack([lip_A, anti_A]) if anti else lip_A
            b = np.concatenate([lip_b, anti_b]) if anti else lip_b
            res = linprog(obj, A_ub=A, b_ub=b, bounds=[(0.0, 4 * PI)] * n, method="highs")
            vals.append(-res.fun)
        out["coefficients"].append({"k": k, "max_without": vals[0], "max_with": vals[1]})
        log(f"  max Re Phi_{k}: without antipodal {vals[0]:.6f}, with {vals[1]:.6f} "
            f"(4/(pi k) = {4 / (PI * k):.6f})")
    # pinning: f(0) = delta. Range of Re Phi_1 with and without the antipodal constraint.
    for delta in (0.0, 0.1, 0.3, 0.7, PI / 2):
        rng_vals = []
        for anti in (False, True):
            A = np.vstack([lip_A, anti_A]) if anti else lip_A
            b = np.concatenate([lip_b, anti_b]) if anti else lip_b
            bounds = [(0.0, 4 * PI)] * n
            bounds[0] = (delta, delta)
            lo = linprog((h / PI) * np.cos(th), A_ub=A, b_ub=b, bounds=bounds, method="highs")
            hi = linprog(-(h / PI) * np.cos(th), A_ub=A, b_ub=b, bounds=bounds, method="highs")
            rng_vals.append((lo.fun, -hi.fun))
        out["pinning"].append({"delta": delta, "without": rng_vals[0], "with": rng_vals[1]})
        log(f"  f(0) = {delta:.2f}: Re Phi_1 in [{rng_vals[0][0]:.4f}, {rng_vals[0][1]:.4f}] "
            f"without, [{rng_vals[1][0]:.4f}, {rng_vals[1][1]:.4f}] with antipodal "
            f"(boundary value -4/pi = {-4 / PI:.4f})")
    return out


# ----------------------------------------------------------------------------------------


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("section", choices=["hemisphere", "symplectic", "profile", "weights", "all"])
    ap.add_argument("--out", default=None, help="write results as JSON")
    ap.add_argument("--seed", type=int, default=20261211)
    ap.add_argument("--nfft", type=int, default=1 << 14)
    ap.add_argument("--kmax", type=int, default=24, help="Fourier modes in the weights LP")
    ap.add_argument("--classes", default="all,odd,fan0,fan0odd,fan1,fan2,fan2odd")
    ap.add_argument("--rounds", type=int, default=30)
    ap.add_argument("--samples", type=int, default=4000)
    ap.add_argument("--refine", type=int, default=24)
    ap.add_argument("--iters", type=int, default=100)
    ap.add_argument("--mmax", type=int, default=6, help="max base blocks of a twisted fan")
    ap.add_argument("--max-sub", type=int, default=3, help="monotone sub-pieces per block")
    ap.add_argument("--max-sub-mono", type=int, default=16)
    args = ap.parse_args()
    t0 = time.time()
    res: dict = {"constants": {"two_pi": TWO_PI, "clz": CLZ, "loss_hemisphere": LOSS_HEMI}}
    rng = np.random.default_rng(args.seed)
    if args.section in ("hemisphere", "all"):
        res["hemisphere"] = hemisphere_section(args.nfft)
    if args.section in ("symplectic", "all"):
        res["symplectic"] = symplectic_section(rng)
    if args.section in ("profile", "all"):
        res["profile"] = profile_section()
    if args.section in ("weights", "all"):
        res["weights"] = weights_section(args)
    res["seconds"] = time.time() - t0
    log(f"done in {res['seconds']:.1f}s")
    if args.out:
        with open(args.out, "w") as fh:
            json.dump(res, fh, indent=1, default=float)
        log(f"wrote {args.out}")


if __name__ == "__main__":
    main()
