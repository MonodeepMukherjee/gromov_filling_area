# Beyond `2π²/3`: oriented calibrations, their `56ζ(3)/π²` ceiling, and a formalization plan

Source data: `benchmarks/hypercompute_breakthrough.{json,md}`, produced by
`scripts/hypercompute_systolic_breakthrough.py` (stages `all`, `strong`, `report`). Units: Mathlib
`μH[2]` (hemisphere = 8).

## 1. What the numerics say

| n | unsigned LP (`NAnchorBound`, formal) | signed LP, verified (numerical) | Fourier ceiling `R_n` | `ℓ^∞_n` filling ceiling |
|---|---|---|---|---|
| 3 | 5.848654 = 16π²/27 | 5.848654 | 5.848654 | 5.9926 |
| 5 | 6.316547 = 16π²/25 | 6.447349 (LP 6.463705; verify ratio 1.0025) | 6.481403 | 6.8079 |
| 7 | 6.445456 = 32π²/49 | **6.610220** | 6.649365 | 7.1572 |
| 9 | 6.498505 = 160π²/243 | **6.690322** | 6.697655 | 7.3519 |

- **Signed weights help, but only for oriented fillings.** The oriented (current) calibration
  `|Σ W_uv p_uv(P)| λ(B_P)/4 ≤ 1` drops the `W ≥ 0`, `|p_uv|` restriction of the covering
  argument. With the exact Busemann–Hausdorff density it gives 6.610 at `n = 7` and 6.690 at
  `n = 9`, above `2π²/3 = 6.5797`. The unsigned control at `n = 7` reproduces `32π²/49` exactly,
  which calibrates the oracle. These are **numerical**: the comass check is a heuristic search
  over the Grassmannian, and at `n = 5` a fresh verification still found a 0.25% violation (the
  reported 6.447 is rescaled by it).
- **Hard ceiling for this method: `56ζ(3)/π² ≈ 6.8205`.** On Fourier planes the comass constraints
  separate (`fourier_relaxation`), giving `R_n = 8 Σ_s |Â_s|/λ_s`, an upper bound for every signed
  constant calibration. `R_n → 56ζ(3)/π²`: odd sine coefficients `8/s³` of `2φ(π − φ)` against
  section areas `nπ/2`. Extrapolation agrees to `2·10⁻⁶`; the relation finder recovers
  `x − 56·ζ(3)/π² = 0`. So constant calibrations, signed or not, cannot reach 8.
- **The prompt's `7.5+` at `n = 5, 7, 9` is impossible** for any method factoring through the
  anchor map. The `ℓ^∞_n` filling ceilings are `6.81, 7.16, 7.35`, and `7.48` at `n = 11`.
- **Order statistics and window minima do not help.** Sorting kills the winding (covered area 0);
  window minima give lower LP values than anchors (`n = 9`: 5.655). Single maps to the sup-norm
  plane are capped at `π²/2` by the `ℓ^∞` isoperimetric inequality (best found: the quarter pair).
- **Antipodal quotient on certified meshes (genus 0–2).** The formal facts hold numerically: the
  local-isometry defect at scale `π/2` is 0, the seam systole is `π` (genus 0: 0.997π after
  discretization), `χ(M/~) = 1 − 2g`, and the double cover has genus `2g` (genus 2 for BCIK's
  `g = 1`).

## 2. Formalization plan for an oriented bound above `2π²/3`

The signed certificate needs orientation, which the abstract `IsometricFilling` does not carry.

1. **`OrientedLipschitzFilling`.** A `LipschitzParamFilling` whose parameter domain is a closed
   Jordan domain `K ⊂ ℝ²` with `param ∘ ∂K = ι` of degree 1. The round hemisphere instance
   (`HemisphereWitness`) already has this shape.
2. **Green's theorem for Lipschitz maps.** For Lipschitz `F : K → ℝ²`:
   `∫_K det DF = ∮_{∂K} F₁ dF₂`. Mathlib has the divergence theorem on boxes
   (`integral_divergence_of_hasFDerivWithinAt_off_countable`). Approximate `K` by boxes, or
   parametrize `K` by a square, as `SquareToDiskChart` does.
3. **Pointwise comass.** For `A ∈ ℝ^{n×2}` with image plane `P`:
   `|Σ W_uv det(A_u, A_v)| ≤ (4/λ(B_P)) |det|_P`. This is the per-plane LP constraint. Certify
   finitely many `W` by an exact rational argument: polygon sections of the cube plus a Lipschitz
   bound in the Grassmannian, i.e. a rigorous version of the oracle.
4. **Area formula, signed form.** `∫_K |Busemann Jacobian| ≤ μH[2](M)`. The nearly-linear piece
   machinery of `NearlyLinearN` already gives this with `|det|`; the signed version only needs
   `|Σ W det| ≤ Σ` of the pointwise bound.
5. **Boundary value.** `∮ q_u dq_v` along `ι` equals the signed area of `anchorRect` (piecewise
   linear, explicit).

Steps 2 and 3 are the substantial ones. Step 3 is the place where numerics must become a proof.
The payoff is at most `56ζ(3)/π² ≈ 6.82` (step 1 of §1). Beyond that, non-constant calibrations
are needed (`marathon_12h_higher_order_discovery.py`) or the Pu route: `AntipodalQuotientRP2`
plus uniformization of `RP²` plus `PuCrofton`.
