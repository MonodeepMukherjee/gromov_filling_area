# Goal (set 2026-12-07): unconditional `56ζ(3)/π² ≈ 6.82` for `LipschitzParamFilling`

**Why this goal.** The full conjecture (`8 ≤ μH[2]`) is open for genus ≥ 2 fillings; no known route
closes it. The best *realistic* theorem is Chen–Li–Zhong's `14ζ(3)/π` (μH form `56ζ(3)/π²`),
which beats the repo's proven `2π²/3 ≈ 6.58`. Everything except two facts is already in Lean
(`FourierJordanBound`, `FourierJordanBridge`, `FourierJordanData`, `FourierCurveWinding`).
`FourierJordanData` names the two remaining facts. Target: discharge both for
`LipschitzParamFilling` (Lipschitz param `K ⊆ ℝ² → M`), where Rademacher + area-formula
machinery (`NearlyLinear*`) already exists, giving

    theorem gromov_lipschitz_fourier_constant (F : LipschitzParamFilling M) :
        ENNReal.ofReal (56 * ζ(3).re / π ^ 2) ≤ μH[2] univ

## Milestones

1. **M1 (done, `FourierJacobianPointwise`)** — pointwise algebra of Prop. 2.4:
   `|J₂| ≤ (|∂₁|²+|∂₂|²)/2` and orthogonal invariance, giving
   `∑ⱼ |J₂ Gⱼ| ≤ ½ ∑ₖ(‖pₖ‖²+‖qₖ‖²)` for any orthogonal `U`.
2. **M2 — odd-mode gradient energy.** For a.e. `x ∈ K`, with `v(θ) = ∇(u_θ∘param)(x)` and
   `c_m = ∫ v e^{-imθ}`: `∑_{m odd>0} ‖c_m‖² ≤ 1/2·(total) ` using `‖v‖_x* ≤ 1` and the
   antipodal relation `u_θ + u_{θ+π} ≥ π`. This needs the pulled-back norm of `param`
   (Kirchheim) and a differentiation-under-the-integral step. Target statement:
   `∑ₖ (‖pₖ‖²+‖qₖ‖²)/2 ≤ 1` in the weighted normalisation of `jacobian`.
3. **M3 — `jacobian` field.** Integrate M1+M2 over `K` against the Busemann–Hausdorff
   density: `∑ⱼ ∫ J₂ Gⱼ ≤ μH[2](M)`. Reuses `NearlyLinear.sum_volume_*` partition argument.
4. **M4 — `coverage` field.** `Gⱼ∘param : K → ℂ` Lipschitz, boundary trace the Jordan curve
   `curve (mixCoeff (U j))`; `no_boundary_retraction` ⇒ `Gⱼ(M)` ⊇ interior (winding ≠ 0);
   area formula ⇒ `∫ J₂ ≥ λ(interior) = curveArea`. Jordan interior is avoided by working
   with `windNumber ≠ 0` sets (`FourierWindFubini`).
5. **M5 — assemble** `FourierJordanData` for `LipschitzParamFilling`; apply
   `area_ge_fourier_constant_of_data`; convert Riem→μH (`×4/π`); update README/REPORT.

## M2 status (2026-12-08)
- **M2a done (`OddEnergyHalf`)**: if `∑ₙ‖cₙ‖² = S` and `‖c(-n)‖ = ‖cₙ‖` then
  `∑ₖ‖c(2k+1)‖² ≤ S/2`. With `|v| ≤ 1` this gives `∑ⱼ J₂ Gⱼ ≤ 1` pointwise (M1 + M2a),
  with no antipodal input, but ONLY when the pulled-back metric at `x` is Euclidean.
- **Open scoping issue**: for a general `LipschitzParamFilling` the pulled-back metric is an
  arbitrary norm `n_x`; the Jacobian is then weighed by `4/λ(B_n)` and the Euclidean Parseval
  bound does not directly apply. Decide before M2b: numerics on random norms, or restrict the
  theorem to a Riemannian-type class (`param` with Euclidean metric derivative a.e.).
- **M2b written (`OddModeDerivative`, 2026-12-11)**: for a 1-Lipschitz family `u_θ` with a.e.
  derivative `L θ` at `x₀` and weight `‖w θ‖ ≤ 1`, `x ↦ ∫ u_θ(x)•w θ` has derivative
  `∫ (L θ).smulRight (w θ)` (Mathlib `hasFDerivAt_integral_of_dominated_loc_of_lip`).
  Scope decision: theorem restricted to Riemannian-type fillings (see numerics below).
  Remaining for M2: a.e.-in-θ differentiability at a.e. x (Fubini + Rademacher).
- **Numerics (2026-12-11, `scripts/m2_random_norm_numerics.py`)**: the pointwise odd-mode
  Jacobian sum is U-invariant, `T(v) = Σ_{m odd>0} Im(conj âₘ b̂ₘ)`, linear in each `v(θᵢ)`.
  Ratio `R(n) = sup T · λ(B_n) / (π · 1/4)` (affine-invariant; disk sup is exactly 1/4).
  Ascent lower bounds give `R > 1` for every non-Euclidean norm tried: ℓ¹/ℓ∞ ≈ 1.08,
  hexagon 1.05, ℓ³ 1.03, random polygons up to 1.13 (`benchmarks/m2_random_norms.jsonl`).
  So the Euclidean-calibrated M2 bound is FALSE pointwise for general norms; the John-ellipse
  bound only gives `R ≤ 4/π`, losing more than 56ζ(3)/π² gains over 2π²/3.
  → restrict to a Riemannian-type class (Euclidean metric derivative a.e.).

## Rules of engagement
- One new module per milestone, appended (not rewritten) to `GromovFillingArea.lean`.
- Respect `CLAUDE.md` (verify_and_log after each edit, no `sorry`/`axiom`, lines < 100).
- Do not build while the certified campaign (`run_certified_20h.sh`) is mid-build (8 GB host).
- Risks: M2 (pulled-back norm vs Euclidean gradient) is the likely obstruction; if the
  Euclidean-gradient normalisation fails for non-round metrics, fall back to the
  `RectifiableIsometricFilling` class that assumes the area formula.
