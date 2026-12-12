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
- **M2c done (`OddModeAE`, 2026-12-12)**: jointly continuous 1-Lipschitz family ⇒ for Haar-a.e.
  `x`, a.e. `u_θ` is differentiable at `x` (Rademacher + `Measure.ae_ae_comm`), and the
  weighted coefficient has derivative `∫ (fderiv (u_θ) x).smulRight (w θ)` at a.e. `x`.
- **M2d done (`OddModeEnergy`, 2026-12-12)**: `odd_gradient_energy_le`: `a²+b² ≤ 1` on
  `AddCircle T` ⇒ `∑ₖ(‖p_{2k+1}‖²+‖q_{2k+1}‖²) ≤ 1/2` (Parseval + M2a + conj symmetry).
  Glue left for M3: instantiate M2c with `α = AddCircle T`, `w = fourier (-n)`, so the
  derivative coefficients are `fourierCoeff` of `∂ᵢu_θ(x)`.
- (was) Remaining for M2 (M2d): identify these coefficients with `fourierCoeff` on `AddCircle (2π)`
  and apply Parseval (`tsum_sq_fourierCoeff`) + M2a with `‖∇u_θ(x)‖ ≤ 1` to get
  `∑ₖ (‖pₖ‖²+‖qₖ‖²)/2 ≤ 1/2·⨍‖∇u_θ‖² ≤ 1/2` at a.e. `x` (Euclidean metric).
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

## M3 status (2026-12-12)
- `FourierFrameJacobian` (PASS): `ae_mixMap_jacobian_le_frame` (frame S x, slices C-Lipschitz),
  `jac_frame_eq`. `FourierCoeffLipschitz/LineDeriv` generalized to C-Lipschitz slices.
- `FourierJacobianIntegral` (PASS): `ae_sum_abs_jac2_le` (Σ|J₂Gⱼ| ≤ ρ a.e. when
  1 ≤ ρ·|frameDet S|) and `sum_integral_jac2_le`: Σⱼ ∫_D |J₂Gⱼ| ≤ ∫_D ρ.
  This is the `jacobian` field with I n U j := ∫_D |jac2 (fderiv Gⱼ)|, Area := ∫_D ρ.
- NEXT: connect to a param class (A x θ = dist (param x) (γ θ); frame/metric from param;
  ρ = √det g = Riemannian area density; Area = μH-area via area formula) and M4 coverage.

## M3 blocker (2026-12-12)
Remaining link `∫_D ρ ≤ μH[2](M)·(π/4)` (Riemannian area density vs Hausdorff measure of the
image) is an *area formula for Lipschitz maps into a metric space* (Kirchheim). Neither Mathlib
nor this repo has it (only `RectifiableIsometricFilling.area_formula`, a hypothesis about
1-Lipschitz maps into ℓ∞³, which does not apply). Options: (a) add it as a named field of a
`RiemannianParamFilling` class (conditional theorem, same status as the Rectifiable class);
(b) prove it for C¹ immersed charts (Mathlib change of variables + Hausdorff measure on a
Riemannian manifold) - large.

## M4 status (2026-12-12)
- `FourierCoverageArea` (PASS): `volume_le_lintegral_abs_jac2`: if `G` has derivative `G'`
  within measurable `D` and `S ⊆ G '' D`, then `volume S ≤ ∫⁻_D |jac2 G'|` (Mathlib
  `addHaar_image_le_lintegral_abs_det_fderiv` via `cplxE2 : ℂ ≃ₗᵢ ℝ²`, `det = jac2`).
- NEXT (topological half): `windNumber ≠ 0` set of the boundary trace ⊆ `G '' D`
  (via `no_boundary_retraction`), and `curveArea ≤ volume {windNumber ≠ 0}`; then the
  signed-vs-absolute gap (`I n U j` uses `|jac2|`, so coverage needs only the absolute form).

## M3 DONE (2026-12-12, option (a))
`RiemannianParamFilling` (PASS): isometric filling + Lipschitz `param : E2 → M` on `dom`,
frame/density fields (`dens_spec`, `grad_le`) and the assumed `area_formula`
`ofReal(4/π ∫_dom dens) ≤ μH[2] univ`. Theorem `sum_integral_le`: for orthogonal U,
Σⱼ ∫_dom |jac2 (fderiv Gⱼ)| ≤ ∫_dom dens (= `jacobian` field, Area = ∫ dens).
NEXT: M4 coverage (needs `curveArea ≤ ∫|J₂ Gⱼ|`; covering + area formula for G_j∘param, in
the same assumed-area-formula spirit or a separate named field), then M5 assembly.
- `FourierCoverageTopology` (PASS): `even_windingNumber_map_boundaryClass` (∂ ∈ squares ⇒ any
  `N → S¹` has even boundary degree), `ofReal_integral_abs_le_volume_ne_zero`, and the assembled
  `curveArea_le_integral_abs_jac2` (coverage field, given `|w| ≤ 1` and `{w ≠ 0} ⊆ G '' D`).
- Remaining M4 hypotheses: (i) `|windNumber| ≤ 1` for `gap > 0` (embedded curve; star-shaped
  about 0 via `curve_sub_norm_ge`/`norm_dcurve_ge`); (ii) analytic `windNumber y` = topological
  degree of `θ ↦ arg(curve θ - y)` (log-lift), so odd ⇒ `y ∈ G '' D` by the parity lemma.

## M4/M5 done in named-field style (2026-12-12)
`RiemannianCLZFilling` (RiemannianCLZ.lean): RiemannianParamFilling + assumed `coverage`
(Lemma 3.4). Theorems `riemannian_bound` (14ζ(3)/π ≤ ∫dens) and `hausdorff_bound`
(56ζ(3)/π² ≤ μH[2] univ). Assumed: area_formula, coverage. Proved: jacobian (M1–M3).
Mathlib has `addHaar_image_le_lintegral_abs_det_fderiv` (non-injective, ≥ image measure) but no
multiplicity area formula and no winding/degree theory, so coverage needs both to be proved.

## Scope class written (2026-12-12, `EmbeddedParamFilling`, verified)
- `EmbeddedParamFilling M N`: `LipschitzParamFilling` + 1-Lipschitz `emb : M → ℝᴺ` that is an
  infinitesimal isometry along `param` at interior points (Nash-type; covers smooth Riemannian
  fillings). `ae_differentiableAt_embParam` (Rademacher), `parallelogram_norm_clm` (metric
  differential `‖Df·‖` is Euclidean), `abs_grad_le_metricDiff`: `|∇(u∘param) v| ≤ ‖Df v‖` for
  1-Lipschitz `u`. Next: normalize by `Df` (Gram matrix) so M2a/M2b apply verbatim; a.e.-θ
  differentiability via Fubini.
- `RiemannianFromEmbedding` (verified 2026-12-12): `EmbeddedRiemannianData M N` →
  `RiemannianParamFilling M`; `grad_le` is now a theorem from the embedding + the linear-algebra
  frame condition `‖Df(x)(S x v)‖ ≤ ‖v‖`. Open: construct `frame`/`dens` from the Gram matrix of
  `Df` (degenerate points: scale kernel directions), and the area formula (still a field).
- Item (i) DONE (PASS, no Kirszbraun): `FourierCurveWindingBound.abs_windNumber_curve_le`:
  `1 ≤ N`, `m 0 = 1`, `gap > 0`, `y ∉ range curve` ⇒ `|windNumber| ≤ 1`. Pieces:
  `WindNumberInteger` (windNumber ∈ ℤ), `WindNumberHomotopy` (constant along a homotopy
  avoiding a moving point), `WindNumberCircle` (round circle: 1 inside, 0 outside), and the
  extension `R̃ = P ∘ diskProj` (diskProj 1-Lipschitz via variational inequality) + Banach.
- Gap to `curveArea_le_integral_abs_jac2`: it asks `|w| ≤ 1` for *all* y; weaken to
  `y ∉ range curve` using `volume (range curve) = 0` (image of `(s,t) ↦ curve s`, jac2 = 0,
  via `volume_le_lintegral_abs_jac2`). Then item (ii) (`WindNumberHomotopy` also helps there).
- Gap CLOSED (`FourierCoverageCurve`, PASS): `volume_range_curve` (curve is null: image of
  `p ↦ curve (p 0)`, jac2 = 0); `curveArea_le_integral_abs_jac2_of_gap`: with `1 ≤ N`,
  `m 0 = 1`, `gap > 0`, coverage needs only `{windNumber ≠ 0} ⊆ G '' D`. That containment
  (item (ii): analytic winding ↔ topological degree + parity lemma) is the last M4 input.
- `GramFrame` (verified 2026-12-12): Gram–Schmidt frame of the δ-regularized Gram matrix of
  `Df` (`‖Df(S v)‖ ≤ ‖v‖`, `√D·|det S| = 1`, density bounded/measurable/integrable).
  `EmbeddedRiemannianData.ofGram` needs only the embedding + area formula for `√det(G+δI)`.
  Open: δ → 0 (dominated convergence: `√det(G+δI) ↓ √det G`) to use the true area formula.
- Item (ii) DONE (`WindNumberDegree`, PASS): `windNumber_even_of_notMem` (analytic winding =
  boundary degree of `p ↦ (g p - y)/‖g p - y‖` via the lift `arg(z0-y) + Im ∫₀ˢ z'/(z-y)` and
  `AddCircle.windingNumber_eq_div`; even by the parity lemma) and
  `mem_range_of_windNumber_ne_zero`: gap > 0, `g ∘ ι = curve` ⇒ `{w ≠ 0} ⊆ range g`.
- M4 now only needs the param link (M5): `range g ⊆ G '' D`, where `g` is the mixed Fourier
  map on the filling `N` and `G = g ∘ param` on the chart domain `D` (param onto `N`).
- `GramLimit` (verified 2026-12-12): δ → 0 by dominated convergence. `embedded_hausdorff_bound`:
  `56ζ(3)/π² ≤ μH[2](M)` for a Nash-embedded Lipschitz-parametrized filling, assuming only
  (a) the TRUE area formula `(4/π)∫_dom √det G ≤ μH[2]`, (b) Lemma 3.4 (`EmbCoverage`).
  Remaining unconditional work: (a) Kirchheim area formula, (b) degree/coverage argument.
- `EmbeddedAreaFormula` step 1 (verified 2026-12-12): `hausdorffMeasure_two_E2`
  (`μH[2] = (4/π)λ` on E2), projected-piece bound
  `(4/π)∫⁻_s |det D(P∘f)| ≤ μH[2](f '' s) ≤ μH[2](M)` for 1-Lipschitz `P`, `P∘f` injective on `s`.
  Next: (2) `|det(P_{x₀}∘Df(x))| ≥ √det G(x) - η` near `x₀` (P = orth. proj onto range Df(x₀));
  (3) countable partition of dom (Lusin/`exists_partition_approximatesLinearOn_of_hasFDerivWithinAt`),
  images disjoint via injectivity of `param` ⇒ sum. NOTE: needs `param` injective a.e. on dom
  (multiplicity 1) — add as hypothesis.
- `TangentProjection` step 2 (verified 2026-12-12): `exists_tangentProjection`: for any
  `A₀ : E2 →L F` and `η > 0` there is a contraction `P : F →L E2` with
  `√det(AᵀA) - η ≤ |det(P ∘ A)|` for `A` near `A₀` (explicit orthonormal tangent frame;
  `P = 0` at degenerate `A₀`). Next: step 3, countable partition + injective `param` ⇒ sum.

## Coverage DONE (2026-12-12, `CircleDistCoeff` + `CoverageLink`, PASS)
- `fourierCoeffOn_circDist`: odd coefficients of `θ ↦ ‖s - θ‖` are `-(ρₙ/2) e^{-ins}`.
- `CoverageLink`: Lipschitz image bound (Rademacher + null Lipschitz images), `fillMap` on the
  filling (`mixMap distFun = fillMap ∘ param`, Lipschitz), boundary identity
  `conj (fillMap (ι s)) = curve s`, `|jac2 (conj ∘ f)| = |jac2 f|`, and
  `coverage_of_boundary_relation` (the `coverage` field, given `boundaryClass ∈ squares` and
  `MeasurableSet dom`).
- `hausdorff_bound_of_boundary_relation`: `56ζ(3)/π² ≤ μH[2](M)` for a `RiemannianParamFilling`
  with that boundary relation. **Only remaining assumption: `area_formula`.**
- `EmbeddedAreaSum` step 3 (verified 2026-12-12): `embedded_area_formula`: for `param`
  Lipschitz and INJECTIVE on measurable finite-measure `dom`, `emb` 1-Lipschitz,
  `(4/π)∫_dom √det G ≤ μH[2](M)` — exactly the `area` hypothesis of `embedded_hausdorff_bound`.
  (`ApproxFDerivGeneral`: Mathlib's `norm_fderiv_sub_le` generalized to `E → F`.)
  CLZ for injective Nash-embedded fillings now rests only on Lemma 3.4 (`EmbCoverage`).

## GOAL REACHED (2026-12-12, `CLZUnconditional`, PASS)
`clz_hausdorff_bound`: `56ζ(3)/π² ≤ μH[2](M)` with NO assumed analytic fields. Hypotheses:
`param` Lipschitz, onto, injective on measurable finite-measure `dom`; 1-Lipschitz `emb : M → ℝᴺ`
infinitesimal isometry along `param` a.e.; boundary loop ∈ squares (every compact surface).
Combines `embedded_area_formula` (EmbeddedAreaSum), `embedded_hausdorff_bound` (GramLimit) and
`embCoverage_of_boundary_relation` (coverage from raw data; integrability via Lipschitz bound).
