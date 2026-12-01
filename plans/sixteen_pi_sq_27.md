# Plan: the rectifiable `16π²/27` filling-area bound

**Goal.** Prove in Lean, with 0 `sorry` and 0 custom axioms:

```lean
theorem rectifiable_filling_area_ge_sixteen_pi_sq_div_27 (F : RectifiableFilling M) :
    ENNReal.ofReal (16 * Real.pi ^ 2 / 27) ≤ μH[2] (univ : Set M)
```

This is `5.849` against the current `π²/2 ≈ 4.935`, an 18.5 % gain. It is the first proved bound
above `π²/2`. In Riemannian terms it says `Area ≥ 4π³/27 ≈ 0.731 · 2π`, up from `0.617 · 2π`.
It is still short of the conjecture's `8`. The `L^∞_3` ceiling of `5.993` caps this route.

## Why the definition must change

`IsometricFilling` is an arbitrary compact metric space with no retraction. REPORT §4.2 shows that
summing coordinate projections cannot beat `π²/2` for arbitrary sets, because a cube attains the
worst case. I also checked the remaining linear option, the quotient of `L^∞_3` by the diagonal
`(1,1,1)` (hexagonal norm). It gives exactly `4π²/9 ≈ 4.386` (numerically `4.38649`), so it is
no better. The gain therefore has to come from the image being 2-rectifiable.

The new class leaves `IsometricFilling` untouched, so all 72 existing targets keep building:

```lean
structure RectifiableFilling (M : Type*) [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] extends IsometricFilling M where
  param_dom : Set (Fin 2 → ℝ)
  isCompact_param_dom : IsCompact param_dom
  param : (Fin 2 → ℝ) → M
  lipschitz_param : ∃ K, LipschitzOnWith K param param_dom
  param_surj : param '' param_dom = univ
```

Every compact Riemannian surface with boundary satisfies this: take finitely many charts on
compact pieces.

## Proof on paper

Notation:
- `q = q₃ : M → (Fin 3 → ℝ)` is the distance map to three anchors at spacing `2π/3`. It is
  1-Lipschitz for the sup norm.
- `S = q(M)` is its image.
- `π_ij` are the three coordinate-pair projections onto `Fin 2 → ℝ`.

1. **Each projection covers a rectangle.** Each `π_ij(S)` contains a rectangle `R_ij` of area
   `2φ(π − φ) = 4π²/9` with `φ = 2π/3`. This is the `DiamondAreaBound` argument with general
   anchor spacing in place of `π/2`.
2. **Key inequality.** For every 2-rectifiable `S ⊂ (Fin 3 → ℝ, sup)`:
   `μH[2](S) ≥ (4/9) · Σ λ(π_ij S)`.
3. **Assembly.** `μH[2](M) ≥ μH[2](S) ≥ (4/9) · 3 · 4π²/9 = 16π²/27`. The first step holds
   because `q` is 1-Lipschitz.

Step 2 follows the standard area-formula pattern but only needs inequalities:

- **(a) Planar sets: the cube-section inequality.**
  - Let `B` lie in a 2-plane `P` and have sup-diameter `d`. Then `B ⊂ x + d·[0,1]³`, so
    `π_ij(B) ⊂ π_ij(P ∩ (x + d·[0,1]³))`.
  - **Key fact:** for every affine plane `P'`, `Σ_ij λ(π_ij(P' ∩ [0,1]³)) ≤ 9/4`. Equality holds
    for the diagonal plane through the centre, whose section is a hexagon.
  - Write the plane as `z = ax + by + c` with `|a|, |b| ≤ 1`. The claim becomes
    `(1 + |a| + |b|) · λ{(x,y) ∈ [0,1]² : 0 ≤ ax + by + c ≤ 1} ≤ 9/4`.
  - **Numerical check.** A grid search over `(a, b, c)` gives a maximum of exactly `2.25`, at
    `a = b = 1, c = −1/2`.
  - **Slack.** Any constant `K < 8/3` already beats `π²/2`, so the constant need not be sharp to
    make progress.
  - This step needs no isodiametric inequality.
- **(b) Linear images.** For an injective linear `L : ℝ² → ℝ³` and `B ⊂ ℝ²`:
  - `λ(π_ij L B) = |det π_ij L| · λ(B)`;
  - with (a), `Σ_ij |det π_ij L| λ(B) ≤ (9/4) · diam(L B)²`.
- **(c) Nearly linear pieces.** Let `g = q ∘ param`, extended to a Lipschitz map on all of `ℝ²`.
  By Rademacher, `ℝ² = N ∪ Z ∪ ⋃ₖ Aₖ`, where:
  - `N` is null. Lipschitz maps from `ℝ²` to `ℝ²` send null sets to null sets, so
    `λ(π_ij g N) = 0`.
  - On `Z`, `Dg` is not injective, so `det(π_ij Dg) = 0`. Mathlib's
    `addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` then gives `λ(π_ij g Z) = 0`.
  - Each `Aₖ` is measurable and has one injective `Lₖ` with `‖Dg − Lₖ‖ ≤ ε` and
    `‖g u − g v − Lₖ(u − v)‖ ≤ ε‖u − v‖` on `Aₖ`. The pieces are closed conditions intersected
    with `{DifferentiableAt} ∩ {‖fderiv − L‖ ≤ ε}` and countable small cells.
- **(d) Lower bound per piece.**
  - Disjointify: `Tₖ = g(Aₖ) \ ⋃_{l<k} g(A_l)`. `g` is injective on `Aₖ`, so `Tₖ` is measurable
    by Lusin–Souslin, via `MeasurableSet.image_of_continuousOn_injOn`.
  - For any cover `{Eᵢ}` of `Tₖ` by closed sets of diameter `dᵢ`, take
    `Bᵢ = Aₖ ∩ g⁻¹(Eᵢ ∩ Tₖ)`. Then:
    - `Σ_ij λ(π_ij g Bᵢ) ≤ ∫_{Bᵢ} Σ_ij |det π_ij Dg|` by `addHaar_image_le_lintegral_abs_det_fderiv`;
    - this is at most `Σ_ij |det π_ij Lₖ| λ(Bᵢ) + O(ε) λ(Bᵢ)`;
    - and that is at most `(9/4)(1 + O(ε))² dᵢ²`.
  - Taking the infimum over covers gives `μH[2](Tₖ) ≥ (4/9)(1 − O(ε)) Σ_ij λ(π_ij Tₖ)`.
  - Sum over `k`. Projections are subadditive and `μH` is additive on the disjoint measurable
    `Tₖ`. Then let `ε → 0`.

## Mathlib coverage (checked in `.lake/packages/mathlib`)

| Need | Mathlib |
| :--- | :--- |
| Rademacher | `LipschitzOnWith.ae_differentiableWithinAt`, `LipschitzWith.ae_differentiableAt` |
| measurable derivative | `measurableSet_of_differentiableAt`, `measurable_fderiv` |
| image area ≤ ∫ \|det\| | `addHaar_image_le_lintegral_abs_det_fderiv` |
| zero-Jacobian images are null | `addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` |
| measurable injective images | `MeasurableSet.image_of_continuousOn_injOn` |
| Lipschitz extension | `LipschitzOnWith.extend_pi` |
| `μH[2] = volume` on the sup-norm plane | `hausdorffMeasure_pi_real` |
| `μH` as an infimum over covers | `hausdorffMeasure_apply` |

Nothing is missing. The work lies in assembling these pieces, not in new foundations.

## Modules, in build order

| # | Module | Content | Size est. | Risk |
| :---: | :--- | :--- | :---: | :---: |
| 1 | `RectifiableFilling` | structure above; `toIsometricFilling`; Lipschitz `g` and its global extension | 150 | low |
| 2 | `ThreeAnchorRectangle` | `DiamondAreaBound` generalized to spacing `φ`; `π_ij(q M) ⊇ R_ij`; `λ(R_ij) = 4π²/9` | 400 | medium |
| 3 | `CubeSectionProjection` | `(1+a+b)·λ(square ∩ strip) ≤ 9/4` by Fubini and 1-D interval lengths; then the cube-section corollary | 500 | medium |
| 4 | `PlanarProjectionBound` | (b): linear images, `|det π_ij L|`, diameter-to-cube containment | 300 | low |
| 5 | `LinearApproxPieces` | (c): Rademacher decomposition into measurable nearly-linear pieces and null remainders | 900 | **high** |
| 6 | `PieceAreaLowerBound` | (d): cover argument with `hausdorffMeasure_apply`, Jacobian bound, `ε`-bookkeeping | 800 | **high** |
| 7 | `SixteenPiSqBound` | assembly and the headline theorem; `#print axioms` | 200 | low |

The total is about 3,000–3,500 lines over 7 modules, a multi-day effort. Every module follows
the usual protocol:
- `verify_and_log.py` after each edit;
- the `module` keyword and `@[expose] public section`;
- lines under 100 characters;
- small helper lemmas;
- a commit and push per module.

**Order rationale.** Modules 3 and 2 come first. They are self-contained, low-risk, and
independently useful. Module 3 alone already pins the sharp constant `9/4`. Modules 5–6 carry the
real risk. If they stall, a fallback is to state (c) as a hypothesis-carrying theorem and keep
1–4 and 7.

## Risks and open points

- **Non-vacuity.** No concrete `RectifiableFilling` exists in the repository yet. `Witness.lean`
  only proves the boundary isometry. The obvious witness, the hemisphere with its great-circle
  metric, needs the spherical triangle inequality. Without a witness the theorem is true but
  could be vacuous, so module 8, `HemisphereWitness`, should follow.
- **Constant bookkeeping in (d).** `ε` must be chosen relative to the conorm of `Lₖ`. Index the
  pieces by `(L in a countable dense set, conorm ≥ 1/j, ε_j, scale 1/m, cell)`.
- **Novelty.** The literature has not been checked for this exact bound. The README already
  says so, and the final write-up must too.
- **Scheduling.** No Lean builds while a Python campaign runs. Start after the marathon rerun
  finishes, which is expected around 00:15–02:00 UTC.
