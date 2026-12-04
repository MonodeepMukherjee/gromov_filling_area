# Marathon task: discharge the `area_formula` assumption (16π²/27 made unconditional)

**Expected length:** 12–30 h of autonomous compile-in-the-loop work.
**Payoff:** the first kernel-checked filling-area bound above `π²/2` with no analytic
assumption. Today `gromov_rectifiable_sixteen_pi_sq_div_27` (`ThreeAnchorAreaBound.lean`) is
only as strong as the `area_formula` field of `RectifiableIsometricFilling`, which *assumes*
Kirchheim's area formula. This task proves the inequality it needs from a plain Lipschitz
parametrization.

## Target theorem

```lean
structure LipschitzParamFilling (M : Type*) [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] extends IsometricFilling M where
  param_dom : Set (Fin 2 → ℝ)
  isCompact_param_dom : IsCompact param_dom
  param : (Fin 2 → ℝ) → M
  lipschitz_param : ∃ K, LipschitzOnWith K param param_dom
  param_surj : param '' param_dom = univ

theorem gromov_lipschitz_sixteen_pi_sq_div_27 (F : LipschitzParamFilling M) :
    ENNReal.ofReal (16 * Real.pi ^ 2 / 27) ≤ μH[2] (univ : Set M)
```

`#print axioms` must show only `propext`, `Classical.choice`, `Quot.sound`.

## The one hard lemma (everything else exists)

**Key inequality.** For `g : (Fin 2 → ℝ) → (Fin 3 → ℝ)` Lipschitz on a compact `K`
(sup norm on both sides):

```lean
theorem sum_volume_pairProj_le_hausdorff (hg : LipschitzOnWith C g K) (hK : IsCompact K) :
    ∑ k : Fin 3, volume (pairProj (k+1) (k+2) '' (g '' K)) ≤
      ENNReal.ofReal (9/4) * μH[2] (g '' K)
```

Assembly: apply it to `g = threePointMap F ∘ F.param`, so `g '' K = range (threePointMap F)`.
Use `ThreeAnchorArea.le_volume_pairProj` for the `3 · 4π²/9` lower bound on the left and
`μH[2](q M) ≤ μH[2](M)` for the 1-Lipschitz `q`, exactly as in `ThreeAnchorAreaBound`.

Already proved and to be reused (do not reprove):
- `LinearImageProjection.sum_abs_minor_mul_volume_le`, which is the bound for linear images:
  `(Σ|m_ij|)·λ(B) ≤ (9/4)·d²` when `L B` has sup-oscillation `≤ d`.
- `CubeSectionProjection`, `PlanarProjectionBound`, `ThreeAnchorRectangle`.

## Milestones (one module each; commit after each passes)

1. **`LipschitzParamFilling`** (low risk, ~150 lines). Structure above, coercion to
   `IsometricFilling`, global Lipschitz extension with `LipschitzOnWith.extend_pi`.
2. **`JacobianProjectionBound`** (medium, ~400 lines). Pointwise: if `L = fderiv g u` then
   `Σ_k |det (π_k ∘ L)| ≤ (9/4) · (4/λ(B_L))`-free form. Concretely, state it as: for every
   `ε > 0` and every `u` where `g` is differentiable, there is `r > 0` such that every
   `B ⊆ ball u r` with `g '' B` of sup-diameter `d` has
   `Σ_k ∫⁻_B |det (π_k ∘ Dg)| ≤ (9/4 + ε) · d² + ε · λ(B)`.
   Proof: `sum_abs_minor_mul_volume_le` for `L = Dg u`, plus the first-order error
   `‖g v − g w − L(v − w)‖ ≤ ε‖v − w‖` on `ball u r`.
3. **`LinearApproxPieces`** (HIGH risk, ~900 lines). Rademacher decomposition of `K` into a
   null set, a set where `Dg` has rank `< 2`, and countably many measurable pieces `A_n`, each
   with one matrix `L_n` (from a countable dense set) such that `‖Dg − L_n‖ ≤ ε` and the
   first-order estimate holds uniformly on `A_n` at a scale `1/m`.
   Mathlib: `LipschitzOnWith.ae_differentiableWithinAt`, `measurable_fderiv`,
   `measurableSet_of_differentiableAt`, `addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`,
   `LipschitzWith` null-set preservation in `ℝ²`.
4. **`PieceAreaLowerBound`** (HIGH risk, ~800 lines). The cover argument: for any cover of
   `g(A_n)` by sets `E_i` of diameter `< 1/m`, pull back, apply milestone 2 piecewise and
   `addHaar_image_le_lintegral_abs_det_fderiv` on each `π_k ∘ g`, and take the infimum via
   `hausdorffMeasure_apply` (or `Measure.mkMetric_le_liminf_tsum`). Disjointify images with
   `MeasurableSet.image_of_continuousOn_injOn` only if needed; prefer an argument by
   subadditivity of the left side so that injectivity is never needed.
5. **`LipschitzSixteenPiSq`** (low risk, ~200 lines). Sum over pieces, let `ε → 0`, assemble
   the headline theorem, `#print axioms`.
6. **Stretch: `RectifiableFilling` bridge.** Show `LipschitzParamFilling M` yields the
   statement of `gromov_rectifiable_sixteen_pi_sq_div_27` without its field, and update
   README/REPORT (§5 "Not established" loses "any unconditional bound above π²/2" for the
   Lipschitz class). Then **`HemisphereWitness`**: a concrete `LipschitzParamFilling`, so the
   theorem is not vacuous.

## Rules for the run

- CLAUDE.md protocol: after every `.lean` edit run
  `python3 scripts/verify_and_log.py <Module> <File> claude-app`; continue until `[PASS]`,
  0 errors, 0 `sorry`. `module` keyword, `@[expose] public section`, lines < 100 chars,
  no `axiom`/`admit`.
- Do not edit `IsometricFilling`, `RectifiableFilling.lean` or `ThreeAnchorAreaBound.lean`;
  all 72+ existing targets must keep building (`lake build` at each milestone).
- Do not start Lean builds while a Python campaign (`scripts/*campaign*.py`,
  `gp_nonlinear_calibration.py`) is running; check with `ps` first.
- Probe Mathlib names in scratch files (`lake env lean scratch.lean` with `#check`/`exact?`)
  before using them. Read the Mathlib source of `addHaar_image_le_lintegral_abs_det_fderiv`
  first: its proof already contains a piecewise-linear decomposition
  (`exists_partition_approximatesLinearOn_of_hasFDerivWithinAt`) that may replace most of
  milestone 3. Check this before writing milestone 3 from scratch.
- If milestones 3–4 stall for more than ~6 h, fall back: state milestone 3's decomposition as
  an explicit hypothesis of milestone 4 (a much weaker, more checkable assumption than
  `area_formula`), finish 4–5, and document the remaining gap precisely in REPORT.md.
- Log progress in `plans/area_formula_marathon.progress.md` (one line per milestone or
  blocker, with timestamps) so a resumed session can pick up.
- Commit after each passing milestone (`feat(lean): <Module> — ...`); do not push without
  being asked.
