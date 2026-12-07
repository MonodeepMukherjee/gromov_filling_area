/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.LinfAnchorFilling
public import GromovFillingArea.AreaContraction

/-!
# Piecewise-linear interpolation `ℓ^∞_N → L^∞(S¹)` and the pushforward reduction

On the uniform grid `θ_k = 2πk/N` we define the evaluation `evalN : L^∞(S¹) → ℓ^∞_N` and the
piecewise-linear interpolation `interpN : ℓ^∞_N → L^∞(S¹)`.

* `interpN_lipschitzWith`: `interpN` is `1`-Lipschitz for the sup norms.
* `dist_interpN_evalN_le`: for `1`-Lipschitz `f` on the circle, `‖interpN (evalN f) - f‖ ≤ π/N`;
  hence `interpN ∘ evalN ∘ kuratowskiBanach F → kuratowskiBanach F` uniformly on all of `M`.
* `evalN_comp_kuratowskiBanach`: `evalN ∘ kuratowskiBanach F` is the `N`-anchor map.
* `le_hausdorffMeasure_of_gridBound`: the pushforward reduction. Lower bounds on the area of the
  `ℓ^∞_N` images (`γ_N`) pass to `μH[2] univ`.

Not proved here: any lower bound `γ_N ≥ 8 - ε` (numerically the ceilings are `< 8` for `N ≤ 11`).
-/

open MeasureTheory Metric Set BoundedContinuousFunction

@[expose] public section

noncomputable section

namespace IvanovPushforward

/-! ### The interpolant on the real line -/

/-- Piecewise-linear interpolation of the integer sequence `V` at `x`. -/
def pl (V : ℤ → ℝ) (x : ℝ) : ℝ := V ⌊x⌋ + Int.fract x * (V (⌊x⌋ + 1) - V ⌊x⌋)

theorem pl_eq_convex (V : ℤ → ℝ) (x : ℝ) :
    pl V x = (1 - Int.fract x) * V ⌊x⌋ + Int.fract x * V (⌊x⌋ + 1) := by
  unfold pl; ring

theorem pl_int (V : ℤ → ℝ) (n : ℤ) : pl V n = V n := by
  simp [pl]

theorem pl_add_int (V : ℤ → ℝ) (x : ℝ) (m : ℤ) : pl V (x + m) = pl (fun j => V (j + m)) x := by
  simp [pl, Int.floor_add_intCast, Int.fract_add_intCast, add_right_comm]

/-- On `[j, j+1]` the interpolant is the affine function through `(j, V j)`, `(j+1, V (j+1))`. -/
theorem pl_eq_aff (V : ℤ → ℝ) (j : ℤ) {y : ℝ} (hy : y ∈ Icc (j : ℝ) (j + 1)) :
    pl V y = V j + (y - j) * (V (j + 1) - V j) := by
  rcases hy.2.lt_or_eq with h | h
  · have hf : ⌊y⌋ = j := Int.floor_eq_iff.2 ⟨hy.1, h⟩
    simp [pl, hf, Int.fract, ]
  · have hf : ⌊y⌋ = j + 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    subst h
    simp [pl, hf, Int.fract]

theorem continuous_pl (V : ℤ → ℝ) : Continuous (pl V) := by
  rw [continuous_iff_continuousAt]
  intro x
  have aff : ∀ j : ℤ, Continuous fun y : ℝ => V j + (y - j) * (V (j + 1) - V j) := by
    intro j; fun_prop
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · have hn : (⌈x⌉ - 1 : ℤ) < x := by
      have := Int.ceil_lt_add_one x
      have h2 := Int.lt_ceil.1 (show ⌈x⌉ - 1 < ⌈x⌉ by omega)
      push_cast at h2 ⊢; exact h2
    have hx : x ≤ ((⌈x⌉ - 1 : ℤ) : ℝ) + 1 := by
      push_cast; linarith [Int.le_ceil x]
    refine ((aff (⌈x⌉ - 1)).continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_
      (pl_eq_aff V _ ⟨hn.le, hx⟩)
    filter_upwards [Icc_mem_nhdsLE hn] with y hy
    exact pl_eq_aff V _ ⟨hy.1, hy.2.trans hx⟩
  · have hn : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x
    have hx : x < ((⌊x⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one x
    refine ((aff ⌊x⌋).continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_
      (pl_eq_aff V _ ⟨hn, hx.le⟩)
    filter_upwards [Icc_mem_nhdsGE hx] with y hy
    exact pl_eq_aff V _ ⟨hn.trans hy.1, hy.2⟩

/-! ### The grid, `evalN` and `interpN` -/

section Grid

open scoped Fin.CommRing

set_option linter.unusedSectionVars false

variable {N : ℕ} [NeZero N]

/-- Grid point `θ_k = 2πk/N` of the circle. -/
def gridPt (N : ℕ) (k : Fin N) : Circle2Pi := ((2 * Real.pi * (k : ℕ) / N : ℝ) : Circle2Pi)

/-- Evaluation at the grid: `L^∞(S¹) → ℓ^∞_N`. -/
def evalN (N : ℕ) [NeZero N] (f : Circle2Pi →ᵇ ℝ) : Fin N → ℝ := fun k => f (gridPt N k)

/-- The `ℤ`-periodic extension of `v : Fin N → ℝ`. -/
def seqOf (v : Fin N → ℝ) (j : ℤ) : ℝ := v (Int.cast j : Fin N)

theorem seqOf_add_nat (v : Fin N → ℝ) (j : ℤ) : seqOf v (j + N) = seqOf v j := by
  simp [seqOf]

/-- The `2π`-periodic piecewise-linear function on `ℝ` through the grid values. -/
def realInterp (v : Fin N → ℝ) (t : ℝ) : ℝ := pl (seqOf v) (t * N / (2 * Real.pi))

theorem realInterp_periodic (v : Fin N → ℝ) : Function.Periodic (realInterp v) (2 * Real.pi) := by
  intro t
  have h : (t + 2 * Real.pi) * N / (2 * Real.pi) = t * N / (2 * Real.pi) + ((N : ℤ) : ℝ) := by
    push_cast
    field_simp
  rw [realInterp, realInterp, h, pl_add_int]
  simp only [seqOf_add_nat]

theorem continuous_realInterp (v : Fin N → ℝ) : Continuous (realInterp v) :=
  (continuous_pl _).comp (by fun_prop)

/-- The interpolant as a function on the circle. -/
def interpFun (v : Fin N → ℝ) : Circle2Pi → ℝ := (realInterp_periodic v).lift

theorem interpFun_coe (v : Fin N → ℝ) (t : ℝ) : interpFun v (t : Circle2Pi) = realInterp v t :=
  rfl

theorem continuous_interpFun (v : Fin N → ℝ) : Continuous (interpFun v) := by
  refine (QuotientAddGroup.isQuotientMap_mk
    (AddSubgroup.zmultiples (2 * Real.pi))).continuous_iff.2 ?_
  exact continuous_realInterp v

/-- **Piecewise-linear interpolation operator** `ℓ^∞_N → L^∞(S¹)` on the grid `2πk/N`. -/
def interpN (N : ℕ) [NeZero N] (v : Fin N → ℝ) : Circle2Pi →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨interpFun v, continuous_interpFun v⟩

theorem interpN_apply (v : Fin N → ℝ) (θ : Circle2Pi) : interpN N v θ = interpFun v θ := rfl

theorem pl_sub_le {V W : ℤ → ℝ} {D : ℝ} (h : ∀ j, |V j - W j| ≤ D) (x : ℝ) :
    |pl V x - pl W x| ≤ D := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  rw [pl_eq_convex, pl_eq_convex]
  have e : (1 - Int.fract x) * V ⌊x⌋ + Int.fract x * V (⌊x⌋ + 1) -
      ((1 - Int.fract x) * W ⌊x⌋ + Int.fract x * W (⌊x⌋ + 1)) =
      (1 - Int.fract x) * (V ⌊x⌋ - W ⌊x⌋) + Int.fract x * (V (⌊x⌋ + 1) - W (⌊x⌋ + 1)) := by ring
  rw [e]
  have a := h ⌊x⌋
  have b := h (⌊x⌋ + 1)
  calc _ ≤ |(1 - Int.fract x) * (V ⌊x⌋ - W ⌊x⌋)| + |Int.fract x * (V (⌊x⌋ + 1) - W (⌊x⌋ + 1))| :=
        abs_add_le _ _
    _ = (1 - Int.fract x) * |V ⌊x⌋ - W ⌊x⌋| + Int.fract x * |V (⌊x⌋ + 1) - W (⌊x⌋ + 1)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith)]
    _ ≤ (1 - Int.fract x) * D + Int.fract x * D := by gcongr
    _ = D := by ring

/-- **`interpN` is `1`-Lipschitz** from `(Fin N → ℝ, sup)` to `(Circle2Pi →ᵇ ℝ, sup)`. -/
theorem interpN_lipschitzWith : LipschitzWith 1 (interpN N) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [NNReal.coe_one, one_mul]
  refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun θ => ?_
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [Real.dist_eq]
  exact pl_sub_le (fun j => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist v w _) _

/-! ### Uniform convergence of `interpN ∘ evalN` -/

omit [NeZero N] in
theorem coe_add_int_mul (y : ℝ) (q : ℤ) :
    ((y + q * (2 * Real.pi) : ℝ) : Circle2Pi) = (y : Circle2Pi) := by
  rw [AddCircle.coe_add, show (q : ℝ) * (2 * Real.pi) = q • (2 * Real.pi) by simp [zsmul_eq_mul],
    AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

/-- The grid point of an integer index (mod `N`). -/
theorem gridPt_intCast (j : ℤ) :
    gridPt N (Int.cast j : Fin N) = ((2 * Real.pi * j / N : ℝ) : Circle2Pi) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hr : (((Int.cast j : Fin N) : ℕ) : ℤ) = j % N := by
    rw [Fin.val_intCast]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne N))
  have hj : j = ((((Int.cast j : Fin N) : ℕ) : ℤ)) + (N : ℤ) * (j / N) := by
    rw [hr]; exact (Int.emod_add_mul_ediv j N).symm
  rw [gridPt]
  conv_rhs => rw [hj]
  rw [← coe_add_int_mul _ (j / N)]
  congr 1
  push_cast
  field_simp

theorem norm_coe_le_abs (x : ℝ) : ‖(x : Circle2Pi)‖ ≤ |x| := by
  rw [← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

theorem dist_coe_le_abs (x y : ℝ) : dist (x : Circle2Pi) (y : Circle2Pi) ≤ |x - y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]; exact norm_coe_le_abs _

/-- **Uniform convergence of the interpolation.** For every `1`-Lipschitz `f` on the circle,
`‖interpN (evalN f) - f‖ ≤ π / N`. -/
theorem dist_interpN_evalN_le (f : Circle2Pi →ᵇ ℝ) (hf : ∀ a b, |f a - f b| ≤ dist a b) :
    dist (interpN N (evalN N f)) f ≤ Real.pi / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun θ => ?_
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [Real.dist_eq, interpN_apply]
  set x : ℝ := t * N / (2 * Real.pi) with hx
  set s := Int.fract x with hs
  set j := ⌊x⌋ with hj
  have hπ := Real.pi_pos
  have h0 : 0 ≤ s := Int.fract_nonneg x
  have h1 : s < 1 := Int.fract_lt_one x
  have hxs : x = j + s := (Int.floor_add_fract x).symm
  have ht : t = 2 * Real.pi * (j + s) / N := by rw [← hxs, hx]; field_simp
  have hV : ∀ i : ℤ, evalN N f (Int.cast i : Fin N) =
      f ((2 * Real.pi * i / N : ℝ) : Circle2Pi) := by
    intro i; rw [evalN, gridPt_intCast]
  have hI : interpFun (evalN N f) (t : Circle2Pi) =
      (1 - s) * f ((2 * Real.pi * j / N : ℝ) : Circle2Pi) +
        s * f ((2 * Real.pi * (j + 1 : ℤ) / N : ℝ) : Circle2Pi) := by
    rw [interpFun_coe, realInterp, pl_eq_convex, ← hx, ← hs, ← hj]
    simp only [seqOf, hV]
  rw [hI]
  have hh : 0 < 2 * Real.pi / N := by positivity
  have d1 : |f ((2 * Real.pi * j / N : ℝ) : Circle2Pi) - f (t : Circle2Pi)| ≤
      s * (2 * Real.pi / N) :=
    (hf _ _).trans ((dist_coe_le_abs _ _).trans (by
      rw [ht, abs_of_nonpos (by rw [show 2 * Real.pi * j / N - 2 * Real.pi * (j + s) / N =
          -(s * (2 * Real.pi / N)) by ring]; nlinarith)]
      apply le_of_eq; field_simp; ring))
  have d2 : |f ((2 * Real.pi * (j + 1 : ℤ) / N : ℝ) : Circle2Pi) - f (t : Circle2Pi)| ≤
      (1 - s) * (2 * Real.pi / N) :=
    (hf _ _).trans ((dist_coe_le_abs _ _).trans (by
      rw [ht]; push_cast
      rw [abs_of_nonneg (by rw [show 2 * Real.pi * (j + 1) / N - 2 * Real.pi * (j + s) / N =
          (1 - s) * (2 * Real.pi / N) by ring]; nlinarith)]
      apply le_of_eq; field_simp; ring))
  have e : (1 - s) * f ((2 * Real.pi * j / N : ℝ) : Circle2Pi) +
        s * f ((2 * Real.pi * (j + 1 : ℤ) / N : ℝ) : Circle2Pi) - f (t : Circle2Pi) =
      (1 - s) * (f ((2 * Real.pi * j / N : ℝ) : Circle2Pi) - f (t : Circle2Pi)) +
      s * (f ((2 * Real.pi * (j + 1 : ℤ) / N : ℝ) : Circle2Pi) - f (t : Circle2Pi)) := by ring
  rw [e]
  calc _ ≤ |(1 - s) * (f ((2 * Real.pi * j / N : ℝ) : Circle2Pi) - f (t : Circle2Pi))| +
        |s * (f ((2 * Real.pi * (j + 1 : ℤ) / N : ℝ) : Circle2Pi) - f (t : Circle2Pi))| :=
        abs_add_le _ _
    _ = (1 - s) * |f ((2 * Real.pi * j / N : ℝ) : Circle2Pi) - f (t : Circle2Pi)| +
        s * |f ((2 * Real.pi * (j + 1 : ℤ) / N : ℝ) : Circle2Pi) - f (t : Circle2Pi)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith)]
    _ ≤ (1 - s) * (s * (2 * Real.pi / N)) + s * ((1 - s) * (2 * Real.pi / N)) := by
        gcongr
    _ ≤ Real.pi / N := by
        have : 2 * s * (1 - s) ≤ 1 / 2 := by nlinarith [sq_nonneg (s - 1 / 2)]
        have h3 : (1 - s) * (s * (2 * Real.pi / N)) + s * ((1 - s) * (2 * Real.pi / N)) =
            (2 * s * (1 - s)) * (2 * Real.pi / N) := by ring
        rw [h3]
        calc _ ≤ (1 / 2) * (2 * Real.pi / N) := by gcongr
          _ = Real.pi / N := by ring

/-! ### The pushforward reduction -/

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- `evalN` is `1`-Lipschitz for the sup norms. -/
theorem evalN_lipschitzWith : LipschitzWith 1 (evalN N) := by
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun k => ?_
  exact BoundedContinuousFunction.dist_coe_le_dist _

/-- `evalN ∘ kuratowskiBanach F` is the `N`-anchor map at the grid. -/
theorem evalN_comp_kuratowskiBanach (F : IsometricFilling M) :
    evalN N ∘ kuratowskiBanach F = anchorMap F (gridPt N) := rfl

/-- Every `kuratowskiBanach F x` is `1`-Lipschitz on the circle. -/
theorem kuratowskiBanach_lip (F : IsometricFilling M) (x : M) (a b : Circle2Pi) :
    |kuratowskiBanach F x a - kuratowskiBanach F x b| ≤ dist a b := by
  rw [kuratowskiBanach_apply, kuratowskiBanach_apply, kuratowskiMap, kuratowskiMap]
  have h := abs_dist_sub_le (F.ι a) (F.ι b) x
  rwa [dist_comm (F.ι a) x, dist_comm (F.ι b) x, F.isometry_ι.dist_eq] at h

/-- **Uniform convergence on all of `M`** (hence along any parametrization `param : K → M`):
`interpN ∘ evalN ∘ kuratowskiBanach F → kuratowskiBanach F` with rate `π / N`. -/
theorem dist_interpN_evalN_kuratowskiBanach_le (F : IsometricFilling M) (x : M) :
    dist (interpN N (evalN N (kuratowskiBanach F x))) (kuratowskiBanach F x) ≤ Real.pi / N :=
  dist_interpN_evalN_le _ (kuratowskiBanach_lip F x)

theorem tendstoUniformly_interpN_evalN (F : IsometricFilling M) {K : Type*} (param : K → M) :
    TendstoUniformly
      (fun (n : ℕ) (k : K) => interpN (n + 1) (evalN (n + 1) (kuratowskiBanach F (param k))))
      (fun k => kuratowskiBanach F (param k)) Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h0 : Filter.Tendsto (fun n : ℕ => Real.pi * (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul Real.pi
  filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hn k
  rw [dist_comm]
  refine lt_of_le_of_lt (dist_interpN_evalN_kuratowskiBanach_le F (param k)) ?_
  convert hn using 1
  push_cast
  ring

/-- `γ_N`: the area of the `N`-anchor image of the filling in `ℓ^∞_N`. -/
def gamma (F : IsometricFilling M) (N : ℕ) [NeZero N] : ENNReal :=
  MeasureTheory.Measure.hausdorffMeasure 2 (range (anchorMap F (gridPt N)))

/-- `γ_N ≤ μH[2] (range (kuratowskiBanach F))`: the pushforward by `evalN`. -/
theorem gamma_le_range (F : IsometricFilling M) :
    gamma F N ≤ MeasureTheory.Measure.hausdorffMeasure 2 (range (kuratowskiBanach F)) := by
  have h := (evalN_lipschitzWith (N := N)).hausdorffMeasure_image_le (d := 2) (by norm_num)
    (range (kuratowskiBanach F))
  rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul, ← range_comp,
    evalN_comp_kuratowskiBanach] at h
  exact h

theorem gamma_le_univ (F : IsometricFilling M) :
    gamma F N ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) :=
  anchorMap_hausdorffMeasure_le F _

/-- **Pushforward reduction.** If the `ℓ^∞_N` filling bounds `γ_N` approach `c` from below
(`∀ c' < c, ∃ N, c' ≤ γ_N`), then `c ≤ μH[2] (range (kuratowskiBanach F))`, hence `c ≤ μH[2] univ`.
No semicontinuity of Hausdorff measure is needed: each `evalN` is `1`-Lipschitz. -/
theorem le_range_of_gridBound (F : IsometricFilling M) {c : ENNReal}
    (h : ∀ c' < c, ∃ N : ℕ, c' ≤ gamma F (N + 1)) :
    c ≤ MeasureTheory.Measure.hausdorffMeasure 2 (range (kuratowskiBanach F)) :=
  le_of_forall_lt_imp_le_of_dense fun c' hc' => by
    obtain ⟨N, hN⟩ := h c' hc'
    exact hN.trans (gamma_le_range F)

theorem le_hausdorffMeasure_of_gridBound (F : IsometricFilling M) {c : ENNReal}
    (h : ∀ c' < c, ∃ N : ℕ, c' ≤ gamma F (N + 1)) :
    c ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) :=
  (le_range_of_gridBound F h).trans (kuratowskiBanach_hausdorffMeasure_le F)

/-- The target: `γ_N → ≥ 8` forces `8 ≤ μH[2] univ`. -/
theorem eight_le_of_gridBound (F : IsometricFilling M)
    (h : ∀ c' < (8 : ENNReal), ∃ N : ℕ, c' ≤ gamma F (N + 1)) :
    (8 : ENNReal) ≤ MeasureTheory.Measure.hausdorffMeasure 2 (univ : Set M) :=
  le_hausdorffMeasure_of_gridBound F h

end Grid

end IvanovPushforward

end

end
