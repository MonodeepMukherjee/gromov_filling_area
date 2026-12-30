/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.DehnFunction
public import GromovFillingArea.TopologicalSurfaceFilling

/-!
# The filling radius of the circle in Banach spaces

`c` is an isometric circle of length `2π` in a metric space `X`. A compact set `S` fills it if it
contains the circle and does not retract onto it (`DehnFunction.Fills`). Images of compact
surfaces of every genus bounded by the circle qualify.

* `exists_far_point`: every filling, in every metric space, has a point at distance at least
  `π / 3` from the circle.
* `exists_filling_of_center`: in a normed space, let `m` be a point within `R ≥ π / 3` of three
  equally spaced points of the circle. Then some filling stays within `R` of the circle.
* `exists_filling_four_pi_div_nine`: `R = 4π / 9` always works, with `m` the centroid.
* `fillRad_mem_Icc`: so the filling radius lies in `[π / 3, 4π / 9]` in every normed space.
* `fillRad_distCircle`: it is exactly `π / 3` in `C(S¹)` with the sup norm.
* `IsometricFilling.exists_far_point`: the first statement for fillings of the filling area
  problem, of any genus.
-/

@[expose] public section

noncomputable section

namespace FillingRadius

open Set Metric MeasureTheory AddCircle DehnFunction
open scoped ENNReal NNReal unitInterval

/-! ### Points of the circle that are pairwise close -/

/-- A real number of absolute value at most `2π`, seen on the circle. -/
theorem norm_coe_eq_or (x : ℝ) (hx : |x| ≤ 2 * Real.pi) :
    ‖(x : Circle2Pi)‖ = |x| ∨ ‖(x : Circle2Pi)‖ = 2 * Real.pi - |x| := by
  have hπ := Real.pi_pos
  wlog h0 : 0 ≤ x generalizing x
  · have := this (-x) (by rwa [abs_neg]) (by linarith)
    rwa [AddCircle.coe_neg, norm_neg, abs_neg] at this
  have key : ∀ y : ℝ, |y| ≤ Real.pi → ‖(y : Circle2Pi)‖ = |y| := fun y hy =>
    (AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) (by positivity)).2
      (by rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; linarith)
  rw [abs_of_nonneg h0] at hx ⊢
  rcases le_total x Real.pi with h | h
  · left
    rw [key x (by rwa [abs_of_nonneg h0]), abs_of_nonneg h0]
  · right
    have h1 : ((x : ℝ) : Circle2Pi) = ((x - 2 * Real.pi : ℝ) : Circle2Pi) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    rw [h1, key _ (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_nonpos (by linarith)]
    ring

/-- Every point of the circle has a representative as small as its norm. -/
theorem exists_rep (v : Circle2Pi) : ∃ x : ℝ, (x : Circle2Pi) = v ∧ |x| = ‖v‖ := by
  induction v using QuotientAddGroup.induction_on with
  | H y =>
    refine ⟨y - round ((2 * Real.pi)⁻¹ * y) * (2 * Real.pi), ?_, ?_⟩
    · rw [AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
        smul_zero, sub_zero]
    · exact (AddCircle.norm_eq (p := 2 * Real.pi) (x := y)).symm

/-- **Points of the circle at pairwise distance at most `2T < 2π / 3` lie in one short arc.** -/
theorem exists_center {N : Set Circle2Pi} {T : ℝ} (hT : T < Real.pi / 3) (hne : N.Nonempty)
    (hN : ∀ u ∈ N, ∀ v ∈ N, dist u v ≤ 2 * T) : ∃ a : Circle2Pi, ∀ u ∈ N, dist u a ≤ T := by
  obtain ⟨u₀, hu₀⟩ := hne
  set A : Set ℝ := {t | |t| ≤ 2 * T ∧ u₀ + (t : Circle2Pi) ∈ N} with hA
  have h0 : (0 : ℝ) ∈ A := ⟨by
    rw [abs_zero, ← dist_self u₀]; exact hN _ hu₀ _ hu₀, by simpa using hu₀⟩
  have hpair : ∀ s ∈ A, ∀ t ∈ A, |s - t| ≤ 2 * T := by
    intro s hs t ht
    have h1 := hN _ hs.2 _ ht.2
    rw [dist_add_left, dist_eq_norm, ← AddCircle.coe_sub] at h1
    have h2 : |s - t| ≤ 4 * T := (abs_sub s t).trans (by linarith [hs.1, ht.1])
    rcases norm_coe_eq_or (s - t) (by linarith [Real.pi_pos]) with h | h <;> linarith
  have hbB : BddBelow A := ⟨-(2 * T), fun t ht => (abs_le.1 ht.1).1⟩
  have hbA : BddAbove A := ⟨2 * T, fun t ht => (abs_le.1 ht.1).2⟩
  have hdiam : sSup A - sInf A ≤ 2 * T := by
    have : sSup A ≤ sInf A + 2 * T := by
      refine csSup_le ⟨0, h0⟩ fun s hs => ?_
      have : s - 2 * T ≤ sInf A := le_csInf ⟨0, h0⟩ fun t ht => by
        linarith [(abs_le.1 (hpair s hs t ht)).2]
      linarith
    linarith
  refine ⟨u₀ + (((sSup A + sInf A) / 2 : ℝ) : Circle2Pi), fun u hu => ?_⟩
  obtain ⟨t, ht, htn⟩ := exists_rep (u - u₀)
  have hut : u = u₀ + (t : Circle2Pi) := by rw [ht]; abel
  have htA : t ∈ A := ⟨by rw [htn, ← dist_eq_norm]; exact hN _ hu _ hu₀, by rwa [← hut]⟩
  rw [hut, dist_add_left, dist_eq_norm, ← AddCircle.coe_sub]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [csInf_le hbB htA, le_csSup hbA htA]

/-! ### The retraction defined by averaging -/

instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The point of the unit circle of `ℂ`. -/
def e (u : Circle2Pi) : ℂ := (AddCircle.homeomorphCircle' u : ℂ)

theorem continuous_e : Continuous e :=
  continuous_subtype_val.comp AddCircle.homeomorphCircle'.continuous

theorem e_coe (x : ℝ) : e (x : Circle2Pi) = Complex.exp (x * Complex.I) := by
  rw [e, AddCircle.homeomorphCircle'_apply_mk, Circle.coe_exp]

theorem norm_e (u : Circle2Pi) : ‖e u‖ = 1 := Circle.norm_coe _

theorem e_add (u v : Circle2Pi) : e (u + v) = e u * e v := by
  induction u using QuotientAddGroup.induction_on with
  | H x =>
    induction v using QuotientAddGroup.induction_on with
    | H y =>
      have h : ((x : Circle2Pi) + (y : Circle2Pi)) = ((x + y : ℝ) : Circle2Pi) := rfl
      change e ((x : Circle2Pi) + (y : Circle2Pi)) = e (x : Circle2Pi) * e (y : Circle2Pi)
      rw [h, e_coe, e_coe, e_coe, ← Complex.exp_add]
      push_cast
      ring_nf

theorem re_e (u : Circle2Pi) : (e u).re = Real.cos ‖u‖ := by
  obtain ⟨x, hx, hxn⟩ := exists_rep u
  rw [← hxn, Real.cos_abs, ← hx, e_coe, Complex.exp_ofReal_mul_I_re]

theorem im_e_neg (u : Circle2Pi) : (e (-u)).im = -(e u).im := by
  obtain ⟨x, hx, -⟩ := exists_rep u
  rw [← hx, ← AddCircle.coe_neg, e_coe, e_coe, Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_im, Real.sin_neg]

section Metric

variable {X : Type*} [MetricSpace X]

/-- The weighted sum of the points of the circle that are closer to `x` than `T`. -/
def avg (T : ℝ) (c : Circle2Pi → X) (x : X) : ℂ :=
  ∫ u, (max 0 (T - dist x (c u)) : ℝ) • e u ∂haarAddCircle

theorem continuous_weight {c : Circle2Pi → X} (hc : Continuous c) (T : ℝ) :
    Continuous fun p : X × Circle2Pi => (max 0 (T - dist p.1 (c p.2)) : ℝ) • e p.2 := by
  have := continuous_e
  fun_prop

/-- A continuous nonnegative function with a positive value has a positive integral. -/
theorem integral_pos_of {f : Circle2Pi → ℝ} (hf : Continuous f) (h0 : ∀ u, 0 ≤ f u)
    {u₀ : Circle2Pi} (h1 : 0 < f u₀) : 0 < ∫ u, f u ∂haarAddCircle :=
  hf.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace f) h0 h1.ne'

/-- The average does not vanish near the circle. -/
theorem avg_ne_zero {c : Circle2Pi → X} (hc : Isometry c) {T : ℝ} (hT : T < Real.pi / 3)
    {x : X} {u₀ : Circle2Pi} (hx : dist x (c u₀) < T) : avg T c x ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_center (N := {u | dist x (c u) < T}) hT ⟨u₀, hx⟩ fun u hu v hv => by
    rw [← hc.dist_eq]
    have hu' : dist x (c u) < T := hu
    have hv' : dist x (c v) < T := hv
    linarith [dist_triangle_left (c u) (c v) x]
  have hπ := Real.pi_pos
  have hcos : ∀ u, dist x (c u) < T → 0 < Real.cos ‖u + -a‖ := fun u hu => by
    have h1 := ha u hu
    rw [dist_eq_norm, sub_eq_add_neg] at h1
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [norm_nonneg (u + -a)], by linarith⟩
  have hint : Integrable (fun u => (max 0 (T - dist x (c u)) : ℝ) • e u) haarAddCircle :=
    ((continuous_weight hc.continuous T).comp
      (Continuous.prodMk_right x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre : (avg T c x * e (-a)).re =
      ∫ u, max 0 (T - dist x (c u)) * Real.cos ‖u + -a‖ ∂haarAddCircle := by
    rw [avg, ← integral_mul_const, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm _ (hint.mul_const _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [Complex.reCLM_apply]
    rw [smul_mul_assoc, ← e_add, Complex.smul_re, re_e, smul_eq_mul]
  have hpos : 0 < (avg T c x * e (-a)).re := by
    rw [hre]
    refine integral_pos_of (u₀ := u₀) ?_ (fun u => ?_) ?_
    · have := hc.continuous
      have h2 : Continuous fun u : Circle2Pi => Real.cos ‖u + -a‖ := by
        simp only [← re_e]
        exact Complex.continuous_re.comp (continuous_e.comp (by fun_prop))
      exact Continuous.mul (by fun_prop) h2
    · rcases lt_or_ge (dist x (c u)) T with h | h
      · exact mul_nonneg (le_max_left _ _) (hcos u h).le
      · rw [max_eq_left (by linarith), zero_mul]
    · exact mul_pos (lt_max_of_lt_right (by linarith)) (hcos u₀ hx)
  intro h
  rw [h, zero_mul, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

/-- On the circle the average is a positive multiple of the point. -/
theorem avg_rim {c : Circle2Pi → X} (hc : Isometry c) {T : ℝ} (h0 : 0 < T)
    (hT : T < Real.pi / 3) (θ : Circle2Pi) : ∃ k : ℝ, 0 < k ∧ avg T c (c θ) = k • e θ := by
  have hπ := Real.pi_pos
  set w : Circle2Pi → ℝ := fun v => max 0 (T - ‖v‖) with hw
  have hwc : Continuous w := by fun_prop
  have hcosc : Continuous fun v : Circle2Pi => Real.cos ‖v‖ := by
    simp only [← re_e]
    exact Complex.continuous_re.comp continuous_e
  have hint : Integrable (fun v => w v • e v) haarAddCircle :=
    (hwc.smul continuous_e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨∫ v, w v * Real.cos ‖v‖ ∂haarAddCircle, ?_, ?_⟩
  · refine integral_pos_of (u₀ := 0) (hwc.mul hcosc) (fun v => ?_) ?_
    · rcases lt_or_ge ‖v‖ T with h | h
      · exact mul_nonneg (le_max_left _ _) (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [norm_nonneg v], by linarith⟩).le
      · simp only [hw]
        rw [max_eq_left (by linarith), zero_mul]
    · simp only [hw, norm_zero, sub_zero, Real.cos_zero, mul_one]
      exact lt_max_of_lt_right h0
  · have h1 : avg T c (c θ) = ∫ v, (w v • e v) * e θ ∂haarAddCircle := by
      rw [avg, ← integral_add_right_eq_self _ θ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      simp only [hw]
      rw [hc.dist_eq, dist_eq_norm, show θ - (v + θ) = -v by abel, norm_neg, e_add,
        smul_mul_assoc]
    have h2 : ∫ v, w v • e v ∂haarAddCircle =
        ((∫ v, w v * Real.cos ‖v‖ ∂haarAddCircle : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re, ← Complex.reCLM_apply,
          ← ContinuousLinearMap.integral_comp_comm _ hint]
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        simp only [Complex.reCLM_apply, Complex.smul_re, re_e, smul_eq_mul]
      · rw [Complex.ofReal_im, ← Complex.imCLM_apply,
          ← ContinuousLinearMap.integral_comp_comm _ hint]
        simp only [Complex.imCLM_apply, Complex.smul_im, smul_eq_mul]
        have h3 := integral_neg_eq_self (fun v => w v * (e v).im)
          (haarAddCircle (T := 2 * Real.pi))
        simp only [im_e_neg, hw, norm_neg, mul_neg, integral_neg] at h3 ⊢
        linarith
    rw [h1, integral_mul_const, h2, Complex.real_smul]

/-- **Every filling has a point far from the circle.** In every metric space, a compact set that
contains an isometric circle of length `2π` and does not retract onto it has a point at distance at
least `π / 3` from the whole circle. -/
theorem exists_far_point {c : Circle2Pi → X} (hc : Isometry c) {S : Set X} (hS : Fills c S) :
    ∃ x ∈ S, ∀ θ, Real.pi / 3 ≤ dist x (c θ) := by
  by_contra! H
  have hπ := Real.pi_pos
  have hrc : IsCompact (range c) := isCompact_range hc.continuous
  obtain ⟨x₁, hx₁, hmax⟩ := hS.isCompact.exists_isMaxOn ⟨c 0, hS.mem 0⟩
    (continuous_infDist_pt (range c)).continuousOn
  have hlt : infDist x₁ (range c) < Real.pi / 3 := by
    obtain ⟨θ, hθ⟩ := H x₁ hx₁
    exact (infDist_le_dist_of_mem (mem_range_self θ)).trans_lt hθ
  obtain ⟨T, hT1, hT2⟩ := exists_between hlt
  have hT0 : 0 < T := infDist_nonneg.trans_lt hT1
  have hnear : ∀ x ∈ S, ∃ u, dist x (c u) < T := fun x hx => by
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (infDist_lt_iff (range_nonempty c)).1 ((hmax hx).trans_lt hT1)
    exact ⟨u, hu⟩
  have hne : ∀ x : S, avg T c x ≠ 0 := fun x => by
    obtain ⟨u, hu⟩ := hnear x x.2
    exact avg_ne_zero hc hT2 hu
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  have hcont : Continuous fun x : S => avg T c (x : X) := by
    have h := continuous_parametric_integral_of_continuous (μ := haarAddCircle)
      (f := fun (x : S) (u : Circle2Pi) => (max 0 (T - dist (x : X) (c u)) : ℝ) • e u)
      ((continuous_weight hc.continuous T).comp
        (continuous_subtype_val.prodMap continuous_id)) isCompact_univ
    simp only [Measure.restrict_univ] at h
    exact h
  have hmem : ∀ x : S, avg T c (x : X) / ‖avg T c (x : X)‖ ∈ Submonoid.unitSphere ℂ := fun x => by
    rw [Submonoid.unitSphere, ← SetLike.mem_coe]
    change _ ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 (hne x))]
  set g : S → Circle := fun x => ⟨_, hmem x⟩ with hg
  have hgc : Continuous g := by
    refine Continuous.subtype_mk (hcont.div (by fun_prop) fun x => ?_) _
    exact_mod_cast norm_ne_zero_iff.2 (hne x)
  refine hS.no_retraction ⟨fun x => AddCircle.homeomorphCircle'.symm (g x),
    AddCircle.homeomorphCircle'.symm.continuous.comp hgc, fun θ => ?_⟩
  rw [Homeomorph.symm_apply_eq]
  obtain ⟨k, hk, hk'⟩ := avg_rim hc hT0 hT2 θ
  apply Circle.ext
  change avg T c (c θ) / ‖avg T c (c θ)‖ = e θ
  rw [hk', norm_smul, norm_e, mul_one, Real.norm_of_nonneg hk.le, Complex.real_smul,
    mul_div_cancel_left₀]
  exact_mod_cast hk.ne'

/-- The filling radius of the loop `c` in `X`: the infimum of the numbers `r` such that some
filling stays within `r` of the loop. -/
def fillRad (c : Circle2Pi → X) : ℝ :=
  sInf {r | ∃ S : Set X, Fills c S ∧ ∀ x ∈ S, infDist x (range c) ≤ r}

/-- **Every filling of the circle in the sense of the filling area problem, of any genus, has a
point at distance at least `π / 3` from the boundary.** -/
theorem _root_.IsometricFilling.exists_far_point [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (F : IsometricFilling X) : ∃ x : X, ∀ θ, Real.pi / 3 ≤ dist x (F.ι θ) := by
  obtain ⟨x, -, hx⟩ := FillingRadius.exists_far_point F.isometry_ι (S := univ)
    ⟨isCompact_univ, fun θ => mem_univ _, by
      rintro ⟨r, hr, hb⟩
      exact F.no_boundary_retraction ⟨fun x => r ⟨x, mem_univ x⟩, by fun_prop, hb⟩⟩
  exact ⟨x, hx⟩

end Metric

/-! ### Fillings close to the circle -/

/-- The identity of the circle is not homotopic to a constant. -/
theorem not_nullhomotopic : ¬ (ContinuousMap.id Circle2Pi).Nullhomotopic := by
  intro h
  have : ContractibleSpace Circle2Pi := (contractible_iff_id_nullhomotopic _).2 h
  exact TopologicalSurfaceFilling.no_retraction_of_mem_squares id continuous_id
    (TopologicalSurfaceFilling.boundary_relation_of_simplyConnected id continuous_id)
    ⟨id, continuous_id, fun _ => rfl⟩

/-- The track of a contraction of a loop fills it. -/
theorem fills_of_homotopy {X : Type*} [MetricSpace X] {c : Circle2Pi → X}
    {G : I × Circle2Pi → X} (hG : Continuous G) (h0 : ∀ θ, G (0, θ) = c θ) {m : X}
    (h1 : ∀ θ, G (1, θ) = m) : Fills c (range G) := by
  refine ⟨isCompact_range hG, fun θ => ⟨(0, θ), h0 θ⟩, ?_⟩
  rintro ⟨r, hr, hrc⟩
  have hm : m ∈ range G := ⟨(1, 0), h1 0⟩
  refine not_nullhomotopic ⟨r ⟨m, hm⟩, ⟨⟨⟨fun p => r ⟨G p, mem_range_self p⟩, by fun_prop⟩,
    fun θ => ?_, fun θ => ?_⟩⟩⟩
  · refine Eq.trans ?_ (hrc θ)
    exact congrArg r (Subtype.ext (h0 θ))
  · exact congrArg r (Subtype.ext (h1 θ))

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Three equally spaced points of the circle. -/
def pt (i : Fin 3) : Circle2Pi := ((2 * Real.pi / 3 * (i : ℕ) : ℝ) : Circle2Pi)

theorem dist_pt {i j : Fin 3} (h : i ≠ j) : dist (pt i) (pt j) = 2 * Real.pi / 3 := by
  have hπ := Real.pi_pos
  have key : ∀ y : ℝ, |y| ≤ Real.pi → ‖(y : Circle2Pi)‖ = |y| := fun y hy =>
    (AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) (by positivity)).2
      (by rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; linarith)
  have h1 : ‖((2 * Real.pi / 3 : ℝ) : Circle2Pi)‖ = 2 * Real.pi / 3 := by
    rw [key _ (by rw [abs_of_pos (by positivity)]; linarith), abs_of_pos (by positivity)]
  have h2 : ‖((4 * Real.pi / 3 : ℝ) : Circle2Pi)‖ = 2 * Real.pi / 3 := by
    have h3 : ((4 * Real.pi / 3 : ℝ) : Circle2Pi) = -((2 * Real.pi / 3 : ℝ) : Circle2Pi) := by
      rw [← AddCircle.coe_neg, ← sub_eq_zero, ← AddCircle.coe_sub,
        show 4 * Real.pi / 3 - -(2 * Real.pi / 3) = 2 * Real.pi by ring, AddCircle.coe_period]
    rw [h3, norm_neg, h1]
  rw [dist_eq_norm, pt, pt, ← AddCircle.coe_sub]
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at h ⊢ <;>
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, mul_one]
  · rw [zero_sub, AddCircle.coe_neg, norm_neg, h1]
  · rw [zero_sub, AddCircle.coe_neg, norm_neg]
    refine Eq.trans ?_ h2
    congr 2
    ring
  · rw [sub_zero, h1]
  · rw [← norm_neg, ← AddCircle.coe_neg]
    refine Eq.trans ?_ h1
    congr 2
    ring
  · rw [sub_zero]
    refine Eq.trans ?_ h2
    congr 2
    ring
  · refine Eq.trans ?_ h1
    congr 2
    ring

/-- Every point of the circle is within `π / 3` of one of the three points. -/
theorem exists_pt_near (θ : Circle2Pi) : ∃ i, dist θ (pt i) ≤ Real.pi / 3 := by
  have hπ := Real.pi_pos
  obtain ⟨x, rfl, hx⟩ := exists_rep θ
  have hx' : |x| ≤ Real.pi := by
    rw [hx]
    refine (AddCircle.norm_le_half_period _ (by positivity)).trans_eq ?_
    rw [abs_of_pos (by positivity)]
    ring
  obtain ⟨h1, h2⟩ := abs_le.1 hx'
  have near : ∀ y : ℝ, |y| ≤ Real.pi / 3 → ‖(y : Circle2Pi)‖ ≤ Real.pi / 3 := fun y hy =>
    (QuotientAddGroup.norm_mk_le_norm (m := y)).trans hy
  rcases le_total (-(Real.pi / 3)) x with h3 | h3
  · rcases le_total x (Real.pi / 3) with h4 | h4
    · refine ⟨0, ?_⟩
      rw [dist_eq_norm, pt, ← AddCircle.coe_sub]
      refine near _ ?_
      rw [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, mul_zero, sub_zero]
      exact abs_le.2 ⟨h3, h4⟩
    · refine ⟨1, ?_⟩
      rw [dist_eq_norm, pt, ← AddCircle.coe_sub]
      refine near _ ?_
      rw [Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.cast_one, mul_one]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · refine ⟨2, ?_⟩
    have h5 : (x : Circle2Pi) = ((x + 2 * Real.pi : ℝ) : Circle2Pi) := by
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    rw [dist_eq_norm, pt, h5, ← AddCircle.coe_sub]
    refine near _ ?_
    rw [Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.cast_ofNat]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The hat function at the `i`-th point. -/
def hat (i : Fin 3) (θ : Circle2Pi) : ℝ := max 0 (1 - 3 / Real.pi * dist θ (pt i))

theorem continuous_hat (i : Fin 3) : Continuous (hat i) := by
  unfold hat
  fun_prop

theorem hat_eq_zero {i j : Fin 3} (h : i ≠ j) {θ : Circle2Pi}
    (hθ : dist θ (pt i) ≤ Real.pi / 3) : hat j θ = 0 := by
  have hπ := Real.pi_pos
  have h1 := dist_triangle_left (pt i) (pt j) θ
  rw [dist_pt h] at h1
  have h2 : Real.pi / 3 ≤ dist θ (pt j) := by linarith
  refine max_eq_left (sub_nonpos.2 ?_)
  calc (1 : ℝ) = 3 / Real.pi * (Real.pi / 3) := by field_simp
    _ ≤ _ := by gcongr

/-- **A center gives a filling.** If `m` is within `R ≥ π / 3` of three equally spaced points of an
isometric circle in a normed space, then some filling stays within `R` of the circle. -/
theorem exists_filling_of_center {c : Circle2Pi → V} (hc : Isometry c) {m : V} {R : ℝ}
    (hR : Real.pi / 3 ≤ R) (hm : ∀ i, dist m (c (pt i)) ≤ R) :
    ∃ S : Set V, Fills c S ∧ ∀ x ∈ S, ∃ θ, dist x (c θ) ≤ R := by
  have hπ := Real.pi_pos
  set q : Circle2Pi → V := fun θ => ∑ i, hat i θ • (c (pt i) - m) with hq
  have hcc := hc.continuous
  have hqc : Continuous q :=
    continuous_finsetSum _ fun i _ => (continuous_hat i).smul continuous_const
  set G : I × Circle2Pi → V := fun p =>
    (1 - (p.1 : ℝ)) • c p.2 + (p.1 : ℝ) • (m + (1 - (p.1 : ℝ)) • q p.2) with hG
  have hs : Continuous fun p : I × Circle2Pi => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hGc : Continuous G :=
    ((continuous_const.sub hs).smul (hcc.comp continuous_snd)).add
      (hs.smul (continuous_const.add ((continuous_const.sub hs).smul (hqc.comp continuous_snd))))
  refine ⟨range G, fills_of_homotopy (m := m) hGc (fun θ => ?_) (fun θ => ?_), ?_⟩
  · simp [hG]
  · simp [hG]
  rintro _ ⟨⟨t, θ⟩, rfl⟩
  obtain ⟨i, hi⟩ := exists_pt_near θ
  refine ⟨pt i, ?_⟩
  have hqi : q θ = hat i θ • (c (pt i) - m) :=
    Finset.sum_eq_single i (fun j _ hj => by rw [hat_eq_zero hj.symm hi, zero_smul])
      (fun h => absurd (Finset.mem_univ i) h)
  have hh0 : 0 ≤ hat i θ := le_max_left _ _
  have hh1 : hat i θ ≤ 1 := max_le zero_le_one (sub_le_self _ (by positivity))
  have hball := convex_closedBall (c (pt i)) R
  have hR0 : 0 ≤ R := by linarith
  have h1 : c θ ∈ closedBall (c (pt i)) R := by
    rw [mem_closedBall, hc.dist_eq]
    linarith
  have h2 : m + (1 - (t : ℝ)) • q θ ∈ closedBall (c (pt i)) R := by
    have h3 := hball.add_smul_sub_mem (mem_closedBall.2 (hm i)) (mem_closedBall_self hR0)
      (t := (1 - (t : ℝ)) * hat i θ)
      ⟨mul_nonneg (sub_nonneg.2 t.2.2) hh0, by nlinarith [t.2.1, t.2.2]⟩
    rwa [hqi, smul_smul]
  exact hball h1 h2 (sub_nonneg.2 t.2.2) t.2.1 (by ring)

/-- **`4π / 9` suffices in every normed space**: the centroid of three equally spaced points is
within `4π / 9` of each of them. -/
theorem exists_filling_four_pi_div_nine {c : Circle2Pi → V} (hc : Isometry c) :
    ∃ S : Set V, Fills c S ∧ ∀ x ∈ S, ∃ θ, dist x (c θ) ≤ 4 * Real.pi / 9 := by
  have hπ := Real.pi_pos
  refine exists_filling_of_center hc (m := (3 : ℝ)⁻¹ • ∑ j, c (pt j)) (by linarith) fun i => ?_
  have h1 : (3 : ℝ)⁻¹ • ∑ j, c (pt j) - c (pt i) = (3 : ℝ)⁻¹ • ∑ j, (c (pt j) - c (pt i)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h2 : ∑ j, ‖c (pt j) - c (pt i)‖ = 4 * Real.pi / 3 := by
    have h3 : ∀ j, ‖c (pt j) - c (pt i)‖ = if j = i then 0 else 2 * Real.pi / 3 := fun j => by
      split_ifs with h
      · rw [h, sub_self, norm_zero]
      · rw [← dist_eq_norm, hc.dist_eq, dist_pt h]
    simp only [h3]
    fin_cases i <;> simp [Fin.sum_univ_three] <;> ring
  calc (3 : ℝ)⁻¹ * ‖∑ j, (c (pt j) - c (pt i))‖ ≤ 3⁻¹ * (4 * Real.pi / 3) := by
        rw [← h2]
        gcongr
        exact norm_sum_le _ _
    _ = 4 * Real.pi / 9 := by ring

/-- **The filling radius of the circle in a normed space** lies between `π / 3` and any
`R ≥ π / 3` for which three equally spaced points have a common center at distance `R`. -/
theorem fillRad_mem_Icc_of_center {c : Circle2Pi → V} (hc : Isometry c) {m : V} {R : ℝ}
    (hR : Real.pi / 3 ≤ R) (hm : ∀ i, dist m (c (pt i)) ≤ R) :
    fillRad c ∈ Icc (Real.pi / 3) R := by
  obtain ⟨S, hS, hSR⟩ := exists_filling_of_center hc hR hm
  have hmem : R ∈ {r | ∃ S : Set V, Fills c S ∧ ∀ x ∈ S, infDist x (range c) ≤ r} :=
    ⟨S, hS, fun x hx => (hSR x hx).elim fun θ h =>
      (infDist_le_dist_of_mem (mem_range_self θ)).trans h⟩
  have hlow : ∀ r ∈ {r | ∃ S : Set V, Fills c S ∧ ∀ x ∈ S, infDist x (range c) ≤ r},
      Real.pi / 3 ≤ r := by
    rintro r ⟨S, hS, h⟩
    obtain ⟨x, hx, hf⟩ := exists_far_point hc hS
    refine le_trans ((le_infDist (range_nonempty c)).2 ?_) (h x hx)
    rintro _ ⟨θ, rfl⟩
    exact hf θ
  exact ⟨le_csInf ⟨R, hmem⟩ hlow, csInf_le ⟨_, hlow⟩ hmem⟩

/-- **The filling radius of an isometric circle of length `2π` lies in `[π / 3, 4π / 9]`, in every
normed space.** -/
theorem fillRad_mem_Icc {c : Circle2Pi → V} (hc : Isometry c) :
    fillRad c ∈ Icc (Real.pi / 3) (4 * Real.pi / 9) := by
  have hπ := Real.pi_pos
  obtain ⟨S, hS, hSR⟩ := exists_filling_four_pi_div_nine hc
  have hmem : 4 * Real.pi / 9 ∈
      {r | ∃ S : Set V, Fills c S ∧ ∀ x ∈ S, infDist x (range c) ≤ r} :=
    ⟨S, hS, fun x hx => (hSR x hx).elim fun θ h =>
      (infDist_le_dist_of_mem (mem_range_self θ)).trans h⟩
  have hlow : ∀ r ∈ {r | ∃ S : Set V, Fills c S ∧ ∀ x ∈ S, infDist x (range c) ≤ r},
      Real.pi / 3 ≤ r := by
    rintro r ⟨S, hS, h⟩
    obtain ⟨x, hx, hf⟩ := exists_far_point hc hS
    refine le_trans ((le_infDist (range_nonempty c)).2 ?_) (h x hx)
    rintro _ ⟨θ, rfl⟩
    exact hf θ
  exact ⟨le_csInf ⟨_, hmem⟩ hlow, csInf_le ⟨_, hlow⟩ hmem⟩

end Normed

/-! ### The space of continuous functions: exactly `π / 3` -/

open scoped BoundedContinuousFunction

/-- The circle in `C(S¹)`: the point `θ` goes to the distance function from `θ`. -/
def distCircle (θ : Circle2Pi) : Circle2Pi →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun v => dist v θ, by fun_prop⟩

theorem abs_dist_sub_le_right (v a b : Circle2Pi) : |dist v a - dist v b| ≤ dist a b := by
  rw [dist_comm v a, dist_comm v b]
  exact abs_dist_sub_le a b v

theorem isometry_distCircle : Isometry distCircle := by
  refine Isometry.of_dist_eq fun a b => le_antisymm ?_ ?_
  · refine (BoundedContinuousFunction.dist_le dist_nonneg).2 fun v => ?_
    exact abs_dist_sub_le_right v a b
  · have h := BoundedContinuousFunction.dist_coe_le_dist (f := distCircle a) (g := distCircle b) a
    change |dist a a - dist a b| ≤ _ at h
    rwa [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at h

/-- The center of three equally spaced points in `C(S¹)`. -/
def distCenter : Circle2Pi →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
  ⟨fun v => max (dist v (pt 0)) (max (dist v (pt 1)) (dist v (pt 2))) - Real.pi / 3, by fun_prop⟩

/-- **In `C(S¹)` with the sup norm the filling radius of the circle is exactly `π / 3`.** -/
theorem fillRad_distCircle : fillRad distCircle = Real.pi / 3 := by
  have hπ := Real.pi_pos
  have h := fillRad_mem_Icc_of_center isometry_distCircle (m := distCenter) le_rfl fun i => ?_
  · exact le_antisymm h.2 h.1
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun v => ?_
  change |max (dist v (pt 0)) (max (dist v (pt 1)) (dist v (pt 2))) - Real.pi / 3 -
    dist v (pt i)| ≤ Real.pi / 3
  have hj : ∀ j, dist v (pt j) ≤ dist v (pt i) + 2 * Real.pi / 3 := fun j => by
    rcases eq_or_ne i j with h | h
    · rw [h]
      linarith
    · rw [← dist_pt h]
      exact dist_triangle v (pt i) (pt j)
  have hi : dist v (pt i) ≤ max (dist v (pt 0)) (max (dist v (pt 1)) (dist v (pt 2))) := by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hle := max_le (hj 0) (max_le (hj 1) (hj 2))
  exact abs_le.2 ⟨by linarith, by linarith⟩

end FillingRadius

end
