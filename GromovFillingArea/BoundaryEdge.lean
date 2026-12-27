/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.EdgeLimit
public import GromovFillingArea.TorusAnchors

/-!
# The boundary edge of a chart as an arc of the circle

* `integral_comp_param`: `∫_c^d φ(θ) (γ ∘ θ)' = ∫_{θ c}^{θ d} φ γ'` for Lipschitz `φ, γ, θ`; no
  monotonicity is needed. The difference of the two sides changes by `O(|y' - y|²)`, so its
  derivative vanishes.
* `exists_lift`: a short Lipschitz curve in the boundary circle has a Lipschitz angle.
* `edge_integral`: along an injective curve `E` in the circle, `∫ f(E) (g ∘ E)'` is `± ∮ f dg`
  for every `f` that vanishes on the rest of the circle; the sign depends only on `E`.
-/

@[expose] public section

namespace BoundaryEdge

open Set Filter Topology MeasureTheory intervalIntegral EdgeLimit TorusAnchors
open scoped NNReal

/-- One step of the Riemann sum has a quadratic error. -/
theorem step_error {φ γ : ℝ → ℝ} {Kφ Kγ : ℝ≥0} (hφ : LipschitzWith Kφ φ) (hγ : LipschitzWith Kγ γ)
    (a b : ℝ) : |(∫ t in a..b, φ t * deriv γ t) - φ a * (γ b - γ a)| ≤ Kφ * Kγ * |b - a| ^ 2 := by
  have hint : IntervalIntegrable (deriv γ) volume a b :=
    (ac_of_lipschitz (a := a) (b := b) hγ).intervalIntegrable_deriv
  have hint2 : IntervalIntegrable (fun t => φ t * deriv γ t) volume a b :=
    hint.continuousOn_mul hφ.continuous.continuousOn
  have h1 : (∫ t in a..b, φ t * deriv γ t) - φ a * (γ b - γ a) =
      ∫ t in a..b, (φ t - φ a) * deriv γ t := by
    rw [← (ac_of_lipschitz (a := a) (b := b) hγ).integral_deriv_eq_sub,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint2
      (hint.const_mul _)]
    congr 1
    funext t
    ring
  rw [h1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := Kφ * Kγ * |b - a|) fun t ht => ?_).trans_eq
    (by ring)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 : |φ t - φ a| ≤ Kφ * |b - a| := by
    have h := hφ.dist_le_mul t a
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc ht)) Kφ.coe_nonneg)
  calc |φ t - φ a| * |deriv γ t| ≤ Kφ * |b - a| * Kγ :=
        mul_le_mul h2 (abs_deriv_le hγ t) (abs_nonneg _) (by positivity)
    _ = Kφ * Kγ * |b - a| := by ring

/-- **Change of parameter** for `∫ φ dγ`. -/
theorem integral_comp_param {φ γ θ : ℝ → ℝ} {Kφ Kγ Kθ : ℝ≥0} (hφ : LipschitzWith Kφ φ)
    (hγ : LipschitzWith Kγ γ) (hθ : LipschitzWith Kθ θ) (c d : ℝ) :
    ∫ y in c..d, φ (θ y) * deriv (fun y => γ (θ y)) y = ∫ t in θ c..θ d, φ t * deriv γ t := by
  have hφθ : LipschitzWith (Kφ * Kθ) fun y => φ (θ y) := hφ.comp hθ
  have hγθ : LipschitzWith (Kγ * Kθ) fun y => γ (θ y) := hγ.comp hθ
  have hi1 : ∀ a b, IntervalIntegrable (fun y => φ (θ y) * deriv (fun y => γ (θ y)) y)
      volume a b := fun a b =>
    (ac_of_lipschitz (a := a) (b := b) hγθ).intervalIntegrable_deriv.continuousOn_mul
      hφθ.continuous.continuousOn
  have hi2 : ∀ a b, IntervalIntegrable (fun t => φ t * deriv γ t) volume a b := fun a b =>
    (ac_of_lipschitz (a := a) (b := b) hγ).intervalIntegrable_deriv.continuousOn_mul
      hφ.continuous.continuousOn
  set Δ : ℝ → ℝ := fun y => (∫ y in c..y, φ (θ y) * deriv (fun y => γ (θ y)) y) -
    ∫ t in θ c..θ y, φ t * deriv γ t with hΔ
  set K : ℝ := (Kφ * Kθ : ℝ≥0) * (Kγ * Kθ : ℝ≥0) + Kφ * Kγ * (Kθ : ℝ) ^ 2 with hK
  have hquad : ∀ y z, |Δ z - Δ y| ≤ K * |z - y| ^ 2 := by
    intro y z
    have e1 := step_error hφθ hγθ y z
    have e2 := step_error hφ hγ (θ y) (θ z)
    have e3 : |θ z - θ y| ≤ Kθ * |z - y| := by
      have := hθ.dist_le_mul z y
      rwa [Real.dist_eq, Real.dist_eq] at this
    have e4 : Kφ * Kγ * |θ z - θ y| ^ 2 ≤ Kφ * Kγ * (Kθ : ℝ) ^ 2 * |z - y| ^ 2 := by
      calc _ ≤ Kφ * Kγ * (Kθ * |z - y|) ^ 2 := by gcongr
        _ = _ := by ring
    have e5 : Δ z - Δ y = (∫ y in y..z, φ (θ y) * deriv (fun y => γ (θ y)) y) -
        ∫ t in θ y..θ z, φ t * deriv γ t := by
      have a1 := integral_add_adjacent_intervals (hi1 c y) (hi1 y z)
      have a2 := integral_add_adjacent_intervals (hi2 (θ c) (θ y)) (hi2 (θ y) (θ z))
      simp only [hΔ]
      linarith
    rw [e5, abs_le]
    rw [abs_le] at e1 e2
    rw [hK]
    constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2]
  have hder : ∀ y, HasDerivAt Δ 0 y := by
    intro y
    rw [hasDerivAt_iff_isLittleO]
    have hO : (fun z => Δ z - Δ y - (z - y) • (0 : ℝ)) =O[𝓝 y] fun z => (z - y) ^ 2 := by
      refine Asymptotics.IsBigO.of_bound K (Eventually.of_forall fun z => ?_)
      rw [smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
      exact hquad y z
    refine hO.trans_isLittleO ?_
    have h1 : (fun z : ℝ => (z - y) ^ 2) = (fun z => z ^ 2) ∘ fun z => z - y := rfl
    have h2 : (fun z : ℝ => z - y) = (fun z => z) ∘ fun z => z - y := rfl
    have ht : Tendsto (fun z : ℝ => z - y) (𝓝 y) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto y (f := fun z : ℝ => z - y)
    rw [h1]
    exact (Asymptotics.isLittleO_pow_id one_lt_two).comp_tendsto ht
  have hconst := is_const_of_deriv_eq_zero (fun y => (hder y).differentiableAt)
    (fun y => (hder y).deriv) d c
  have h0 : Δ c = 0 := by simp [hΔ]
  rw [h0] at hconst
  exact sub_eq_zero.1 hconst

variable {M : Type*} [MetricSpace M] {ι : Circle2Pi → M}

/-- Every angle near a given one is realized by a nearby real number. -/
theorem exists_param_near {ι : Circle2Pi → M} {K : ℝ≥0}
    (hK : ∀ a b, dist a b ≤ K * dist (ι a) (ι b)) (t₀ : ℝ) {x : M} (hx : x ∈ range ι) :
    ∃ t : ℝ, bpt ι t = x ∧ |t - t₀| ≤ K * dist x (bpt ι t₀) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective u
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  set n := round ((2 * Real.pi)⁻¹ * (s - t₀)) with hn
  refine ⟨s - n * (2 * Real.pi), ?_, ?_⟩
  · rw [bpt]
    congr 1
    have : ((n * (2 * Real.pi) : ℝ) : Circle2Pi) = 0 := by
      rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
    rw [AddCircle.coe_sub, this, sub_zero]
  · have h1 : ‖((s - t₀ : ℝ) : Circle2Pi)‖ ≤ K * dist (ι (s : Circle2Pi)) (bpt ι t₀) := by
      rw [AddCircle.coe_sub, ← dist_eq_norm]
      exact hK _ _
    refine Eq.trans_le ?_ h1
    rw [AddCircle.norm_eq' _ hp, ← hn]
    rw [show s - n * (2 * Real.pi) - t₀ = 2 * Real.pi * ((2 * Real.pi)⁻¹ * (s - t₀) - n) by
      field_simp
      ring, abs_mul, abs_of_pos hp]

/-- **Lift.** A Lipschitz curve in the circle that stays close to one of its points has a
Lipschitz angle function. -/
theorem exists_lift {K : ℝ≥0} (hK : ∀ a b, dist a b ≤ K * dist (ι a) (ι b))
    {E : ℝ → M} {c d : ℝ} {C : ℝ≥0}
    (hE : LipschitzOnWith C E (Icc c d)) (hEι : ∀ y ∈ Icc c d, E y ∈ range ι) {x₀ : M}
    (hx₀ : x₀ ∈ range ι) (hnear : ∀ y ∈ Icc c d, K * dist (E y) x₀ ≤ Real.pi / 4) :
    ∃ θ : ℝ → ℝ, LipschitzWith (K * C) θ ∧ (∀ y ∈ Icc c d, bpt ι (θ y) = E y) ∧
      ∀ y ∈ Icc c d, ∀ z ∈ Icc c d, |θ y - θ z| ≤ Real.pi / 2 := by
  have hπ := Real.pi_pos
  obtain ⟨t₀, ht₀, -⟩ := exists_param_near hK 0 hx₀
  have hex : ∀ y ∈ Icc c d, ∃ t : ℝ, bpt ι t = E y ∧ |t - t₀| ≤ Real.pi / 4 := by
    intro y hy
    obtain ⟨t, h1, h2⟩ := exists_param_near hK t₀ (hEι y hy)
    exact ⟨t, h1, h2.trans (by rw [ht₀]; exact hnear y hy)⟩
  choose! θ hθ1 hθ2 using hex
  have hclose : ∀ y ∈ Icc c d, ∀ z ∈ Icc c d, |θ y - θ z| ≤ Real.pi / 2 := by
    intro y hy z hz
    have a := abs_le.1 (hθ2 y hy)
    have b := abs_le.1 (hθ2 z hz)
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  have hLip : LipschitzOnWith (K * C) θ (Icc c d) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    have h0 := hE.dist_le_mul y hy z hz
    rw [← hθ1 y hy, ← hθ1 z hz] at h0
    have h1 : dist (θ y : Circle2Pi) (θ z) ≤ K * (C * dist y z) :=
      (hK _ _).trans (mul_le_mul_of_nonneg_left h0 K.coe_nonneg)
    rw [dist_eq_norm, ← AddCircle.coe_sub,
      (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (by positivity)).2] at h1
    · rwa [Real.dist_eq, NNReal.coe_mul, mul_assoc]
    · rw [abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      linarith [hclose y hy z hz]
  obtain ⟨θ', h1, h2⟩ := hLip.extend_real
  refine ⟨θ', h1, fun y hy => ?_, fun y hy z hz => ?_⟩
  · rw [← h2 hy]
    exact hθ1 y hy
  · rw [← h2 hy, ← h2 hz]
    exact hclose y hy z hz

theorem lipschitz_bpt (hι : RimBiLip ι) : LipschitzWith 1 (bpt ι) :=
  LipschitzWith.of_dist_le_mul fun s t => by
    simpa [Real.dist_eq] using dist_bpt_le hι s t

/-- The boundary integral of `f dg` over the whole circle. -/
noncomputable def circ (ι : Circle2Pi → M) (f g : M → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..2 * Real.pi, f (bpt ι t) * deriv (fun t => g (bpt ι t)) t

omit [MetricSpace M] in
/-- The circle integral can be started anywhere. -/
theorem circ_eq (f g : M → ℝ) (a : ℝ) :
    circ ι f g = ∫ t in a..a + 2 * Real.pi, f (bpt ι t) * deriv (fun t => g (bpt ι t)) t := by
  have hper : Function.Periodic (fun t => f (bpt ι t) * deriv (fun t => g (bpt ι t)) t)
      (2 * Real.pi) := by
    intro t
    have h : (fun t => g (bpt ι t)) = fun t => g (bpt ι (t + 2 * Real.pi)) := by
      funext t
      rw [bpt_add_two_pi]
    have h2 : deriv (fun t => g (bpt ι t)) (t + 2 * Real.pi) =
        deriv (fun t => g (bpt ι t)) t := by
      conv_rhs => rw [h]
      rw [deriv_comp_add_const (fun t => g (bpt ι t))]
    simp only [bpt_add_two_pi, h2]
  have := hper.intervalIntegral_add_eq 0 a
  rw [zero_add] at this
  exact this

/-- **The edge integral.** -/
theorem edge_integral (hι : RimBiLip ι) {K : ℝ≥0}
    (hK : ∀ a b, dist a b ≤ K * dist (ι a) (ι b)) {E : ℝ → M} {c d : ℝ} (hcd : c ≤ d) {C : ℝ≥0}
    (hE : LipschitzOnWith C E (Icc c d)) (hinj : InjOn E (Icc c d))
    (hEι : ∀ y ∈ Icc c d, E y ∈ range ι) {x₀ : M} (hx₀ : x₀ ∈ range ι)
    (hnear : ∀ y ∈ Icc c d, K * dist (E y) x₀ ≤ Real.pi / 4) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ (f g : M → ℝ) (Kf Kg : ℝ≥0), LipschitzWith Kf f →
      LipschitzWith Kg g → (∀ x ∈ range ι, x ∉ E '' Icc c d → f x = 0) →
      ∫ y in c..d, f (E y) * deriv (fun y => g (E y)) y = s * circ ι f g := by
  have hπ := Real.pi_pos
  obtain ⟨θ, hθ, hθE, hθc⟩ := exists_lift hK hE hEι hx₀ hnear
  have hcm : c ∈ Icc c d := ⟨le_rfl, hcd⟩
  have hdm : d ∈ Icc c d := ⟨hcd, le_rfl⟩
  have hθinj : InjOn θ (Icc c d) := fun y hy z hz h =>
    hinj hy hz (by rw [← hθE y hy, ← hθE z hz, h])
  -- both sides through the angle
  have hmain : ∀ (f g : M → ℝ) (Kf Kg : ℝ≥0), LipschitzWith Kf f → LipschitzWith Kg g →
      ∫ y in c..d, f (E y) * deriv (fun y => g (E y)) y =
        ∫ t in θ c..θ d, f (bpt ι t) * deriv (fun t => g (bpt ι t)) t := by
    intro f g Kf Kg hf hg
    refine Eq.trans ?_ (integral_comp_param (hf.comp (lipschitz_bpt hι))
      (hg.comp (lipschitz_bpt hι)) hθ c d)
    refine integral_congr_Ioo_of_le hcd fun y hy => ?_
    have hy' := Ioo_subset_Icc_self hy
    have he : (fun y => g (E y)) =ᶠ[𝓝 y] fun y => (g ∘ bpt ι) (θ y) := by
      filter_upwards [Icc_mem_nhds hy.1 hy.2] with z hz
      simp [hθE z hz]
    rw [he.deriv_eq]
    simp [hθE y hy']
  -- the arc `[a, b]` covered by the angle carries the whole circle integral
  have harc : ∀ (f g : M → ℝ) (Kf Kg : ℝ≥0), LipschitzWith Kf f → LipschitzWith Kg g →
      (∀ x ∈ range ι, x ∉ E '' Icc c d → f x = 0) → ∀ a b : ℝ, b ≤ a + 2 * Real.pi →
      (∀ y ∈ Icc c d, a ≤ θ y ∧ θ y ≤ b) →
      circ ι f g = ∫ t in a..b, f (bpt ι t) * deriv (fun t => g (bpt ι t)) t := by
    intro f g Kf Kg hf hg hf0 a b hb hrange
    have hi : ∀ p q, IntervalIntegrable
        (fun t => f (bpt ι t) * deriv (fun t => g (bpt ι t)) t) volume p q := fun p q =>
      (ac_of_lipschitz (a := p) (b := q)
        (hg.comp (lipschitz_bpt hι))).intervalIntegrable_deriv.continuousOn_mul
        (hf.comp (lipschitz_bpt hι)).continuous.continuousOn
    rw [circ_eq f g a, ← integral_add_adjacent_intervals (hi a b) (hi b _)]
    have hz : ∫ t in b..a + 2 * Real.pi, f (bpt ι t) * deriv (fun t => g (bpt ι t)) t =
        ∫ _ in b..a + 2 * Real.pi, (0 : ℝ) := by
      refine integral_congr_Ioo_of_le hb fun t ht => ?_
      have hft : f (bpt ι t) = 0 := by
        refine hf0 _ ⟨_, rfl⟩ ?_
        rintro ⟨y, hy, hyt⟩
        rw [← hθE y hy] at hyt
        have h1 : ((t - θ y : ℝ) : Circle2Pi) = 0 := by
          rw [AddCircle.coe_sub, sub_eq_zero]
          exact (hι.injective hyt).symm
        obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).1 h1
        rw [zsmul_eq_mul] at hn
        obtain ⟨h2, h3⟩ := hrange y hy
        have h4 : (0 : ℝ) < n * (2 * Real.pi) := by rw [hn]; linarith [ht.1]
        have h5 : (n : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by rw [hn]; linarith [ht.2]
        have h6 : (0 : ℝ) < n := pos_of_mul_pos_left h4 (by positivity)
        have h7 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right h5 (by positivity)
        have h8 : (0 : ℤ) < n := by exact_mod_cast h6
        have h9 : n < (1 : ℤ) := by exact_mod_cast h7
        omega
      simp [hft]
    rw [hz, intervalIntegral.integral_zero, add_zero]
  have hcd2 := abs_le.1 (hθc c hcm d hdm)
  rcases le_total (θ c) (θ d) with h | h
  · have hmono := (hθ.continuous.continuousOn.strictMonoOn_of_injOn_Icc hcd h hθinj).monotoneOn
    refine ⟨1, Or.inl rfl, fun f g Kf Kg hf hg hf0 => ?_⟩
    rw [hmain f g Kf Kg hf hg, one_mul, harc f g Kf Kg hf hg hf0 (θ c) (θ d) (by linarith)
      fun y hy => ⟨hmono hcm hy hy.1, hmono hy hdm hy.2⟩]
  · have hanti := (hθ.continuous.continuousOn.strictAntiOn_of_injOn_Icc hcd h hθinj).antitoneOn
    refine ⟨-1, Or.inr rfl, fun f g Kf Kg hf hg hf0 => ?_⟩
    rw [hmain f g Kf Kg hf hg, harc f g Kf Kg hf hg hf0 (θ d) (θ c) (by linarith)
      fun y hy => ⟨hanti hy hdm hy.2, hanti hcm hy hy.1⟩, integral_symm]
    ring

end BoundaryEdge
