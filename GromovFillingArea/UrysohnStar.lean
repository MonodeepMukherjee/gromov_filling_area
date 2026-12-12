/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.UrysohnFilling

/-!
# Star-tree targets: fibre width `≥ 2π/3`

A **star** (an `N`-pod, or a cone over any discrete set of legs) is encoded abstractly by a
target space `Y` with

* a centre `c : Y` and a continuous radius `r : Y → ℝ` vanishing exactly at `c`;
* a leg label `leg : Y → L` into a discrete space, continuous off the centre;
* injectivity of `(leg, r)` off the centre.

## Results

* `exists_far_pair_star`: every continuous `g : S¹ → Y` (circle of length `2π`) identifies two
  points at distance at least `2π/3`.
* `two_pi_div_three_le_fibreWidth_star`: for an isometric filling `M`, every continuous map
  `M → Y` to a star has a fibre of diameter at least `2π/3`.

The constant is sharp: the tripod map of the hemisphere has width `2π/3`
(`scripts/urysohn_width_numerics.py`). For an interval target the bound is `π`
(`UrysohnFilling`); a third leg lowers it to `2π/3`.

## Proof

If `r ∘ g` has no zero, the image lies in one leg and real Borsuk–Ulam applies (distance `π`).
Otherwise, unless two zeros are already `2π/3` apart, the zeros near a zero `z₀` lie within
`2π/3` of it. So the zero-free arc `(a, b)` through `z₀ + π` has length `b - a > 4π/3`. It maps
into a single leg, and the **universal chord** argument with chord `d = (b - a)/2` (IVT for
`r(g(x + d)) - r(g x)` on `[a, a + d]`) gives `g x = g (x + d)` with `d > 2π/3`.
-/

open Set Metric UrysohnWidth
open scoped ENNReal

@[expose] public section

noncomputable section

namespace UrysohnStar

/-- Circle distance of lifts that are at most `π` apart. -/
theorem dist_coe_coe_of_abs_le {x y : ℝ} (h : |x - y| ≤ Real.pi) :
    dist (x : Circle2Pi) (y : Circle2Pi) = |x - y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  refine (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr ?_
  rw [abs_of_pos Real.two_pi_pos]
  linarith

theorem coe_sub_two_pi (t : ℝ) : ((t - 2 * Real.pi : ℝ) : Circle2Pi) = (t : Circle2Pi) := by
  rw [← AddCircle.coe_add_period (2 * Real.pi) (t - 2 * Real.pi), sub_add_cancel]

variable {Y L : Type*} [TopologicalSpace Y] [TopologicalSpace L] [DiscreteTopology L]
  {c : Y} {r : Y → ℝ} {leg : Y → L}

/-- A continuous map into `Y` avoiding the centre on a preconnected set has constant leg. -/
theorem leg_const {G : ℝ → Y} (hG : Continuous G) (hleg : ContinuousOn leg {c}ᶜ) {s : Set ℝ}
    (hs : IsPreconnected s) (hc : ∀ t ∈ s, G t ≠ c) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    leg (G x) = leg (G y) :=
  hs.constant (f := leg ∘ G) (hleg.comp hG.continuousOn fun t ht => hc t ht) hx hy

/-- The zero-free case: the image lies in one leg and Borsuk–Ulam gives an antipodal pair. -/
theorem exists_far_pair_of_no_zero (hr : Continuous r) (hr0 : ∀ y, r y = 0 ↔ y = c)
    (hleg : ContinuousOn leg {c}ᶜ)
    (hinj : ∀ y y', y ≠ c → y' ≠ c → leg y = leg y' → r y = r y' → y = y')
    {g : Circle2Pi → Y} (hg : Continuous g) (hz : ∀ t : ℝ, r (g t) ≠ 0) :
    ∃ θ θ' : Circle2Pi, g θ = g θ' ∧ 2 * Real.pi / 3 ≤ dist θ θ' := by
  have hG : Continuous (fun t : ℝ => g t) := hg.comp (AddCircle.continuous_mk' _)
  have hc : ∀ t : ℝ, g t ≠ c := fun t h => hz t ((hr0 _).2 h)
  obtain ⟨θ, hθ⟩ := UrysohnFilling.exists_antipodal_eq (hr.comp hg)
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have he : ((t : ℝ) : Circle2Pi) + (Real.pi : Circle2Pi) = ((t + Real.pi : ℝ) : Circle2Pi) :=
    (AddCircle.coe_add _ _ _).symm
  refine ⟨(t : Circle2Pi), ((t + Real.pi : ℝ) : Circle2Pi), ?_, ?_⟩
  · refine hinj _ _ (hc t) (hc _) ?_ ?_
    · exact leg_const hG hleg isPreconnected_univ (fun s _ => hc s) (mem_univ t) (mem_univ _)
    · rw [← he]; exact hθ
  · have := circle2Pi_dist_add_pi (t : Circle2Pi)
    rw [he] at this
    rw [this]
    linarith [Real.pi_pos]

/-- **Star targets identify a pair at distance `≥ 2π/3`.** -/
theorem exists_far_pair_star (hr : Continuous r) (hr0 : ∀ y, r y = 0 ↔ y = c)
    (hleg : ContinuousOn leg {c}ᶜ)
    (hinj : ∀ y y', y ≠ c → y' ≠ c → leg y = leg y' → r y = r y' → y = y')
    {g : Circle2Pi → Y} (hg : Continuous g) :
    ∃ θ θ' : Circle2Pi, g θ = g θ' ∧ 2 * Real.pi / 3 ≤ dist θ θ' := by
  have hπ := Real.pi_pos
  set G : ℝ → Y := fun t => g t with hGdef
  have hG : Continuous G := hg.comp (AddCircle.continuous_mk' _)
  set R : ℝ → ℝ := fun t => r (G t) with hRdef
  have hR : Continuous R := hr.comp hG
  have hper : ∀ t, R (t + 2 * Real.pi) = R t := fun t => by
    simp only [hRdef, hGdef, AddCircle.coe_add_period]
  by_cases hz : ∀ t : ℝ, r (g t) ≠ 0
  · exact exists_far_pair_of_no_zero hr hr0 hleg hinj hg hz
  push Not at hz
  obtain ⟨z₀, hz₀⟩ := hz
  have hzc : ∀ t, R t = 0 → G t = c := fun t h => (hr0 _).1 h
  by_cases hfar : ∃ s s' : ℝ, R s = 0 ∧ R s' = 0 ∧
      2 * Real.pi / 3 ≤ dist (s : Circle2Pi) (s' : Circle2Pi)
  · obtain ⟨s, s', hs, hs', hd⟩ := hfar
    exact ⟨s, s', (hzc s hs).trans (hzc s' hs').symm, hd⟩
  push Not at hfar
  -- the last zero `a` before `z₀ + π` and the first zero `b` after it
  set A : Set ℝ := Icc z₀ (z₀ + Real.pi) ∩ R ⁻¹' {0} with hA
  set B : Set ℝ := Icc (z₀ + Real.pi) (z₀ + 2 * Real.pi) ∩ R ⁻¹' {0} with hB
  have hAc : IsClosed A := isClosed_Icc.inter (isClosed_singleton.preimage hR)
  have hBc : IsClosed B := isClosed_Icc.inter (isClosed_singleton.preimage hR)
  have hAne : A.Nonempty := ⟨z₀, ⟨le_rfl, by linarith⟩, hz₀⟩
  have hBne : B.Nonempty := ⟨z₀ + 2 * Real.pi, ⟨by linarith, le_rfl⟩,
    show R _ = 0 by rw [hper]; exact hz₀⟩
  have hAbdd : BddAbove A := ⟨z₀ + Real.pi, fun t ht => ht.1.2⟩
  have hBbdd : BddBelow B := ⟨z₀ + Real.pi, fun t ht => ht.1.1⟩
  set a := sSup A with ha
  set b := sInf B with hb
  have haA : a ∈ A := hAc.csSup_mem hAne hAbdd
  have hbB : b ∈ B := hBc.csInf_mem hBne hBbdd
  have hRa : R a = 0 := haA.2
  have hRb : R b = 0 := hbB.2
  have hpos : ∀ t ∈ Ioo a b, R t ≠ 0 := by
    intro t ht h0
    rcases le_total t (z₀ + Real.pi) with h | h
    · have : t ≤ a := le_csSup hAbdd ⟨⟨by linarith [haA.1.1, ht.1], h⟩, h0⟩
      linarith [ht.1]
    · have : b ≤ t := csInf_le hBbdd ⟨⟨h, by linarith [hbB.1.2, ht.2]⟩, h0⟩
      linarith [ht.2]
  -- distance bookkeeping
  have ha1 : a < z₀ + 2 * Real.pi / 3 := by
    have h := hfar a z₀ hRa hz₀
    rw [dist_coe_coe_of_abs_le (abs_le.2 ⟨by linarith [haA.1.1], by linarith [haA.1.2]⟩),
      abs_of_nonneg (by linarith [haA.1.1])] at h
    linarith
  have hb1 : z₀ + 4 * Real.pi / 3 < b := by
    have h := hfar b z₀ hRb hz₀
    rw [← coe_sub_two_pi b, dist_coe_coe_of_abs_le
        (abs_le.2 ⟨by linarith [hbB.1.1], by linarith [hbB.1.2]⟩),
      abs_of_nonpos (by linarith [hbB.1.2])] at h
    linarith
  have hab2 : b - a ≤ 2 * Real.pi := by linarith [haA.1.1, hbB.1.2]
  have hab : 4 * Real.pi / 3 < b - a := by
    rcases le_or_gt (b - a) Real.pi with h | h
    · have h' := hfar a b hRa hRb
      rw [dist_coe_coe_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
        abs_of_nonpos (by linarith)] at h'
      linarith
    · have h' := hfar a b hRa hRb
      rw [← coe_sub_two_pi b, dist_coe_coe_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
        abs_of_nonneg (by linarith)] at h'
      linarith
  -- universal chord with `d = (b - a) / 2`
  set d := (b - a) / 2 with hd
  have hmid : R (a + d) ≠ 0 := hpos _ ⟨by linarith, by linarith⟩
  set k : ℝ → ℝ := fun t => R (t + d) - R t with hk
  have hkc : Continuous k := (hR.comp (continuous_id.add continuous_const)).sub hR
  have hka : k a = R (a + d) := by simp only [hk, hRa, sub_zero]
  have hkb : k (a + d) = -R (a + d) := by
    simp only [hk, show a + d + d = b by rw [hd]; ring, hRb, zero_sub]
  have h0 : (0 : ℝ) ∈ uIcc (k a) (k (a + d)) := by
    rw [hka, hkb, mem_uIcc]
    rcases le_total (R (a + d)) 0 with h | h
    · exact Or.inl ⟨h, by linarith⟩
    · exact Or.inr ⟨by linarith, h⟩
  obtain ⟨x, hx, hkx⟩ := intermediate_value_uIcc hkc.continuousOn h0
  rw [uIcc_of_le (by linarith)] at hx
  have hxa : x ≠ a := fun h => hmid (by rw [← hka, ← h]; exact hkx)
  have hxb : x ≠ a + d := fun h => hmid (by
    have : k (a + d) = 0 := h ▸ hkx
    linarith [hkb.symm.trans this])
  have hx1 : x ∈ Ioo a b := ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), by linarith [hx.2]⟩
  have hx2 : x + d ∈ Ioo a b :=
    ⟨by linarith [hx.1], by linarith [lt_of_le_of_ne hx.2 hxb]⟩
  have hGc : ∀ t ∈ Ioo a b, G t ≠ c := fun t ht h => hpos t ht (by
    simp only [hRdef, h]; exact (hr0 c).2 rfl)
  refine ⟨(x : Circle2Pi), ((x + d : ℝ) : Circle2Pi), ?_, ?_⟩
  · refine hinj _ _ (hGc x hx1) (hGc _ hx2) ?_ ?_
    · exact leg_const hG hleg isPreconnected_Ioo hGc hx1 hx2
    · exact (sub_eq_zero.1 hkx).symm
  · rw [dist_coe_coe_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩),
      show x - (x + d) = -d by ring, abs_neg, abs_of_pos (by linarith)]
    linarith

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Star width of a filling.** Every continuous map from an isometric filling to a star has a
fibre of diameter at least `2π/3`. -/
theorem two_pi_div_three_le_fibreWidth_star (F : IsometricFilling M)
    (hr : Continuous r) (hr0 : ∀ y, r y = 0 ↔ y = c) (hleg : ContinuousOn leg {c}ᶜ)
    (hinj : ∀ y y', y ≠ c → y' ≠ c → leg y = leg y' → r y = r y' → y = y')
    {f : M → Y} (hf : Continuous f) :
    ENNReal.ofReal (2 * Real.pi / 3) ≤ fibreWidth f := by
  obtain ⟨θ, θ', h, hd⟩ :=
    exists_far_pair_star hr hr0 hleg hinj (hf.comp F.isometry_ι.continuous)
  calc ENNReal.ofReal (2 * Real.pi / 3) ≤ ENNReal.ofReal (dist θ θ') :=
        ENNReal.ofReal_le_ofReal hd
    _ = edist (F.ι θ) (F.ι θ') := by rw [F.isometry_ι.edist_eq, edist_dist]
    _ ≤ fibreWidth f := edist_le_fibreWidth h

/-- The width of a filling relative to a star target is at least `2π/3`. -/
theorem two_pi_div_three_le_widthInto_star (F : IsometricFilling M)
    (hr : Continuous r) (hr0 : ∀ y, r y = 0 ↔ y = c) (hleg : ContinuousOn leg {c}ᶜ)
    (hinj : ∀ y y', y ≠ c → y' ≠ c → leg y = leg y' → r y = r y' → y = y') :
    ENNReal.ofReal (2 * Real.pi / 3) ≤ widthInto M Y :=
  le_widthInto fun f => two_pi_div_three_le_fibreWidth_star F hr hr0 hleg hinj f.continuous

end UrysohnStar

end

end
