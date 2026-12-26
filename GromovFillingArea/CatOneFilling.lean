/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.SphericalFilling
public import GromovFillingArea.PolyhedralCap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Every CAT(1) filling has at least the area of the hemisphere

Let `M` be an isometric filling of the circle of length `2 π`, of any genus, and suppose triangles
with one corner at a rim point `p` are no fatter than on the unit sphere (the CAT(1) condition,
`CatOneAt`). Then `8 ≤ μH[2] M`, the sharp value (`eight_le_muH_of_catOne`). No smoothness,
curvature tensor or polar coordinates are used.

Proof. Send `x` to the point of the unit sphere at distance `min (d(p, x)) π` from the north pole,
in the direction of the angle at `p` between the rim and the shortest path to `x`.

* Angles exist, because comparison angles are monotone (`exists_hasAngle`).
* Angles satisfy the triangle inequality (`HasAngle.triangle`).
* Hence the map is `1`-Lipschitz (`lipschitz_logMap`). It sends the rim to a great circle, since
  the rim leaves `p` in two opposite directions. `SphericalFilling` finishes the proof.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory
open scoped ENNReal

namespace GromovFillingArea.CatOneFilling

variable {M : Type*} [MetricSpace M]

/-- `γ` restricted to `[0, a]` is a shortest path parametrized by arc length, starting at `p`. -/
structure IsGeod (p : M) (γ : ℝ → M) (a : ℝ) : Prop where
  start : γ 0 = p
  dist_eq : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 a, dist (γ s) (γ t) = |s - t|

theorem IsGeod.dist_start {p : M} {γ : ℝ → M} {a s : ℝ} (h : IsGeod p γ a) (hs : s ∈ Icc 0 a) :
    dist p (γ s) = s := by
  have h1 := h.dist_eq 0 ⟨le_rfl, hs.1.trans hs.2⟩ s hs
  rw [h.start] at h1
  rw [h1, zero_sub, abs_neg, abs_of_nonneg hs.1]

theorem IsGeod.mono {p : M} {γ : ℝ → M} {a b : ℝ} (h : IsGeod p γ a) (hb : b ≤ a) :
    IsGeod p γ b :=
  ⟨h.start, fun s hs t ht => h.dist_eq s ⟨hs.1, hs.2.trans hb⟩ t ⟨ht.1, ht.2.trans hb⟩⟩

/-- Cosine of the spherical comparison angle at `p` for the points `γ s` and `η t`. -/
noncomputable def compCos (γ η : ℝ → M) (s t : ℝ) : ℝ :=
  (cos (dist (γ s) (η t)) - cos s * cos t) / (sin s * sin t)

/-- **The CAT(1) condition for triangles with a corner at `p`.** Points at distance less than `π`
are joined to `p` by a shortest path. In a triangle of perimeter less than `2 π`, two points on the
sides from `p` are at most as far apart as in the comparison triangle on the unit sphere; in terms
of comparison angles, moving towards `p` does not increase the angle. -/
structure CatOneAt (p : M) : Prop where
  exists_geod : ∀ x, dist p x < π → ∃ γ, IsGeod p γ (dist p x) ∧ γ (dist p x) = x
  comparison : ∀ γ η : ℝ → M, ∀ a b : ℝ, IsGeod p γ a → IsGeod p η b → a < π → b < π →
    a + b + dist (γ a) (η b) < 2 * π → ∀ s ∈ Ioc 0 a, ∀ t ∈ Ioc 0 b,
      compCos γ η a b ≤ compCos γ η s t

variable {p : M} {γ η ζ : ℝ → M} {a b c : ℝ}

theorem compCos_comm (γ η : ℝ → M) (s t : ℝ) : compCos γ η s t = compCos η γ t s := by
  simp only [compCos, dist_comm (γ s), mul_comm (cos s), mul_comm (sin s)]

theorem cos_dist_eq {s t : ℝ} (hs : s ∈ Ioo 0 π) (ht : t ∈ Ioo 0 π) :
    cos (dist (γ s) (η t)) = cos s * cos t + sin s * sin t * compCos γ η s t := by
  have h1 := (sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne'
  have h2 := (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  rw [compCos]; field_simp; ring

theorem IsGeod.dist_le (hγ : IsGeod p γ a) (hη : IsGeod p η b) {s t : ℝ} (hs : s ∈ Icc 0 a)
    (ht : t ∈ Icc 0 b) : dist (γ s) (η t) ≤ s + t := by
  have h := dist_triangle_left (γ s) (η t) p
  rwa [hγ.dist_start hs, hη.dist_start ht] at h

theorem IsGeod.le_dist (hγ : IsGeod p γ a) (hη : IsGeod p η b) {s t : ℝ} (hs : s ∈ Icc 0 a)
    (ht : t ∈ Icc 0 b) : |s - t| ≤ dist (γ s) (η t) := by
  have h := abs_dist_sub_le (γ s) (η t) p
  rwa [dist_comm (γ s) p, dist_comm (η t) p, hγ.dist_start hs, hη.dist_start ht] at h

/-- Comparison cosines are at most `1`. -/
theorem compCos_le_one (hγ : IsGeod p γ a) (hη : IsGeod p η b) {s t : ℝ} (hs : s ∈ Ioc 0 a)
    (ht : t ∈ Ioc 0 b) (hst : s + t ≤ π) : compCos γ η s t ≤ 1 := by
  have hs' : s < π := by linarith [ht.1]
  have ht' : t < π := by linarith [hs.1]
  rw [compCos, div_le_one (mul_pos (sin_pos_of_pos_of_lt_pi hs.1 hs')
    (sin_pos_of_pos_of_lt_pi ht.1 ht'))]
  have h1 := hγ.le_dist hη (Ioc_subset_Icc_self hs) (Ioc_subset_Icc_self ht)
  have h2 := hγ.dist_le hη (Ioc_subset_Icc_self hs) (Ioc_subset_Icc_self ht)
  have h3 : cos (dist (γ s) (η t)) ≤ cos |s - t| :=
    cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (h2.trans hst) h1
  rw [cos_abs, cos_sub] at h3
  linarith

/-- Comparison cosines are at least `-1`. -/
theorem neg_one_le_compCos (hγ : IsGeod p γ a) (hη : IsGeod p η b) {s t : ℝ} (hs : s ∈ Ioc 0 a)
    (ht : t ∈ Ioc 0 b) (hst : s + t ≤ π) : -1 ≤ compCos γ η s t := by
  have hs' : s < π := by linarith [ht.1]
  have ht' : t < π := by linarith [hs.1]
  rw [compCos, le_div_iff₀ (mul_pos (sin_pos_of_pos_of_lt_pi hs.1 hs')
    (sin_pos_of_pos_of_lt_pi ht.1 ht'))]
  have h2 := hγ.dist_le hη (Ioc_subset_Icc_self hs) (Ioc_subset_Icc_self ht)
  have h3 : cos (s + t) ≤ cos (dist (γ s) (η t)) :=
    cos_le_cos_of_nonneg_of_le_pi dist_nonneg hst h2
  rw [cos_add] at h3
  linarith

/-! ### Angles -/

/-- `γ` and `η` make the angle `θ` at `p`, whatever the speeds at which the corner is
approached. -/
def HasAngle (γ η : ℝ → M) (θ : ℝ) : Prop :=
  θ ∈ Icc 0 π ∧ ∀ u > 0, ∀ v > 0,
    Tendsto (fun t => compCos γ η (u * t) (v * t)) (𝓝[>] 0) (𝓝 (cos θ))

theorem HasAngle.symm {θ : ℝ} (h : HasAngle γ η θ) : HasAngle η γ θ :=
  ⟨h.1, fun u hu v hv => (h.2 v hv u hu).congr fun _ => compCos_comm _ _ _ _⟩

theorem eventually_mem_Ioc {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), u * t ∈ Ioc 0 ε := by
  filter_upwards [Ioo_mem_nhdsGT (div_pos hε hu)] with t ht
  exact ⟨mul_pos hu ht.1, by have := (lt_div_iff₀ hu).1 ht.2; linarith⟩

/-- If comparison angles shrink towards the corner, the shortest paths make an angle. -/
theorem exists_hasAngle_of_mono {m : ℝ} (hγ : IsGeod p γ m) (hη : IsGeod p η m) (hm0 : 0 < m)
    (hm1 : m ≤ 1) (h : ∀ s ∈ Ioc 0 m, ∀ t ∈ Ioc 0 m, ∀ u ∈ Ioc 0 s, ∀ v ∈ Ioc 0 t,
      compCos γ η s t ≤ compCos γ η u v) : ∃ θ, HasAngle γ η θ := by
  have hπ := pi_gt_three
  let S : Set ℝ := {q | ∃ s ∈ Ioc 0 m, ∃ t ∈ Ioc 0 m, compCos γ η s t = q}
  have hle : ∀ q ∈ S, q ≤ 1 := by
    rintro q ⟨s, hs, t, ht, rfl⟩
    exact compCos_le_one hγ hη hs ht (by linarith [hs.2, ht.2])
  have hge : ∀ q ∈ S, -1 ≤ q := by
    rintro q ⟨s, hs, t, ht, rfl⟩
    exact neg_one_le_compCos hγ hη hs ht (by linarith [hs.2, ht.2])
  have hbdd : BddAbove S := ⟨1, hle⟩
  have hmem : compCos γ η m m ∈ S := ⟨m, ⟨hm0, le_rfl⟩, m, ⟨hm0, le_rfl⟩, rfl⟩
  have h1 : sSup S ≤ 1 := csSup_le ⟨_, hmem⟩ hle
  have h2 : -1 ≤ sSup S := (hge _ hmem).trans (le_csSup hbdd hmem)
  refine ⟨arccos (sSup S), ⟨arccos_nonneg _, arccos_le_pi _⟩, fun u hu v hv => ?_⟩
  rw [cos_arccos h2 h1]
  refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨q, ⟨s, hs, t, ht, rfl⟩, hq⟩ := exists_lt_of_lt_csSup ⟨_, hmem⟩ hr
    filter_upwards [eventually_mem_Ioc hu hs.1, eventually_mem_Ioc hv ht.1] with x hx hy
    exact hq.trans_le (h s hs t ht _ hx _ hy)
  · filter_upwards [eventually_mem_Ioc hu hm0, eventually_mem_Ioc hv hm0] with x hx hy
    exact (le_csSup hbdd ⟨_, hx, _, hy, rfl⟩).trans_lt hr

/-- In a CAT(1) space shortest paths make an angle. -/
theorem exists_hasAngle (hp : CatOneAt p) (hγ : IsGeod p γ a) (hη : IsGeod p η b) (ha : 0 < a)
    (hb : 0 < b) : ∃ θ, HasAngle γ η θ := by
  have hma : min (min a b) 1 ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hmb : min (min a b) 1 ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hm1 : min (min a b) 1 ≤ 1 := min_le_right _ _
  have hπ := pi_gt_three
  refine exists_hasAngle_of_mono (hγ.mono hma) (hη.mono hmb) (lt_min (lt_min ha hb) one_pos) hm1
    fun s hs t ht => ?_
  have h1 := hγ.mono (hs.2.trans hma)
  have h2 := hη.mono (ht.2.trans hmb)
  have := h1.dist_le h2 ⟨hs.1.le, le_rfl⟩ ⟨ht.1.le, le_rfl⟩
  exact hp.comparison γ η s t h1 h2 (by linarith [hs.2]) (by linarith [ht.2])
    (by linarith [hs.2, ht.2])

/-- The hinge inequality from monotone comparison angles. -/
theorem HasAngle.hinge_of_mono {θ : ℝ} (h : HasAngle γ η θ) (ha : a ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π)
    (hm : ∀ s ∈ Ioc 0 a, ∀ t ∈ Ioc 0 b, compCos γ η a b ≤ compCos γ η s t) :
    cos (dist (γ a) (η b)) ≤ cos a * cos b + sin a * sin b * cos θ := by
  have h1 : compCos γ η a b ≤ cos θ := by
    refine ge_of_tendsto (h.2 a ha.1 b hb.1) ?_
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
    exact hm _ ⟨mul_pos ha.1 ht.1, by nlinarith [ha.1, ht.2]⟩ _
      ⟨mul_pos hb.1 ht.1, by nlinarith [hb.1, ht.2]⟩
  rw [cos_dist_eq ha hb]
  have h2 := mul_pos (sin_pos_of_pos_of_lt_pi ha.1 ha.2) (sin_pos_of_pos_of_lt_pi hb.1 hb.2)
  linarith [mul_le_mul_of_nonneg_left h1 h2.le]

/-- The hinge inequality: the angle at `p` bounds the third side from below. -/
theorem HasAngle.hinge (hp : CatOneAt p) (hγ : IsGeod p γ a) (hη : IsGeod p η b)
    (ha : a ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π) (hper : a + b + dist (γ a) (η b) < 2 * π) {θ : ℝ}
    (h : HasAngle γ η θ) :
    cos (dist (γ a) (η b)) ≤ cos a * cos b + sin a * sin b * cos θ :=
  h.hinge_of_mono ha hb (hp.comparison γ η a b hγ hη ha.2 hb.2 hper)

/-! ### The triangle inequality for angles -/

/-- The chord of an arc. -/
noncomputable def chord (d : ℝ) : ℝ := 2 * sin (d / 2)

theorem chord_sq (d : ℝ) : chord d ^ 2 = 2 - 2 * cos d := by
  have h := cos_two_mul (d / 2)
  rw [mul_div_cancel₀ d two_ne_zero, cos_sq'] at h
  rw [chord]; linarith

theorem chord_nonneg {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ π) : 0 ≤ chord d :=
  mul_nonneg two_pos.le (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

theorem chord_le_add {d e f : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f) (hd : 0 ≤ d) (h : d ≤ e + f)
    (hπ : e + f ≤ π) : chord d ≤ chord e + chord f := by
  have h1 : sin (d / 2) ≤ sin ((e + f) / 2) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
  have h2 : sin ((e + f) / 2) ≤ sin (e / 2) + sin (f / 2) := by
    rw [add_div, sin_add]
    have := mul_le_of_le_one_right (sin_nonneg_of_nonneg_of_le_pi (x := e / 2) (by linarith)
      (by linarith)) (cos_le_one (f / 2))
    have := mul_le_of_le_one_left (sin_nonneg_of_nonneg_of_le_pi (x := f / 2) (by linarith)
      (by linarith)) (cos_le_one (e / 2))
    linarith
  unfold chord; linarith

theorem tendsto_sin_mul_div {u : ℝ} :
    Tendsto (fun t => sin (u * t) / t) (𝓝[>] 0) (𝓝 u) := by
  have h : HasDerivAt (fun t : ℝ => sin (u * t)) u 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul u).sin
    simpa using this
  refine ((hasDerivAt_iff_tendsto_slope.1 h).mono_left
    (nhdsWithin_mono 0 fun _ hx => (mem_Ioi.1 hx).ne')).congr fun t => ?_
  rw [slope_def_field]; simp

/-- `(1 - cos (u t)) / t² → u² / 2`. -/
theorem tendsto_one_sub_cos_div {u : ℝ} :
    Tendsto (fun t => (1 - cos (u * t)) / t ^ 2) (𝓝[>] 0) (𝓝 (u ^ 2 / 2)) := by
  have h := ((tendsto_sin_mul_div (u := u / 2)).pow 2).const_mul 2
  refine (h.congr fun t => ?_).trans (by rw [show 2 * (u / 2) ^ 2 = u ^ 2 / 2 by ring])
  have h1 := chord_sq (u * t)
  rw [chord, show u * t / 2 = u / 2 * t by ring] at h1
  rw [div_pow, ← mul_div_assoc]
  congr 1; linarith

/-- Near the corner, distances behave as in the Euclidean plane. -/
theorem HasAngle.tendsto_chord {θ : ℝ} (h : HasAngle γ η θ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun t => chord (dist (γ (u * t)) (η (v * t))) ^ 2 / t ^ 2) (𝓝[>] 0)
      (𝓝 (u ^ 2 + v ^ 2 - 2 * u * v * cos θ)) := by
  have hcos : Tendsto (fun t => cos (v * t)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun t : ℝ => cos (v * t)) (𝓝 0) (𝓝 (cos (v * 0))) :=
      (by fun_prop : Continuous fun t : ℝ => cos (v * t)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have h1 := (((tendsto_one_sub_cos_div (u := u)).mul hcos).add
    (tendsto_one_sub_cos_div (u := v))).const_mul 2
  have h2 := ((tendsto_sin_mul_div (u := u)).mul (tendsto_sin_mul_div (u := v))).mul
    (h.2 u hu v hv)
  have h3 := h1.sub (h2.const_mul 2)
  rw [show 2 * (u ^ 2 / 2 * 1 + v ^ 2 / 2) - 2 * (u * v * cos θ) =
    u ^ 2 + v ^ 2 - 2 * u * v * cos θ by ring] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_mem_Ioc hu one_pos, eventually_mem_Ioc hv one_pos,
    self_mem_nhdsWithin] with t hs ht ht0
  have hπ := pi_gt_three
  have ht0' : t ≠ 0 := (mem_Ioi.1 ht0).ne'
  rw [chord_sq, cos_dist_eq (γ := γ) (η := η) ⟨hs.1, by linarith [hs.2]⟩
    ⟨ht.1, by linarith [ht.2]⟩]
  field_simp
  ring

theorem HasAngle.tendsto_chord' {θ : ℝ} (h : HasAngle γ η θ) (hγ : IsGeod p γ a)
    (hη : IsGeod p η b) (ha : 0 < a) (hb : 0 < b) {u v L : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hL : 0 ≤ L) (hL' : L ^ 2 = u ^ 2 + v ^ 2 - 2 * u * v * cos θ) :
    Tendsto (fun t => chord (dist (γ (u * t)) (η (v * t))) / t) (𝓝[>] 0) (𝓝 L) := by
  have h1 := (continuous_sqrt.tendsto _).comp (h.tendsto_chord hu hv)
  rw [← hL', sqrt_sq hL] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_mem_Ioc hu (lt_min ha one_pos),
    eventually_mem_Ioc hv (lt_min hb one_pos), self_mem_nhdsWithin] with t hs ht ht0
  have hd := hγ.dist_le hη ⟨hs.1.le, hs.2.trans (min_le_left _ _)⟩
    ⟨ht.1.le, ht.2.trans (min_le_left _ _)⟩
  have h2 := hs.2.trans (min_le_right _ _)
  have h3 := ht.2.trans (min_le_right _ _)
  rw [Function.comp_apply, ← div_pow, sqrt_sq]
  exact div_nonneg (chord_nonneg dist_nonneg (by linarith [pi_gt_three])) (mem_Ioi.1 ht0).le

theorem law_of_cosines_left {S C s k : ℝ} (hk : k ≠ 0) (h1 : S ^ 2 + C ^ 2 = 1)
    (h2 : s ^ 2 + k ^ 2 = 1) :
    ((S * k + C * s) / k) ^ 2 = 1 ^ 2 + (C / k) ^ 2 - 2 * 1 * (C / k) * (C * k - S * s) := by
  field_simp
  linear_combination k ^ 2 * h1 + C ^ 2 * h2

theorem law_of_cosines_right {S C s k : ℝ} (hk : k ≠ 0) (h1 : S ^ 2 + C ^ 2 = 1)
    (h2 : s ^ 2 + k ^ 2 = 1) :
    ((S * k - C * s) / k) ^ 2 = (C / k) ^ 2 + 1 ^ 2 - 2 * (C / k) * 1 * (C * k + S * s) := by
  field_simp
  linear_combination k ^ 2 * h1 + C ^ 2 * h2

/-- **Angles satisfy the triangle inequality.** -/
theorem HasAngle.triangle {α β δ : ℝ} (h13 : HasAngle γ ζ α) (h12 : HasAngle γ η β)
    (h23 : HasAngle η ζ δ) (hγ : IsGeod p γ a) (hη : IsGeod p η b) (hζ : IsGeod p ζ c)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : α ≤ β + δ := by
  rcases le_or_gt π (β + δ) with hbig | hsmall
  · exact h13.1.2.trans hbig
  have hβ := h12.1
  have hδ := h23.1
  have hα := h13.1
  -- the point where the chord meets the middle ray
  have hcσ : 0 < cos ((β + δ) / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hβ.1, hδ.1], by linarith⟩
  have hcτ : 0 < cos ((β - δ) / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, hδ.1], by linarith [hβ.1, hδ.1]⟩
  set r := cos ((β + δ) / 2) / cos ((β - δ) / 2) with hr
  have hr0 : 0 < r := div_pos hcσ hcτ
  have e1 : β = (β + δ) / 2 + (β - δ) / 2 := by ring
  have e2 : δ = (β + δ) / 2 - (β - δ) / 2 := by ring
  have s1 := sin_sq_add_cos_sq ((β + δ) / 2)
  have s2 := sin_sq_add_cos_sq ((β - δ) / 2)
  have l13 := h13.tendsto_chord' hγ hζ ha hc one_pos one_pos (L := chord α)
    (chord_nonneg hα.1 hα.2) (by rw [chord_sq]; ring)
  have l12 := h12.tendsto_chord' hγ hη ha hb one_pos hr0 (L := sin β / cos ((β - δ) / 2))
    (div_nonneg (sin_nonneg_of_nonneg_of_le_pi hβ.1 hβ.2) hcτ.le) (by
      have h1 : sin β = sin ((β + δ) / 2) * cos ((β - δ) / 2) +
        cos ((β + δ) / 2) * sin ((β - δ) / 2) := by rw [← sin_add, ← e1]
      have h2 : cos β = cos ((β + δ) / 2) * cos ((β - δ) / 2) -
        sin ((β + δ) / 2) * sin ((β - δ) / 2) := by rw [← cos_add, ← e1]
      rw [h1, h2, hr]
      exact law_of_cosines_left hcτ.ne' s1 s2)
  have l23 := h23.tendsto_chord' hη hζ hb hc hr0 one_pos (L := sin δ / cos ((β - δ) / 2))
    (div_nonneg (sin_nonneg_of_nonneg_of_le_pi hδ.1 hδ.2) hcτ.le) (by
      have h1 : sin δ = sin ((β + δ) / 2) * cos ((β - δ) / 2) -
        cos ((β + δ) / 2) * sin ((β - δ) / 2) := by rw [← sin_sub, ← e2]
      have h2 : cos δ = cos ((β + δ) / 2) * cos ((β - δ) / 2) +
        sin ((β + δ) / 2) * sin ((β - δ) / 2) := by rw [← cos_sub, ← e2]
      rw [h1, h2, hr]
      exact law_of_cosines_right hcτ.ne' s1 s2)
  have hsum : sin β / cos ((β - δ) / 2) + sin δ / cos ((β - δ) / 2) = chord (β + δ) := by
    rw [← add_div, chord, div_eq_iff hcτ.ne', sin_add_sin]
  have hle : chord α ≤ chord (β + δ) := by
    rw [← hsum]
    refine le_of_tendsto_of_tendsto l13 (l12.add l23) ?_
    filter_upwards [eventually_mem_Ioc one_pos (lt_min (lt_min ha hc) (half_pos one_pos)),
      eventually_mem_Ioc hr0 (lt_min hb (half_pos one_pos)), self_mem_nhdsWithin] with t h1 h2 ht0
    have h1a := h1.2.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h1c := h1.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h1h := h1.2.trans (min_le_right _ _)
    have h2b := h2.2.trans (min_le_left _ _)
    have h2h := h2.2.trans (min_le_right _ _)
    have d1 := hγ.dist_le hη ⟨h1.1.le, h1a⟩ ⟨h2.1.le, h2b⟩
    have d2 := hη.dist_le hζ ⟨h2.1.le, h2b⟩ ⟨h1.1.le, h1c⟩
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (mem_Ioi.1 ht0).le
    exact chord_le_add dist_nonneg dist_nonneg dist_nonneg (dist_triangle _ _ _)
      (by linarith [pi_gt_three])
  by_contra hlt
  push Not at hlt
  have : sin ((β + δ) / 2) < sin (α / 2) :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos, hβ.1, hδ.1]) (by linarith [hα.2])
      (by linarith)
  unfold chord at hle
  linarith

/-! ### The map to the sphere -/

theorem hasAngle_self (hγ : IsGeod p γ a) (ha : 0 < a) : HasAngle γ γ 0 := by
  refine ⟨⟨le_rfl, pi_pos.le⟩, fun u hu v hv => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_mem_Ioc hu (lt_min ha one_pos),
    eventually_mem_Ioc hv (lt_min ha one_pos)] with t hs ht
  have hπ := pi_gt_three
  have h1 := (sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2.trans (min_le_right _ _)])).ne'
  have h2 := (sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2.trans (min_le_right _ _)])).ne'
  rw [compCos, hγ.dist_eq _ ⟨hs.1.le, hs.2.trans (min_le_left _ _)⟩ _
    ⟨ht.1.le, ht.2.trans (min_le_left _ _)⟩, cos_abs, cos_sub, cos_zero,
    eq_div_iff (mul_ne_zero h1 h2)]
  ring

/-- Two halves of one shortest path make the angle `π`. -/
theorem hasAngle_opposite (ha : 0 < a) (h : ∀ s ∈ Ioc 0 a, ∀ t ∈ Ioc 0 a,
    dist (γ s) (η t) = s + t) : HasAngle γ η π := by
  refine ⟨⟨pi_pos.le, le_rfl⟩, fun u hu v hv => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_mem_Ioc hu (lt_min ha one_pos),
    eventually_mem_Ioc hv (lt_min ha one_pos)] with t hs ht
  have hπ := pi_gt_three
  have h1 := (sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2.trans (min_le_right _ _)])).ne'
  have h2 := (sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2.trans (min_le_right _ _)])).ne'
  rw [compCos, h _ ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ _ ⟨ht.1, ht.2.trans (min_le_left _ _)⟩,
    cos_add, cos_pi, eq_div_iff (mul_ne_zero h1 h2)]
  ring

/-- Shortest paths from `p` of length below `π` are unique. -/
theorem geod_unique (hp : CatOneAt p) (hγ : IsGeod p γ a) (hη : IsGeod p η a) (ha : a < π)
    (h : γ a = η a) {s : ℝ} (hs : s ∈ Ioc 0 a) : γ s = η s := by
  have ha0 : 0 < a := hs.1.trans_le hs.2
  have h1 := hp.comparison γ η a a hγ hη ha ha (by rw [h, dist_self]; linarith) s hs s hs
  have hsπ : s ∈ Ioo 0 π := ⟨hs.1, hs.2.trans_lt ha⟩
  have hsa := sin_pos_of_pos_of_lt_pi ha0 ha
  have hss := sin_pos_of_pos_of_lt_pi hsπ.1 hsπ.2
  have h2 : compCos γ η a a = 1 := by
    rw [compCos, h, dist_self, cos_zero, div_eq_one_iff_eq (mul_pos hsa hsa).ne']
    linarith [sin_sq_add_cos_sq a]
  rw [h2] at h1
  have h3 := cos_dist_eq (γ := γ) (η := η) hsπ hsπ
  have h4 : 1 ≤ cos (dist (γ s) (η s)) := by
    rw [h3]; nlinarith [sin_sq_add_cos_sq s, mul_pos hss hss]
  have h5 : dist (γ s) (η s) ≤ |s - s| + dist (γ s) (η s) := by simp
  have h6 : cos (dist (γ s) (η s)) = 1 := le_antisymm (cos_le_one _) h4
  have h7 : dist (γ s) (η s) ≤ s + s :=
    hγ.dist_le hη ⟨hs.1.le, hs.2⟩ ⟨hs.1.le, hs.2⟩
  have h8 := (cos_eq_one_iff_of_lt_of_lt (by linarith [dist_nonneg (x := γ s) (y := η s), pi_pos])
    (by linarith [hsπ.2])).1 h6
  exact dist_eq_zero.1 h8

/-- Point of the unit sphere at distance `a` from the pole `(1, 0, 0)` in the direction `θ`. -/
noncomputable def polar (a θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos a, sin a * cos θ, sin a * sin θ]

theorem norm_polar (a θ : ℝ) : ‖polar a θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, sqrt_eq_one, Fin.sum_univ_three]
  simp only [polar, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    norm_eq_abs, sq_abs]
  linear_combination sin_sq_add_cos_sq a + sin a ^ 2 * sin_sq_add_cos_sq θ

theorem dist_polar_sq (a b θ φ : ℝ) : dist (polar a θ) (polar b φ) ^ 2 =
    2 - 2 * (cos a * cos b + sin a * sin b * cos (θ - φ)) := by
  rw [EuclideanSpace.dist_eq, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp only [polar, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.dist_eq, sq_abs, cos_sub]
  linear_combination sin_sq_add_cos_sq a + sin_sq_add_cos_sq b +
    sin a ^ 2 * sin_sq_add_cos_sq θ + sin b ^ 2 * sin_sq_add_cos_sq φ

theorem dist_polar_le {a b θ φ d : ℝ} (hd : 0 ≤ d)
    (h : cos d ≤ cos a * cos b + sin a * sin b * cos (θ - φ)) :
    dist (polar a θ) (polar b φ) ≤ d := by
  refine le_of_sq_le_sq ?_ hd
  rw [dist_polar_sq]
  linarith [one_sub_sq_div_two_le_cos (x := d)]

/-- Distance to the south pole. -/
theorem dist_polar_south {a θ : ℝ} (ha : a ≤ π) (φ : ℝ) :
    dist (polar a θ) (polar π φ) ≤ π - a := by
  refine dist_polar_le (by linarith) ?_
  rw [cos_pi_sub, cos_pi, sin_pi]
  linarith

/-- Distance to the north pole. -/
theorem dist_polar_north {b φ : ℝ} (hb : 0 ≤ b) (θ : ℝ) : dist (polar 0 θ) (polar b φ) ≤ b := by
  refine dist_polar_le hb ?_
  rw [cos_zero, sin_zero]
  linarith

/-- If directions satisfy the hinge inequality, the logarithm at `p` followed by the exponential
map of the sphere is `1`-Lipschitz. -/
theorem lipschitz_logMap {θ : M → ℝ}
    (h : ∀ x y, 0 < dist p x → dist p x < π → 0 < dist p y → dist p y < π →
      dist p x + dist p y + dist x y < 2 * π → cos (dist x y) ≤
        cos (dist p x) * cos (dist p y) + sin (dist p x) * sin (dist p y) * cos (θ x - θ y)) :
    LipschitzWith 1 fun x => polar (min (dist p x) π) (θ x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  have t1 : |dist p x - dist p y| ≤ dist x y := by
    rw [dist_comm p x, dist_comm p y]; exact abs_dist_sub_le x y p
  rw [abs_le] at t1
  have south : π - min (dist p x) π + (π - min (dist p y) π) ≤ dist x y →
      dist (polar (min (dist p x) π) (θ x)) (polar (min (dist p y) π) (θ y)) ≤ dist x y := by
    intro hle
    have h1 := dist_polar_south (θ := θ x) (min_le_right (dist p x) π) 0
    have h2 := dist_polar_south (θ := θ y) (min_le_right (dist p y) π) 0
    have h3 := dist_triangle_right (polar (min (dist p x) π) (θ x))
      (polar (min (dist p y) π) (θ y)) (polar π 0)
    linarith
  rcases le_or_gt π (dist p x) with hx | hx
  · refine south ?_
    rw [min_eq_right hx]
    rcases le_total π (dist p y) with hy | hy
    · rw [min_eq_right hy]; linarith [dist_nonneg (x := x) (y := y)]
    · rw [min_eq_left hy]; linarith
  rcases le_or_gt π (dist p y) with hy | hy
  · refine south ?_
    rw [min_eq_right hy, min_eq_left hx.le]; linarith
  rcases le_or_gt (2 * π) (dist p x + dist p y + dist x y) with hper | hper
  · refine south ?_
    rw [min_eq_left hx.le, min_eq_left hy.le]; linarith
  rw [min_eq_left hx.le, min_eq_left hy.le]
  rcases (dist_nonneg (x := p) (y := x)).eq_or_lt with hx0 | hx0
  · have := dist_polar_north (φ := θ y) (dist_nonneg (x := p) (y := y)) (θ x)
    rw [← hx0]; rw [← hx0] at t1; linarith
  rcases (dist_nonneg (x := p) (y := y)).eq_or_lt with hy0 | hy0
  · have := dist_polar_north (φ := θ x) (dist_nonneg (x := p) (y := x)) (θ y)
    rw [← hy0, dist_comm]; rw [← hy0] at t1; linarith
  exact dist_polar_le dist_nonneg (h x y hx0 hx hy0 hy hper)

/-! ### Fillings -/

/-- Paths that agree near `p` make the same angle with `γ`. -/
theorem HasAngle.unique {θ φ : ℝ} (h1 : HasAngle γ η θ) (h2 : HasAngle γ ζ φ) (ha : 0 < a)
    (h : ∀ s ∈ Ioc 0 a, η s = ζ s) : θ = φ := by
  refine injOn_cos h1.1 h2.1 (tendsto_nhds_unique (h1.2 1 one_pos 1 one_pos) ?_)
  refine (h2.2 1 one_pos 1 one_pos).congr' ?_
  filter_upwards [eventually_mem_Ioc one_pos ha] with t ht
  rw [compCos, compCos, h _ ht]

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

theorem dist_rim (F : IsometricFilling M) {s t : ℝ} (h : |s - t| ≤ π) :
    dist (F.ι (s : Circle2Pi)) (F.ι (t : Circle2Pi)) = |s - t| := by
  rw [F.isometry_ι.dist_eq, PolyhedralCap.dist_coe h]

theorem isGeod_rim (F : IsometricFilling M) :
    IsGeod (F.ι ((0 : ℝ) : Circle2Pi)) (fun t : ℝ => F.ι (t : Circle2Pi)) π := by
  refine ⟨rfl, fun s hs t ht => dist_rim F ?_⟩
  rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

theorem isGeod_rim_neg (F : IsometricFilling M) :
    IsGeod (F.ι ((0 : ℝ) : Circle2Pi)) (fun t : ℝ => F.ι ((-t : ℝ) : Circle2Pi)) π := by
  refine ⟨by simp, fun s hs t ht => ?_⟩
  have h : |-s - -t| = |s - t| := by rw [← abs_neg]; congr 1; ring
  rw [dist_rim F, h]
  rw [h, abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

/-- **Every CAT(1) filling has at least the area of the hemisphere**, in every genus. The CAT(1)
condition is only needed for triangles with a corner at one rim point. `μH[2]` is Mathlib's
unnormalized Hausdorff measure, for which the hemisphere has measure `8` (area `2 π`). -/
theorem eight_le_muH_of_catOne (F : IsometricFilling M)
    (hp : CatOneAt (F.ι ((0 : ℝ) : Circle2Pi))) : (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  set p := F.ι ((0 : ℝ) : Circle2Pi) with hpdef
  set c : ℝ → M := fun t => F.ι (t : Circle2Pi) with hc
  have hcg : IsGeod p c π := isGeod_rim F
  have hng := isGeod_rim_neg F
  have hπ := pi_pos
  -- directions
  have hex : ∀ x, ∃ θ : ℝ, 0 < dist p x → dist p x < π →
      ∃ γ, IsGeod p γ (dist p x) ∧ γ (dist p x) = x ∧ HasAngle c γ θ := by
    intro x
    by_cases hx : 0 < dist p x ∧ dist p x < π
    · obtain ⟨γ, h1, h2⟩ := hp.exists_geod x hx.2
      obtain ⟨θ, h3⟩ := exists_hasAngle hp hcg h1 hπ hx.1
      exact ⟨θ, fun _ _ => ⟨γ, h1, h2, h3⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hx⟩
  choose θ hθ using hex
  have hL := lipschitz_logMap (p := p) (θ := θ) (by
    intro x y hx0 hx hy0 hy hper
    obtain ⟨γ, h1, h2, h3⟩ := hθ x hx0 hx
    obtain ⟨η, g1, g2, g3⟩ := hθ y hy0 hy
    obtain ⟨φ, hφ⟩ := exists_hasAngle hp h1 g1 hx0 hy0
    have k1 := h3.triangle g3 hφ.symm hcg g1 h1 hπ hy0 hx0
    have k2 := g3.triangle h3 hφ hcg h1 g1 hπ hx0 hy0
    have k3 : cos φ ≤ cos (θ x - θ y) := by
      rw [← cos_abs (θ x - θ y)]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hφ.1.2
        (abs_le.2 ⟨by linarith, by linarith⟩)
    have k4 := hφ.hinge hp h1 g1 ⟨hx0, hx⟩ ⟨hy0, hy⟩ (by rwa [h2, g2])
    rw [h2, g2] at k4
    have k5 := mul_pos (sin_pos_of_pos_of_lt_pi hx0 hx) (sin_pos_of_pos_of_lt_pi hy0 hy)
    linarith [mul_le_mul_of_nonneg_left k3 k5.le])
  -- the rim goes to a great circle
  have hrim : ∀ t ∈ Ioc (-π) π, polar (min (dist p (c t)) π) (θ (c t)) =
      polar t 0 := by
    intro t ht
    have hd : dist p (c t) = |t| := by
      have h1 : |0 - t| = |t| := by rw [zero_sub, abs_neg]
      rw [hpdef, hc, dist_rim F, h1]
      rw [h1]; exact abs_le.2 ⟨ht.1.le, ht.2⟩
    rw [hd, min_eq_left (abs_le.2 ⟨ht.1.le, ht.2⟩)]
    rcases lt_trichotomy t 0 with h0 | rfl | h0
    · have ha : |t| = -t := abs_of_neg h0
      obtain ⟨γ, h1, h2, h3⟩ := hθ (c t) (by rw [hd, ha]; linarith)
        (by rw [hd, ha]; linarith [ht.1])
      rw [hd, ha] at h1 h2
      have hopp : HasAngle c (fun t : ℝ => F.ι ((-t : ℝ) : Circle2Pi)) π := by
        refine hasAngle_opposite (a := 1) one_pos fun s hs u hu => ?_
        have e : |s - -u| = s + u := by
          rw [sub_neg_eq_add, abs_of_pos (by linarith [hs.1, hu.1])]
        rw [hc, dist_rim F, e]
        rw [e]; linarith [hs.2, hu.2, pi_gt_three]
      have hθt : θ (c t) = π := by
        refine h3.unique hopp (a := -t) (by linarith) fun s hs => ?_
        exact geod_unique hp h1 (hng.mono (by linarith [ht.1])) (by linarith [ht.1])
          (by rw [h2]; simp [hc]) hs
      rw [hθt, ha]
      simp [polar]
    · simp [polar]
    · have ha : |t| = t := abs_of_pos h0
      rcases ht.2.eq_or_lt with rfl | hlt
      · simp [polar, ha]
      obtain ⟨γ, h1, h2, h3⟩ := hθ (c t) (by rw [hd, ha]; exact h0) (by rw [hd, ha]; exact hlt)
      rw [hd, ha] at h1 h2
      have hθt : θ (c t) = 0 := by
        refine h3.unique (hasAngle_self hcg hπ) (a := t) h0 fun s hs => ?_
        exact geod_unique hp h1 (hcg.mono hlt.le) hlt h2 hs
      rw [hθt, ha]
  refine SphericalFilling.eight_le_muH_of_sphere_map F (e₁ := polar 0 0) (e₂ := polar (π / 2) 0)
    (norm_polar _ _) (norm_polar _ _) ?_ hL (fun x => norm_polar _ _) fun t => ?_
  · simp [polar, PiLp.inner_apply, Fin.sum_univ_three]
  · -- reduce `t` modulo `2 π`
    set s := toIocMod Real.two_pi_pos (-π) t with hs
    have hsm : s ∈ Ioc (-π) π := by
      have := toIocMod_mem_Ioc Real.two_pi_pos (-π) t
      rwa [show -π + 2 * π = π by ring] at this
    have hts : t = s + toIocDiv Real.two_pi_pos (-π) t * (2 * π) := by
      have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-π) t
      rw [zsmul_eq_mul] at this; exact this.symm
    have hcoe : (t : Circle2Pi) = (s : Circle2Pi) := by
      rw [hts, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
        smul_zero, add_zero]
    have hcos : cos t = cos s := by rw [hts, cos_add_int_mul_two_pi]
    have hsin : sin t = sin s := by rw [hts, sin_add_int_mul_two_pi]
    have h1 := hrim s hsm
    rw [hcoe, hcos, hsin]
    refine h1.trans ?_
    ext i
    fin_cases i <;> simp [polar]

end GromovFillingArea.CatOneFilling
