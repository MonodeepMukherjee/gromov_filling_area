/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.ConformalHemisphereFilling

/-!
# The conformal–Hausdorff bridge: `8 ≤ μH[2]` for conformally round hemispheres

`ConformalHemisphereFilling` proves `8 ≤ μH[2]` for a metric space that is *assumed* to be
conformally parametrized by the closed disk. This module constructs the metric space.

Let `λ` be continuous on `ℂ` and positive on the closed unit disk `D̄`, the stereographic model of
the closed round hemisphere (the round metric is `λ = 2 / (1 + |w|²)`; every metric conformal to
it, `ρ² g_round`, is `λ² |dw|²` with `λ = 2ρ / (1 + |w|²)`). The **conformal length metric** is

`d_λ(a, b) = inf Σᵢ (∫₀¹ λ(cᵢ + t (cᵢ₊₁ - cᵢ)) dt) · |cᵢ₊₁ - cᵢ|`,

the infimum over polygons `a = c₀, c₁, …, cₖ₊₁ = b` with vertices in `D̄` (`cdist`). For
continuous `λ` this is the Riemannian distance of `λ² |dw|²`, since polygons approximate every
rectifiable path; only the polygonal definition is used here. `ConformalDisk ρ` is `D̄` with
`d_λ`.

## Main results

* `segLen_symm`, `polyLen_append`, `polyLen_reverse`: lengths of segments and polygons.
* `ConformalDisk.instMetricSpace`: `d_λ` is a metric. Concatenation gives the triangle
  inequality, reversal gives symmetry, and `d_λ(a, b) ≥ (min λ) |a - b|` separates points.
* `mul_norm_le_cdist`, `cdist_le_mul_norm`: global bi-Lipschitz comparison with `ℂ`.
* `cdist_conformal`: **local conformality**. Near `z ∈ 𝔻`,
  `|d_λ(w₁, w₂) - λ(z) |w₁ - w₂|| ≤ ε |w₁ - w₂|`. The upper half is the straight segment. For
  the lower half, a polygon inside a ball where `λ ≥ λ(z) - ε` is long by the triangle
  inequality; a polygon leaving the ball has Euclidean length `≥ 2 (R - δ)`, and `λ ≥ min λ`.
* `ConformalDisk.instCompactSpace`: `ConformalDisk ρ` is compact (a Lipschitz image of `D̄`).
* `four_div_pi_mul_lintegral_le_muH`: `(4/π) ∫_𝔻 λ² ≤ μH[2] (ConformalDisk ρ)`, the lower half
  of the area formula, through `ConformalAreaFormula.area_lower_bound` (which rests on the
  planar isodiametric inequality `IsodiametricPlane.volume_le_pi_div_four_mul_ediam_sq`).
* `eight_le_muH_of_conformal_antipodal`: for any metric space conformally parametrized by `D̄`
  in which antipodal boundary points are at distance `≥ π`, `8 ≤ μH[2]`. This weakens the
  hypothesis `F : IsometricFilling M` of `eight_le_muH_of_conformal_hemisphere` to the only
  consequence that its proof uses.
* `conformalHausdorffBridge`: **`8 ≤ μH[2] (univ : Set (ConformalDisk ρ))` whenever antipodal
  boundary points are at `d_λ`-distance `≥ π`**, i.e. Gromov's bound `Area ≥ 2π` for every
  conformally round closed hemisphere satisfying the boundary condition.
* `flatFactor_eight_le`: non-vacuity. The flat disk of radius `π/2` (`λ ≡ π/2`) satisfies the
  hypothesis; its true value is `μH[2] = π² ≈ 9.87`.
-/

open MeasureTheory Set Real Filter Metric Topology
open scoped ENNReal NNReal

@[expose] public section

noncomputable section

namespace ConformalHausdorffBridge

open PuCrofton StereographicPu ConformalHemisphereFilling

/-! ### Segments -/

/-- The `λ`-length `(∫₀¹ λ(a + t (b - a)) dt) · |b - a|` of the segment `[a, b]`. -/
def segLen (lam : ℂ → ℝ) (a b : ℂ) : ℝ :=
  (∫ t in (0 : ℝ)..1, lam (a + t • (b - a))) * ‖b - a‖

theorem continuous_seg {lam : ℂ → ℝ} (hc : Continuous lam) (a b : ℂ) :
    Continuous fun t : ℝ => lam (a + t • (b - a)) :=
  hc.comp (continuous_const.add (continuous_id.smul continuous_const))

/-- Reversing a segment does not change its `λ`-length. -/
theorem segLen_symm (lam : ℂ → ℝ) (a b : ℂ) : segLen lam a b = segLen lam b a := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => lam (b + t • (a - b))) (a := 0) (b := 1) (1 : ℝ)
  simp only [sub_zero, sub_self] at h
  have hint : ∫ t in (0 : ℝ)..1, lam (a + t • (b - a)) =
      ∫ t in (0 : ℝ)..1, lam (b + t • (a - b)) := by
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    show lam (a + t • (b - a)) = lam (b + (1 - t) • (a - b))
    congr 1
    simp only [sub_smul, one_smul, smul_sub]
    abel
  rw [segLen, segLen, hint, norm_sub_rev]

theorem segLen_self (lam : ℂ → ℝ) (a : ℂ) : segLen lam a a = 0 := by
  simp [segLen]

/-- With `λ ≡ 1` a segment has its Euclidean length. -/
theorem segLen_one (a b : ℂ) : segLen (fun _ => 1) a b = ‖b - a‖ := by
  simp [segLen]

theorem segLen_le {lam : ℂ → ℝ} (hc : Continuous lam) {a b : ℂ} {k : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, lam (a + t • (b - a)) ≤ k) : segLen lam a b ≤ k * ‖b - a‖ := by
  have hint : ∫ t in (0 : ℝ)..1, lam (a + t • (b - a)) ≤ ∫ _ in (0 : ℝ)..1, k :=
    intervalIntegral.integral_mono_on zero_le_one ((continuous_seg hc a b).intervalIntegrable _ _)
      intervalIntegrable_const h
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hint
  exact mul_le_mul_of_nonneg_right hint (norm_nonneg _)

theorem le_segLen {lam : ℂ → ℝ} (hc : Continuous lam) {a b : ℂ} {k : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, k ≤ lam (a + t • (b - a))) : k * ‖b - a‖ ≤ segLen lam a b := by
  have hint : ∫ _ in (0 : ℝ)..1, k ≤ ∫ t in (0 : ℝ)..1, lam (a + t • (b - a)) :=
    intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      ((continuous_seg hc a b).intervalIntegrable _ _) h
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hint
  exact mul_le_mul_of_nonneg_right hint (norm_nonneg _)

/-! ### Polygons -/

/-- The `λ`-length of the polygon `a → c₁ → ⋯ → cₖ → b` with interior vertices `[c₁, …, cₖ]`. -/
def polyLen (lam : ℂ → ℝ) : ℂ → List ℂ → ℂ → ℝ
  | a, [], b => segLen lam a b
  | a, c :: l, b => segLen lam a c + polyLen lam c l b

@[simp]
theorem polyLen_nil (lam : ℂ → ℝ) (a b : ℂ) : polyLen lam a [] b = segLen lam a b := rfl

@[simp]
theorem polyLen_cons (lam : ℂ → ℝ) (a c : ℂ) (l : List ℂ) (b : ℂ) :
    polyLen lam a (c :: l) b = segLen lam a c + polyLen lam c l b := rfl

/-- Concatenating polygons at a vertex adds their lengths. -/
theorem polyLen_append (lam : ℂ → ℝ) (l₁ : List ℂ) : ∀ (a c : ℂ) (l₂ : List ℂ) (b : ℂ),
    polyLen lam a (l₁ ++ c :: l₂) b = polyLen lam a l₁ c + polyLen lam c l₂ b := by
  induction l₁ with
  | nil => intro a c l₂ b; simp
  | cons d l₁ ih => intro a c l₂ b; simp [ih, add_assoc]

/-- Traversing a polygon backwards does not change its length. -/
theorem polyLen_reverse (lam : ℂ → ℝ) (l : List ℂ) :
    ∀ a b : ℂ, polyLen lam b l.reverse a = polyLen lam a l b := by
  induction l with
  | nil =>
    intro a b
    simp only [List.reverse_nil, polyLen_nil]
    exact segLen_symm lam b a
  | cons c l ih =>
    intro a b
    rw [List.reverse_cons, polyLen_append, ih, polyLen_nil, polyLen_cons, segLen_symm lam c a,
      add_comm]

/-- A polygon is at least as long as the straight segment between its ends. -/
theorem norm_sub_le_polyLen_one (l : List ℂ) :
    ∀ a b : ℂ, ‖b - a‖ ≤ polyLen (fun _ => 1) a l b := by
  induction l with
  | nil => intro a b; simp [segLen_one]
  | cons c l ih =>
    intro a b
    rw [polyLen_cons, segLen_one]
    linarith [norm_sub_le_norm_sub_add_norm_sub b c a, ih c b]

/-- If `k ≤ λ` on a convex set containing a polygon, its `λ`-length is at least `k` times its
Euclidean length. -/
theorem mul_polyLen_one_le {lam : ℂ → ℝ} (hc : Continuous lam) {S : Set ℂ} (hS : Convex ℝ S)
    {k : ℝ} (hk : ∀ w ∈ S, k ≤ lam w) (l : List ℂ) :
    ∀ a b : ℂ, a ∈ S → b ∈ S → (∀ c ∈ l, c ∈ S) →
      k * polyLen (fun _ => 1) a l b ≤ polyLen lam a l b := by
  induction l with
  | nil =>
    intro a b ha hb _
    rw [polyLen_nil, polyLen_nil, segLen_one]
    exact le_segLen hc fun t ht => hk _ (hS.add_smul_sub_mem ha hb ht)
  | cons c l ih =>
    intro a b ha hb hl
    have hcS : c ∈ S := hl c (by simp)
    have hl' : ∀ d ∈ l, d ∈ S := fun d hd => hl d (by simp [hd])
    rw [polyLen_cons, polyLen_cons, segLen_one, mul_add]
    exact add_le_add (le_segLen hc fun t ht => hk _ (hS.add_smul_sub_mem ha hcS ht))
      (ih c b hcS hb hl')

/-! ### Conformal factors and the length metric -/

/-- A continuous conformal factor `λ`, positive on the closed unit disk. -/
structure ConformalFactor where
  /-- The factor `λ` of the metric `λ² |dw|²`. -/
  toFun : ℂ → ℝ
  continuous : Continuous toFun
  pos : ∀ w ∈ closedBall (0 : ℂ) 1, 0 < toFun w

namespace ConformalFactor

variable (ρ : ConformalFactor)

/-- `λ` has a positive minimum on the closed disk. -/
theorem exists_lower : ∃ m > 0, ∀ w ∈ closedBall (0 : ℂ) 1, m ≤ ρ.toFun w := by
  obtain ⟨z, hz, hmin⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    (nonempty_closedBall.2 zero_le_one) ρ.continuous.continuousOn
  exact ⟨ρ.toFun z, ρ.pos z hz, fun w hw => isMinOn_iff.1 hmin w hw⟩

/-- `λ` is bounded on the closed disk. -/
theorem exists_upper : ∃ K : ℝ≥0, ∀ w ∈ closedBall (0 : ℂ) 1, ρ.toFun w ≤ K := by
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    (nonempty_closedBall.2 zero_le_one) ρ.continuous.continuousOn
  exact ⟨⟨ρ.toFun z, (ρ.pos z hz).le⟩, fun w hw => isMaxOn_iff.1 hmax w hw⟩

end ConformalFactor

/-- Vertex lists of polygons in the closed unit disk. -/
abbrev Adm : Type := {l : List ℂ // ∀ c ∈ l, c ∈ closedBall (0 : ℂ) 1}

instance : Nonempty Adm := ⟨⟨[], by simp⟩⟩

/-- The **conformal length distance** `d_λ(a, b)`: the infimum of the `λ`-lengths of polygons
from `a` to `b` in the closed unit disk. -/
def cdist (ρ : ConformalFactor) (a b : ℂ) : ℝ := ⨅ l : Adm, polyLen ρ.toFun a l.1 b

variable (ρ : ConformalFactor)

theorem polyLen_nonneg {a b : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1)
    (hb : b ∈ closedBall (0 : ℂ) 1) (l : Adm) : 0 ≤ polyLen ρ.toFun a l.1 b := by
  have h := mul_polyLen_one_le ρ.continuous (convex_closedBall (0 : ℂ) 1) (k := 0)
    (fun w hw => (ρ.pos w hw).le) l.1 a b ha hb l.2
  simpa using h

theorem bddBelow_polyLen {a b : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1)
    (hb : b ∈ closedBall (0 : ℂ) 1) : BddBelow (range fun l : Adm => polyLen ρ.toFun a l.1 b) :=
  ⟨0, by rintro _ ⟨l, rfl⟩; exact polyLen_nonneg ρ ha hb l⟩

theorem cdist_le_polyLen {a b : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1)
    (hb : b ∈ closedBall (0 : ℂ) 1) (l : Adm) : cdist ρ a b ≤ polyLen ρ.toFun a l.1 b :=
  ciInf_le (bddBelow_polyLen ρ ha hb) l

theorem cdist_le_segLen {a b : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1)
    (hb : b ∈ closedBall (0 : ℂ) 1) : cdist ρ a b ≤ segLen ρ.toFun a b :=
  cdist_le_polyLen ρ ha hb ⟨[], by simp⟩

theorem le_cdist {a b : ℂ} {c : ℝ} (h : ∀ l : Adm, c ≤ polyLen ρ.toFun a l.1 b) :
    c ≤ cdist ρ a b :=
  le_ciInf h

theorem cdist_nonneg {a b : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1)
    (hb : b ∈ closedBall (0 : ℂ) 1) : 0 ≤ cdist ρ a b :=
  le_cdist ρ (polyLen_nonneg ρ ha hb)

theorem cdist_self {a : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1) : cdist ρ a a = 0 :=
  le_antisymm ((cdist_le_segLen ρ ha ha).trans_eq (segLen_self _ a)) (cdist_nonneg ρ ha ha)

theorem cdist_comm_le {a b : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1)
    (hb : b ∈ closedBall (0 : ℂ) 1) : cdist ρ a b ≤ cdist ρ b a :=
  le_cdist ρ fun l => by
    have h : cdist ρ a b ≤ polyLen ρ.toFun a l.1.reverse b :=
      cdist_le_polyLen ρ ha hb ⟨l.1.reverse, fun c hc => l.2 c (List.mem_reverse.1 hc)⟩
    rwa [polyLen_reverse] at h

theorem cdist_comm {a b : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1)
    (hb : b ∈ closedBall (0 : ℂ) 1) : cdist ρ a b = cdist ρ b a :=
  le_antisymm (cdist_comm_le ρ ha hb) (cdist_comm_le ρ hb ha)

theorem cdist_triangle {a b c : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1)
    (hb : b ∈ closedBall (0 : ℂ) 1) (hc : c ∈ closedBall (0 : ℂ) 1) :
    cdist ρ a c ≤ cdist ρ a b + cdist ρ b c := by
  have key : ∀ l₁ l₂ : Adm,
      cdist ρ a c ≤ polyLen ρ.toFun a l₁.1 b + polyLen ρ.toFun b l₂.1 c := by
    intro l₁ l₂
    have hmem : ∀ d ∈ l₁.1 ++ b :: l₂.1, d ∈ closedBall (0 : ℂ) 1 := by
      intro d hd
      simp only [List.mem_append, List.mem_cons] at hd
      rcases hd with h | rfl | h
      · exact l₁.2 d h
      · exact hb
      · exact l₂.2 d h
    have h : cdist ρ a c ≤ polyLen ρ.toFun a (l₁.1 ++ b :: l₂.1) c :=
      cdist_le_polyLen ρ ha hc ⟨l₁.1 ++ b :: l₂.1, hmem⟩
    rwa [polyLen_append] at h
  have h1 : ∀ l₂ : Adm, cdist ρ a c - polyLen ρ.toFun b l₂.1 c ≤ cdist ρ a b :=
    fun l₂ => le_cdist ρ fun l₁ => by linarith [key l₁ l₂]
  have h2 : cdist ρ a c - cdist ρ a b ≤ cdist ρ b c :=
    le_cdist ρ fun l₂ => by linarith [h1 l₂]
  linarith

/-- **Lower comparison.** `d_λ(a, b) ≥ m |b - a|` for any lower bound `m ≥ 0` of `λ`. -/
theorem mul_norm_le_cdist {a b : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1)
    (hb : b ∈ closedBall (0 : ℂ) 1) {m : ℝ} (hm : ∀ w ∈ closedBall (0 : ℂ) 1, m ≤ ρ.toFun w)
    (hm0 : 0 ≤ m) : m * ‖b - a‖ ≤ cdist ρ a b :=
  le_cdist ρ fun l => (mul_le_mul_of_nonneg_left (norm_sub_le_polyLen_one l.1 a b) hm0).trans
    (mul_polyLen_one_le ρ.continuous (convex_closedBall 0 1) hm l.1 a b ha hb l.2)

/-- **Upper comparison.** `d_λ(a, b) ≤ K |b - a|` for any upper bound `K` of `λ`. -/
theorem cdist_le_mul_norm {a b : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1)
    (hb : b ∈ closedBall (0 : ℂ) 1) {K : ℝ} (hK : ∀ w ∈ closedBall (0 : ℂ) 1, ρ.toFun w ≤ K) :
    cdist ρ a b ≤ K * ‖b - a‖ :=
  (cdist_le_segLen ρ ha hb).trans
    (segLen_le ρ.continuous fun _ ht => hK _ ((convex_closedBall 0 1).add_smul_sub_mem ha hb ht))

theorem eq_of_cdist_eq_zero {a b : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1)
    (hb : b ∈ closedBall (0 : ℂ) 1) (h : cdist ρ a b = 0) : a = b := by
  obtain ⟨m, hm0, hm⟩ := ρ.exists_lower
  have h1 := mul_norm_le_cdist ρ ha hb hm hm0.le
  rw [h] at h1
  have h2 : ‖b - a‖ ≤ 0 := by nlinarith [norm_nonneg (b - a)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h2 (norm_nonneg _)))).symm

/-! ### Local conformality -/

/-- **Local conformality of `d_λ`.** Near every `z` in the open disk the length metric agrees
with `λ(z)` times the Euclidean metric up to a factor `1 ± ε`. -/
theorem cdist_conformal {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ball z δ ⊆ ball (0 : ℂ) 1 ∧ ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      |cdist ρ w₁ w₂ - ρ.toFun z * ‖w₁ - w₂‖| ≤ ε * ‖w₁ - w₂‖ := by
  obtain ⟨m, hm0, hm⟩ := ρ.exists_lower
  obtain ⟨R₀, hR₀, hcont⟩ := Metric.continuous_iff.1 ρ.continuous z ε hε
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  obtain ⟨R, hR, hRR₀, hRz⟩ : ∃ R : ℝ, 0 < R ∧ R ≤ R₀ ∧ R ≤ 1 - ‖z‖ :=
    ⟨min R₀ (1 - ‖z‖), lt_min hR₀ (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hRsub : ball z R ⊆ ball (0 : ℂ) 1 :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hlam : ∀ w ∈ ball z R, |ρ.toFun w - ρ.toFun z| < ε := by
    intro w hw
    have := hcont w (lt_of_lt_of_le (mem_ball.1 hw) hRR₀)
    rwa [Real.dist_eq] at this
  have hz0 : 0 < ρ.toFun z := ρ.pos z (ball_subset_closedBall hz)
  obtain ⟨δ, hδ, hδR, hkey⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < R ∧ ρ.toFun z * δ = m * (R - δ) := by
    have hne : m + ρ.toFun z ≠ 0 := by positivity
    refine ⟨m * R / (m + ρ.toFun z), by positivity, ?_, ?_⟩
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hR hz0]
    · field_simp
      ring
  refine ⟨δ, hδ, (ball_subset_ball hδR.le).trans hRsub, fun w₁ hw₁ w₂ hw₂ => ?_⟩
  have hw₁R : w₁ ∈ ball z R := ball_subset_ball hδR.le hw₁
  have hw₂R : w₂ ∈ ball z R := ball_subset_ball hδR.le hw₂
  have hw₁D : w₁ ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall (hRsub hw₁R)
  have hw₂D : w₂ ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall (hRsub hw₂R)
  have hup : cdist ρ w₁ w₂ ≤ (ρ.toFun z + ε) * ‖w₁ - w₂‖ := by
    refine (cdist_le_segLen ρ hw₁D hw₂D).trans ?_
    rw [norm_sub_rev]
    refine segLen_le ρ.continuous fun t ht => ?_
    have h := hlam _ ((convex_ball z R).add_smul_sub_mem hw₁R hw₂R ht)
    linarith [(abs_lt.1 h).2]
  have hlow : (ρ.toFun z - ε) * ‖w₁ - w₂‖ ≤ cdist ρ w₁ w₂ := by
    rcases le_or_gt (ρ.toFun z - ε) 0 with hneg | hpos
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg (norm_nonneg _)).trans
        (cdist_nonneg ρ hw₁D hw₂D)
    refine le_cdist ρ fun l => ?_
    by_cases hin : ∀ c ∈ l.1, c ∈ ball z R
    · -- the polygon stays where `λ ≥ λ(z) - ε`
      have h1 := mul_polyLen_one_le ρ.continuous (convex_ball z R) (k := ρ.toFun z - ε)
        (fun w hw => by linarith [(abs_lt.1 (hlam w hw)).1]) l.1 w₁ w₂ hw₁R hw₂R hin
      have h2 := norm_sub_le_polyLen_one l.1 w₁ w₂
      rw [norm_sub_rev] at h2
      exact (mul_le_mul_of_nonneg_left h2 hpos.le).trans h1
    · -- the polygon leaves the ball, so it is long
      push Not at hin
      obtain ⟨c, hcl, hcR⟩ := hin
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hcl
      have h1 := mul_polyLen_one_le ρ.continuous (convex_closedBall (0 : ℂ) 1) hm l.1 w₁ w₂
        hw₁D hw₂D l.2
      have hsplit : polyLen (fun _ => 1) w₁ l.1 w₂ =
          polyLen (fun _ => 1) w₁ l₁ c + polyLen (fun _ => 1) c l₂ w₂ := by
        rw [hl, polyLen_append]
      have h3 := norm_sub_le_polyLen_one l₁ w₁ c
      have h4 := norm_sub_le_polyLen_one l₂ c w₂
      have hcz : R ≤ ‖c - z‖ := by
        rw [mem_ball, not_lt, dist_eq_norm] at hcR
        exact hcR
      have hw₁z : ‖w₁ - z‖ < δ := by rw [← dist_eq_norm]; exact mem_ball.1 hw₁
      have hw₂z : ‖w₂ - z‖ < δ := by rw [← dist_eq_norm]; exact mem_ball.1 hw₂
      have h5 : R - δ ≤ ‖c - w₁‖ := by
        linarith [norm_sub_le_norm_sub_add_norm_sub c w₁ z]
      have h6 : R - δ ≤ ‖w₂ - c‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub c w₂ z
        rw [norm_sub_rev c w₂] at this
        linarith
      have h7 : ‖w₁ - w₂‖ ≤ 2 * δ := by
        have := norm_sub_le_norm_sub_add_norm_sub w₁ z w₂
        rw [norm_sub_rev z w₂] at this
        linarith
      calc (ρ.toFun z - ε) * ‖w₁ - w₂‖ ≤ ρ.toFun z * (2 * δ) := by
            nlinarith [mul_nonneg hε.le (norm_nonneg (w₁ - w₂)),
              mul_le_mul_of_nonneg_left h7 hz0.le]
        _ = m * (2 * (R - δ)) := by linarith [hkey]
        _ ≤ m * polyLen (fun _ => 1) w₁ l.1 w₂ := by
            rw [hsplit]
            exact mul_le_mul_of_nonneg_left (by linarith) hm0.le
        _ ≤ polyLen ρ.toFun w₁ l.1 w₂ := h1
  have e1 : (ρ.toFun z + ε) * ‖w₁ - w₂‖ = ρ.toFun z * ‖w₁ - w₂‖ + ε * ‖w₁ - w₂‖ := by ring
  have e2 : (ρ.toFun z - ε) * ‖w₁ - w₂‖ = ρ.toFun z * ‖w₁ - w₂‖ - ε * ‖w₁ - w₂‖ := by ring
  rw [abs_le]
  constructor <;> linarith

/-! ### The conformal disk as a metric space -/

/-- The closed unit disk with the conformal length metric `d_λ`: a conformally round closed
hemisphere in the stereographic chart. -/
@[ext]
structure ConformalDisk (ρ : ConformalFactor) where
  /-- The underlying point of the closed unit disk. -/
  pt : ℂ
  mem : pt ∈ closedBall (0 : ℂ) 1

namespace ConformalDisk

variable {ρ : ConformalFactor}

instance instMetricSpace : MetricSpace (ConformalDisk ρ) where
  dist x y := cdist ρ x.pt y.pt
  dist_self x := cdist_self ρ x.mem
  dist_comm x y := cdist_comm ρ x.mem y.mem
  dist_triangle x y z := cdist_triangle ρ x.mem y.mem z.mem
  eq_of_dist_eq_zero {x y} h := ConformalDisk.ext (eq_of_cdist_eq_zero ρ x.mem y.mem h)

theorem dist_eq_cdist (x y : ConformalDisk ρ) : dist x y = cdist ρ x.pt y.pt := rfl

/-- The identity map from the Euclidean closed disk. -/
def ofDisk (w : closedBall (0 : ℂ) 1) : ConformalDisk ρ := ⟨w.1, w.2⟩

theorem lipschitzWith_ofDisk : ∃ K : ℝ≥0, LipschitzWith K (ofDisk (ρ := ρ)) := by
  obtain ⟨K, hK⟩ := ρ.exists_upper
  refine ⟨K, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
  change cdist ρ v.1 w.1 ≤ K * dist v w
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
  exact cdist_le_mul_norm ρ v.2 w.2 hK

instance instCompactSpace : CompactSpace (ConformalDisk ρ) := by
  obtain ⟨K, hK⟩ := lipschitzWith_ofDisk (ρ := ρ)
  have hsurj : Function.Surjective (ofDisk (ρ := ρ)) := fun x => ⟨⟨x.pt, x.mem⟩, rfl⟩
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  exact ⟨by rw [← hsurj.range_eq]; exact isCompact_range hK.continuous⟩

instance instMeasurableSpace : MeasurableSpace (ConformalDisk ρ) := borel _

instance instBorelSpace : BorelSpace (ConformalDisk ρ) := ⟨rfl⟩

end ConformalDisk

open ConformalDisk

open Classical in
/-- The chart `ℂ → ConformalDisk ρ`: the identity on the closed disk, `0` elsewhere. -/
def diskChart (ρ : ConformalFactor) (w : ℂ) : ConformalDisk ρ :=
  if h : w ∈ closedBall (0 : ℂ) 1 then ⟨w, h⟩ else ⟨0, mem_closedBall_self zero_le_one⟩

theorem diskChart_pt {w : ℂ} (h : w ∈ closedBall (0 : ℂ) 1) : (diskChart ρ w).pt = w := by
  simp only [diskChart, h, ↓reduceDIte]

theorem dist_diskChart {v w : ℂ} (hv : v ∈ closedBall (0 : ℂ) 1)
    (hw : w ∈ closedBall (0 : ℂ) 1) : dist (diskChart ρ v) (diskChart ρ w) = cdist ρ v w := by
  rw [dist_eq_cdist, diskChart_pt ρ hv, diskChart_pt ρ hw]

/-- The chart is Lipschitz, hence continuous, on the closed disk. -/
theorem continuousOn_diskChart : ContinuousOn (diskChart ρ) (closedBall (0 : ℂ) 1) := by
  obtain ⟨K, hK⟩ := ρ.exists_upper
  have hL : LipschitzOnWith K (diskChart ρ) (closedBall (0 : ℂ) 1) :=
    LipschitzOnWith.of_dist_le_mul fun v hv w hw => by
      rw [dist_diskChart ρ hv hw, dist_eq_norm, norm_sub_rev]
      exact cdist_le_mul_norm ρ hv hw hK
  exact hL.continuousOn

theorem injOn_diskChart : InjOn (diskChart ρ) (closedBall (0 : ℂ) 1) := by
  intro v hv w hw h
  have := congrArg ConformalDisk.pt h
  rwa [diskChart_pt ρ hv, diskChart_pt ρ hw] at this

/-- The chart is metrically conformal with factor `λ` on the open disk. -/
theorem diskChart_conformal : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0,
    ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      |dist (diskChart ρ w₁) (diskChart ρ w₂) - ρ.toFun z * ‖w₁ - w₂‖| ≤ ε * ‖w₁ - w₂‖ := by
  intro z hz ε hε
  obtain ⟨δ, hδ, hsub, h⟩ := cdist_conformal ρ hz hε
  refine ⟨δ, hδ, fun w₁ hw₁ w₂ hw₂ => ?_⟩
  rw [dist_diskChart ρ (ball_subset_closedBall (hsub hw₁)) (ball_subset_closedBall (hsub hw₂))]
  exact h w₁ hw₁ w₂ hw₂

theorem toFun_pos_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < ρ.toFun z :=
  ρ.pos z (ball_subset_closedBall hz)

/-- **Lower area formula for conformal disks.** `(4/π) ∫_𝔻 λ² ≤ μH[2] (ConformalDisk ρ)`. -/
theorem four_div_pi_mul_lintegral_le_muH :
    ENNReal.ofReal (4 / π) * ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (ρ.toFun w ^ 2) ≤
      μH[2] (univ : Set (ConformalDisk ρ)) := by
  have hlp : ∀ z ∈ ball (0 : ℂ) 1, 0 < ρ.toFun z := fun z hz => toFun_pos_of_mem_ball ρ hz
  have h := ConformalAreaFormula.area_lower_bound isOpen_ball
    ((continuousOn_diskChart ρ).mono ball_subset_closedBall)
    ((injOn_diskChart ρ).mono ball_subset_closedBall) ρ.continuous.continuousOn hlp
    (coLipschitz_of_conformal hlp (diskChart_conformal ρ))
  exact h.trans (measure_mono (subset_univ _))

/-! ### Pu's inequality under the antipodal boundary condition -/

/-- **Antipodal boundary points at distance `≥ π` force every projective line to have
`ρ`-length `≥ π`**, for `ρ = gnomonicFactor λ`. This is `lineLength_ge_pi` with the hypothesis
`F : IsometricFilling M` replaced by the antipodal distance bound, the only consequence of it
that the argument uses. -/
theorem lineLength_ge_of_antipodal_of_upper {M : Type*} [MetricSpace M] {Φ : ℂ → M}
    {lam : ℂ → ℝ}
    (hΦc : ContinuousOn Φ (closedBall 0 1)) (hlc : ContinuousOn lam (ball 0 1))
    (hlp : ∀ w ∈ ball (0 : ℂ) 1, 0 < lam w)
    (hup : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w ∈ ball z δ,
      dist (Φ z) (Φ w) ≤ (lam z + ε) * ‖z - w‖)
    (hanti : ∀ φ : ℝ, π ≤ dist (Φ (Circle.exp (φ - π / 2))) (Φ (Circle.exp (φ + π / 2))))
    (p φ : ℝ) :
    ENNReal.ofReal π ≤ lineLength (gnomonicFactor lam) p φ := by
  set γ := curve p φ with hγ_def
  set v : ℝ → ℝ := fun τ => lam (γ τ) * (speed p τ * ((1 + ‖γ τ‖ ^ 2) / 2)) with hv_def
  have hγc : Continuous γ := continuous_curve p φ
  have hγb : ∀ τ, γ τ ∈ ball (0 : ℂ) 1 := curve_mem_ball p φ
  have hlamγ : Continuous fun τ => lam (γ τ) := hlc.comp_continuous hγc hγb
  have hv0 : ∀ τ, 0 ≤ v τ := fun τ =>
    mul_nonneg (hlp _ (hγb τ)).le (mul_nonneg (speed_nonneg p τ) (by positivity))
  have hspeedc : Continuous (speed p) := by
    change Continuous fun τ => √(1 + p ^ 2) / (1 + p ^ 2 + τ ^ 2)
    exact continuous_const.div (by fun_prop) fun τ => by positivity
  have hv : Continuous v :=
    hlamγ.mul (hspeedc.mul
      ((continuous_const.add ((continuous_norm.comp hγc).pow 2)).div_const 2))
  have hlen : lineLength (gnomonicFactor lam) p φ = ∫⁻ τ, ENNReal.ofReal (v τ) := by
    rw [lineLength]
    refine lintegral_congr fun τ => ?_
    have hl : 0 ≤ lam (toDisk (linePt p φ τ)) := (hlp _ (toDisk_mem_ball _)).le
    rw [gnomonicFactor, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [hv_def, hγ_def, curve]
    ring
  have hΦγ : Continuous fun τ => Φ (γ τ) :=
    hΦc.comp_continuous hγc fun τ => ball_subset_closedBall (hγb τ)
  have hdist : ∀ T, 0 ≤ T → dist (Φ (γ (-T))) (Φ (γ T)) ≤ ∫ τ in (-T)..T, v τ := by
    intro T hT
    refine dist_le_integral_of_speed (by linarith) hΦγ.continuousOn hv fun t _ r hr => ?_
    exact speed_of_upper (hlp _ (hγb t)).le (hasDerivAt_curve p φ t)
      (hup _ (hγb t)) r (by rw [norm_curveDeriv]; exact hr)
  have hint : ∀ T, 0 ≤ T →
      ENNReal.ofReal (∫ τ in (-T)..T, v τ) ≤ ∫⁻ τ, ENNReal.ofReal (v τ) := by
    intro T hT
    rw [intervalIntegral.integral_of_le (by linarith),
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hv0) hv.aestronglyMeasurable]
    exact ENNReal.ofReal_toReal_le.trans (setLIntegral_le_lintegral _ _)
  have hmem : ∀ θ : ℝ, ((Circle.exp θ : Circle) : ℂ) ∈ closedBall (0 : ℂ) 1 := fun θ =>
    mem_closedBall_zero_iff.2 (by simp)
  have hlimit : ∀ (θ : ℝ) (l : Filter ℝ) (g : ℝ → ℝ),
      Tendsto (fun T => γ (g T)) l (𝓝 (Circle.exp θ : ℂ)) →
      Tendsto (fun T => Φ (γ (g T))) l (𝓝 (Φ (Circle.exp θ))) := by
    intro θ l g h
    exact (hΦc _ (hmem θ)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall fun T => ball_subset_closedBall (hγb _)⟩)
  have hA : Tendsto (fun T => Φ (γ (-T))) atTop (𝓝 (Φ (Circle.exp (φ - π / 2)))) := by
    refine hlimit _ atTop (fun T => -T) ?_
    rw [← neg_exp_mul_I_eq]
    exact (tendsto_curve_atBot p φ).comp tendsto_neg_atTop_atBot
  have hB : Tendsto (fun T => Φ (γ T)) atTop (𝓝 (Φ (Circle.exp (φ + π / 2)))) := by
    refine hlimit _ atTop (fun T => T) ?_
    rw [← exp_mul_I_eq]
    exact tendsto_curve_atTop p φ
  refine (ENNReal.ofReal_le_ofReal (hanti φ)).trans
    (le_of_tendsto (ENNReal.tendsto_ofReal (hA.dist hB)) ?_)
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [hlen]
  exact (ENNReal.ofReal_le_ofReal (hdist T hT)).trans (hint T hT)

/-- The upper half of conformality suffices for the line-length bound; this is the original
statement with the two-sided hypothesis `hconf`. -/
theorem lineLength_ge_of_antipodal {M : Type*} [MetricSpace M] {Φ : ℂ → M} {lam : ℂ → ℝ}
    (hΦc : ContinuousOn Φ (closedBall 0 1)) (hlc : ContinuousOn lam (ball 0 1))
    (hlp : ∀ w ∈ ball (0 : ℂ) 1, 0 < lam w)
    (hconf : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      |dist (Φ w₁) (Φ w₂) - lam z * ‖w₁ - w₂‖| ≤ ε * ‖w₁ - w₂‖)
    (hanti : ∀ φ : ℝ, π ≤ dist (Φ (Circle.exp (φ - π / 2))) (Φ (Circle.exp (φ + π / 2))))
    (p φ : ℝ) :
    ENNReal.ofReal π ≤ lineLength (gnomonicFactor lam) p φ :=
  lineLength_ge_of_antipodal_of_upper hΦc hlc hlp (fun _ hz => upper_of_conformal hconf hz) hanti
    p φ

/-- **`8 ≤ μH[2]` from a conformal disk parametrization and the antipodal boundary condition.**
If `Φ` is continuous on the closed disk, injective and conformal with a continuous positive
factor `λ` on the open disk, and antipodal boundary points are mapped `≥ π` apart, then
`8 ≤ μH[2] univ`. No isometric boundary and no compactness are needed. -/
theorem eight_le_muH_of_conformal_antipodal {M : Type*} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (Φ : ℂ → M) (lam : ℂ → ℝ)
    (hΦc : ContinuousOn Φ (closedBall 0 1)) (hΦi : InjOn Φ (ball 0 1))
    (hlc : ContinuousOn lam (ball 0 1)) (hlp : ∀ w ∈ ball (0 : ℂ) 1, 0 < lam w)
    (hconf : ∀ z ∈ ball (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ w₁ ∈ ball z δ, ∀ w₂ ∈ ball z δ,
      |dist (Φ w₁) (Φ w₂) - lam z * ‖w₁ - w₂‖| ≤ ε * ‖w₁ - w₂‖)
    (hanti : ∀ φ : ℝ, π ≤ dist (Φ (Circle.exp (φ - π / 2))) (Φ (Circle.exp (φ + π / 2)))) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set M) := by
  have hpu := conformal_hemisphere_area_ge_two_pi (gnomonicFactor lam)
    (measurable_gnomonicFactor hlc) (lineLength_ge_of_antipodal hΦc hlc hlp hconf hanti)
  rw [conformalArea_gnomonicFactor lam fun w hw => (hlp w hw).le] at hpu
  have harea := ConformalAreaFormula.area_lower_bound isOpen_ball
    (hΦc.mono ball_subset_closedBall) hΦi hlc hlp (coLipschitz_of_conformal hlp hconf)
  calc (8 : ℝ≥0∞) = ENNReal.ofReal (4 / π) * ENNReal.ofReal (2 * π) :=
        eight_eq_four_div_pi_mul_two_pi
    _ ≤ ENNReal.ofReal (4 / π) * ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (lam w ^ 2) := by
        gcongr
    _ ≤ μH[2] (Φ '' ball 0 1) := harea
    _ ≤ μH[2] (univ : Set M) := measure_mono (subset_univ _)

/-! ### The bridge -/

theorem circle_mem_closedBall (θ : ℝ) : ((Circle.exp θ : Circle) : ℂ) ∈ closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (by simp)

/-- **The conformal–Hausdorff bridge.** For every continuous conformal factor `λ > 0` on the
closed disk whose length metric puts antipodal boundary points at distance `≥ π`, the conformal
disk has `8 ≤ μH[2]`: Gromov's `Area ≥ 2π` for conformally round closed hemispheres, stated for
the Hausdorff measure of the constructed metric space. -/
theorem conformalHausdorffBridge
    (hanti : ∀ φ : ℝ, π ≤ cdist ρ (Circle.exp (φ - π / 2)) (Circle.exp (φ + π / 2))) :
    (8 : ℝ≥0∞) ≤ μH[2] (univ : Set (ConformalDisk ρ)) := by
  refine eight_le_muH_of_conformal_antipodal (diskChart ρ) ρ.toFun (continuousOn_diskChart ρ)
    ((injOn_diskChart ρ).mono ball_subset_closedBall) ρ.continuous.continuousOn
    (fun z hz => toFun_pos_of_mem_ball ρ hz) (diskChart_conformal ρ) fun φ => ?_
  rw [dist_diskChart ρ (circle_mem_closedBall _) (circle_mem_closedBall _)]
  exact hanti φ

/-! ### Non-vacuity: the flat disk of radius `π/2` -/

/-- The constant factor `π/2`: the flat disk of radius `π/2`, whose antipodal boundary points
are exactly `π` apart. -/
def flatFactor : ConformalFactor where
  toFun _ := π / 2
  continuous := continuous_const
  pos _ _ := div_pos Real.pi_pos two_pos

theorem flatFactor_antipodal (φ : ℝ) :
    π ≤ cdist flatFactor (Circle.exp (φ - π / 2)) (Circle.exp (φ + π / 2)) := by
  have h := mul_norm_le_cdist flatFactor (circle_mem_closedBall (φ - π / 2))
    (circle_mem_closedBall (φ + π / 2)) (m := π / 2) (fun _ _ => le_rfl) (by positivity)
  have hn : ‖((Circle.exp (φ + π / 2) : Circle) : ℂ) - Circle.exp (φ - π / 2)‖ = 2 := by
    rw [← exp_mul_I_eq, ← neg_exp_mul_I_eq, sub_neg_eq_add, ← two_mul, norm_mul, norm_mul]
    simp
  rw [hn] at h
  linarith

/-- The bridge applies to the flat disk of radius `π/2` (where in fact `μH[2] = π²`). -/
theorem flatFactor_eight_le : (8 : ℝ≥0∞) ≤ μH[2] (univ : Set (ConformalDisk flatFactor)) :=
  conformalHausdorffBridge flatFactor flatFactor_antipodal

end ConformalHausdorffBridge
