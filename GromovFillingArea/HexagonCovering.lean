/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.WindingCovering

/-!
# Covering a centrally symmetric convex hexagon

Let `V : Fin 6 → ℂ` be the vertices of a hexagon centred at `0` with `V (j + 3) = -V j`, in
counterclockwise order (`IsHex`: `cr V₀ V₁, cr V₁ V₂, cr V₀ V₂ > 0`, where
`cr z w = Im (conj z · w)`). Let `β : Circle2Pi → ℂ` run along its edges, the arc
`[jπ/3, (j+1)π/3)` being sent affinely onto the edge `[V j, V (j+1))` (`OnEdges`).

* `closedHex_subset_range`: if `f : M → ℂ` is continuous and `f ∘ ι = β`, then the closed
  hexagon `{w | ∀ j, ell V j w ≤ 1}` lies in `range f`.

**Proof.** The plane is the disjoint union of the six half-open cones spanned by consecutive
vertices (`exists_inCone`, `inCone_unique`). So `θ ↦ β θ / ‖β θ‖` is a homeomorphism onto the
unit circle, and for `w` in the open hexagon `β θ - w` never points opposite to `β θ` (else
`w = (1 + s) β θ` would lie on or beyond the edge line). `WindingCovering.mem_range_of_slit`
covers the open hexagon; `range f` is compact, hence closed, and contains its closure.
-/

open Metric Set Complex Filter Topology

@[expose] public section

noncomputable section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

namespace HexCover

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-! ### The cross product -/

/-- `cr z w = Re z · Im w - Im z · Re w`. -/
def cr (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

theorem cr_swap (z w : ℂ) : cr z w = -cr w z := by unfold cr; ring

theorem cr_neg_left (z w : ℂ) : cr (-z) w = -cr z w := by simp [cr]; ring

theorem cr_neg_right (z w : ℂ) : cr z (-w) = -cr z w := by simp [cr]; ring

theorem cr_ofReal_mul_left (r : ℝ) (z w : ℂ) : cr (r * z) w = r * cr z w := by
  simp [cr]; ring

theorem cr_ofReal_mul_right (r : ℝ) (z w : ℂ) : cr z (r * w) = r * cr z w := by
  simp [cr]; ring

theorem cr_zero_right (z : ℂ) : cr z 0 = 0 := by simp [cr]

/-- Coordinates in the basis `u, v`: `cr u v · z = cr z v · u + cr u z · v`. -/
theorem cr_decomp (u v z : ℂ) : (cr u v : ℂ) * z = (cr z v : ℂ) * u + (cr u z : ℂ) * v := by
  apply Complex.ext <;> simp [cr] <;> ring

/-- The two-dimensional Plücker relation. -/
theorem cr_plucker (u v w z : ℂ) : cr u v * cr z w = cr v w * cr u z + cr u w * cr z v := by
  unfold cr; ring

/-! ### Hexagon data and cones -/

/-- A centrally symmetric hexagon with counterclockwise vertices `V 0, …, V 5`. -/
structure IsHex (V : Fin 6 → ℂ) : Prop where
  sym : ∀ j, V (j + 3) = -V j
  h01 : 0 < cr (V 0) (V 1)
  h12 : 0 < cr (V 1) (V 2)
  h02 : 0 < cr (V 0) (V 2)

variable {V : Fin 6 → ℂ}

theorem IsHex.v3 (h : IsHex V) : V 3 = -V 0 := by simpa using h.sym 0
theorem IsHex.v4 (h : IsHex V) : V 4 = -V 1 := by simpa using h.sym 1
theorem IsHex.v5 (h : IsHex V) : V 5 = -V 2 := by simpa using h.sym 2

/-- `z` lies in the half-open cone `[V j, V (j+1))`. -/
def InCone (V : Fin 6 → ℂ) (j : Fin 6) (z : ℂ) : Prop :=
  0 ≤ cr (V j) z ∧ 0 < cr z (V (j + 1))

/-- The cone conditions in the coordinates `a = cr V₀ z`, `b = cr z V₁`, `c = cr z V₂`. -/
def coneCond (a b c : ℝ) : Fin 6 → Prop
  | 0 => 0 ≤ a ∧ 0 < b
  | 1 => 0 ≤ -b ∧ 0 < c
  | 2 => 0 ≤ -c ∧ 0 < a
  | 3 => 0 ≤ -a ∧ 0 < -b
  | 4 => 0 ≤ b ∧ 0 < -c
  | 5 => 0 ≤ c ∧ 0 < -a

theorem inCone_iff (h : IsHex V) (j : Fin 6) (z : ℂ) :
    InCone V j z ↔ coneCond (cr (V 0) z) (cr z (V 1)) (cr z (V 2)) j := by
  have e1 : cr (V 1) z = -cr z (V 1) := cr_swap _ _
  have e2 : cr (V 2) z = -cr z (V 2) := cr_swap _ _
  have e0 : cr z (V 0) = -cr (V 0) z := cr_swap _ _
  fin_cases j <;>
    simp [InCone, coneCond, h.v3, h.v4, h.v5, cr_neg_left, cr_neg_right, e0, e1, e2]

theorem inCone_unique (h : IsHex V) {j k : Fin 6} {z : ℂ} (hj : InCone V j z)
    (hk : InCone V k z) : j = k := by
  have key := cr_plucker (V 0) (V 1) (V 2) z
  have hA := h.h01
  have hP := h.h12
  have hQ := h.h02
  rw [inCone_iff h] at hj hk
  set a := cr (V 0) z
  set b := cr z (V 1)
  set c := cr z (V 2)
  fin_cases j <;> fin_cases k <;> simp only [coneCond] at hj hk <;> first
    | rfl
    | (exfalso; nlinarith [hj.1, hj.2, hk.1, hk.2])

theorem eq_zero_of_cr (h : IsHex V) {z : ℂ} (ha : cr (V 0) z = 0) (hb : cr z (V 1) = 0) :
    z = 0 := by
  have hd := cr_decomp (V 0) (V 1) z
  rw [ha, hb] at hd
  simp only [ofReal_zero, zero_mul, add_zero] at hd
  have hA : (cr (V 0) (V 1) : ℂ) ≠ 0 := by exact_mod_cast h.h01.ne'
  exact (mul_eq_zero.1 hd).resolve_left hA

theorem exists_inCone (h : IsHex V) {z : ℂ} (hz : z ≠ 0) : ∃ j, InCone V j z := by
  simp only [inCone_iff h]
  set a := cr (V 0) z with ha
  set b := cr z (V 1) with hb
  set c := cr z (V 2)
  rcases lt_trichotomy a 0 with ha0 | ha0 | ha0
  · rcases lt_or_ge b 0 with hb0 | hb0
    · exact ⟨3, by simp only [coneCond]; constructor <;> linarith⟩
    · rcases lt_or_ge c 0 with hc0 | hc0
      · exact ⟨4, by simp only [coneCond]; constructor <;> linarith⟩
      · exact ⟨5, by simp only [coneCond]; constructor <;> linarith⟩
  · rcases lt_trichotomy b 0 with hb0 | hb0 | hb0
    · exact ⟨3, by simp only [coneCond]; constructor <;> linarith⟩
    · exact absurd (eq_zero_of_cr h ha0 hb0) hz
    · exact ⟨0, by simp only [coneCond]; constructor <;> linarith⟩
  · rcases lt_or_ge 0 b with hb0 | hb0
    · exact ⟨0, by simp only [coneCond]; constructor <;> linarith⟩
    · rcases lt_or_ge 0 c with hc0 | hc0
      · exact ⟨1, by simp only [coneCond]; constructor <;> linarith⟩
      · exact ⟨2, by simp only [coneCond]; constructor <;> linarith⟩

theorem inCone_smul {j : Fin 6} {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : InCone V j z) :
    InCone V j (r * z) := by
  refine ⟨?_, ?_⟩
  · rw [cr_ofReal_mul_right]; exact mul_nonneg hr.le hz.1
  · rw [cr_ofReal_mul_left]; exact mul_pos hr hz.2

theorem ne_zero_of_inCone {j : Fin 6} {z : ℂ} (hz : InCone V j z) : z ≠ 0 := by
  rintro rfl
  have := hz.2
  simp [cr] at this

/-! ### Edges and edge forms -/

/-- `D j = cr (V j) (V (j+1))`. -/
def D (V : Fin 6 → ℂ) (j : Fin 6) : ℝ := cr (V j) (V (j + 1))

theorem D_pos (h : IsHex V) (j : Fin 6) : 0 < D V j := by
  have e : cr (V 2) (V 0) = -cr (V 0) (V 2) := cr_swap _ _
  have hA := h.h01
  have hP := h.h12
  have hQ := h.h02
  fin_cases j <;> simp [D, h.v3, h.v4, h.v5, cr_neg_left, cr_neg_right, e] <;> linarith

/-- The point at parameter `t` on the edge `[V j, V (j+1)]`. -/
def edgePt (V : Fin 6 → ℂ) (j : Fin 6) (t : ℝ) : ℂ := ((1 - t : ℝ) : ℂ) * V j + (t : ℂ) * V (j + 1)

theorem cr_edge_left (j : Fin 6) (t : ℝ) : cr (V j) (edgePt V j t) = t * D V j := by
  simp [edgePt, cr, D]; ring

theorem cr_edge_right (j : Fin 6) (t : ℝ) :
    cr (edgePt V j t) (V (j + 1)) = (1 - t) * D V j := by
  simp [edgePt, cr, D]; ring

/-- The edge form: `ell j = 1` on the line through `V j` and `V (j+1)`. -/
def ell (V : Fin 6 → ℂ) (j : Fin 6) (z : ℂ) : ℝ := (cr z (V (j + 1)) + cr (V j) z) / D V j

theorem ell_edge (h : IsHex V) (j : Fin 6) (t : ℝ) : ell V j (edgePt V j t) = 1 := by
  have := D_pos h j
  rw [ell, cr_edge_left, cr_edge_right]
  field_simp
  ring

theorem ell_smul (j : Fin 6) (r : ℝ) (z : ℂ) : ell V j (r * z) = r * ell V j z := by
  rw [ell, ell, cr_ofReal_mul_left, cr_ofReal_mul_right]; ring

theorem inCone_edge (h : IsHex V) (j : Fin 6) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    InCone V j (edgePt V j t) := by
  have := D_pos h j
  refine ⟨?_, ?_⟩
  · rw [cr_edge_left]; exact mul_nonneg ht.1 this.le
  · rw [cr_edge_right]; exact mul_pos (by linarith [ht.2]) this

/-! ### Parametrizing the circle by edges -/

/-- The boundary angle `(j + t) π / 3`. -/
def angOf (j : Fin 6) (t : ℝ) : Circle2Pi := ((((j : ℕ) : ℝ) + t) * (Real.pi / 3) : ℝ)

theorem exists_angOf (θ : Circle2Pi) : ∃ j t, t ∈ Ico (0 : ℝ) 1 ∧ θ = angOf j t := by
  have hp := Real.pi_pos
  set y := (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ) with hy
  have hmem : y ∈ Ico (0 : ℝ) (2 * Real.pi) := by
    simpa using (AddCircle.equivIco (2 * Real.pi) 0 θ).2
  have hθ : ((y : ℝ) : Circle2Pi) = θ := AddCircle.coe_equivIco
  set s := y / (Real.pi / 3)
  have hs0 : 0 ≤ s := div_nonneg hmem.1 (by positivity)
  have hs6 : s < 6 := by
    rw [div_lt_iff₀ (by positivity)]; linarith [hmem.2]
  have hj : ⌊s⌋₊ < 6 := (Nat.floor_lt hs0).2 (by exact_mod_cast hs6)
  refine ⟨⟨⌊s⌋₊, hj⟩, s - ⌊s⌋₊, ⟨by linarith [Nat.floor_le hs0], by
    linarith [Nat.lt_floor_add_one s]⟩, ?_⟩
  rw [← hθ, angOf]
  congr 1
  simp only [add_sub_cancel, s]
  field_simp

theorem angOf_injective {j₁ j₂ : Fin 6} {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Ico (0 : ℝ) 1)
    (h₂ : t₂ ∈ Ico (0 : ℝ) 1) (h : angOf j₁ t₁ = angOf j₂ t₂) : j₁ = j₂ ∧ t₁ = t₂ := by
  have hp := Real.pi_pos
  have mem : ∀ (j : Fin 6) (t : ℝ), t ∈ Ico (0 : ℝ) 1 →
      (((j : ℕ) : ℝ) + t) * (Real.pi / 3) ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := by
    intro j t ht
    have hj : ((j : ℕ) : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ j.2
    constructor
    · have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      nlinarith [ht.1]
    · nlinarith [ht.2]
  have heq := congrArg (AddCircle.equivIco (2 * Real.pi) 0) h
  rw [angOf, angOf, AddCircle.equivIco_coe_eq (mem j₁ t₁ h₁),
    AddCircle.equivIco_coe_eq (mem j₂ t₂ h₂)] at heq
  have hval := congrArg Subtype.val heq
  simp only at hval
  have hsum : ((j₁ : ℕ) : ℝ) + t₁ = ((j₂ : ℕ) : ℝ) + t₂ := by
    have := mul_right_cancel₀ (by positivity : Real.pi / 3 ≠ 0) hval
    exact this
  have hf : ∀ (j : Fin 6) (t : ℝ), t ∈ Ico (0 : ℝ) 1 → ⌊((j : ℕ) : ℝ) + t⌋₊ = (j : ℕ) := by
    intro j t ht
    rw [Nat.floor_eq_iff (by positivity [ht.1])]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hjj : (j₁ : ℕ) = j₂ := by rw [← hf j₁ t₁ h₁, ← hf j₂ t₂ h₂, hsum]
  refine ⟨Fin.ext hjj, ?_⟩
  rw [hjj] at hsum
  linarith

/-! ### The boundary homeomorphism -/

/-- `β` runs along the hexagon edges. -/
def OnEdges (V : Fin 6 → ℂ) (β : Circle2Pi → ℂ) : Prop :=
  ∀ j t, t ∈ Ico (0 : ℝ) 1 → β (angOf j t) = edgePt V j t

variable {β : Circle2Pi → ℂ}

theorem OnEdges.inCone (h : IsHex V) (hβ : OnEdges V β) (θ : Circle2Pi) :
    ∃ j t, t ∈ Ico (0 : ℝ) 1 ∧ θ = angOf j t ∧ β θ = edgePt V j t ∧ InCone V j (β θ) := by
  obtain ⟨j, t, ht, rfl⟩ := exists_angOf θ
  exact ⟨j, t, ht, rfl, hβ j t ht, (hβ j t ht).symm ▸ inCone_edge h j ht⟩

theorem OnEdges.ne_zero (h : IsHex V) (hβ : OnEdges V β) (θ : Circle2Pi) : β θ ≠ 0 := by
  obtain ⟨j, t, -, -, -, hc⟩ := hβ.inCone h θ
  exact ne_zero_of_inCone hc

/-- The normalized boundary map `θ ↦ β θ / ‖β θ‖`. -/
def dirMap (h : IsHex V) (hβ : OnEdges V β) (θ : Circle2Pi) : sphere (0 : ℂ) 1 :=
  ⟨β θ / (‖β θ‖ : ℂ), by
    rw [mem_sphere_zero_iff_norm, norm_div, norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.2 (hβ.ne_zero h θ))]⟩

theorem dirMap_injective (h : IsHex V) (hβ : OnEdges V β) :
    Function.Injective (dirMap h hβ) := by
  intro θ₁ θ₂ he
  have he' : β θ₁ / (‖β θ₁‖ : ℂ) = β θ₂ / (‖β θ₂‖ : ℂ) := congrArg Subtype.val he
  obtain ⟨j₁, t₁, ht₁, rfl, hb₁, hc₁⟩ := hβ.inCone h θ₁
  obtain ⟨j₂, t₂, ht₂, rfl, hb₂, hc₂⟩ := hβ.inCone h θ₂
  set b₁ := β (angOf j₁ t₁)
  set b₂ := β (angOf j₂ t₂)
  have n₁ : 0 < ‖b₁‖ := norm_pos_iff.2 (ne_zero_of_inCone hc₁)
  have n₂ : 0 < ‖b₂‖ := norm_pos_iff.2 (ne_zero_of_inCone hc₂)
  set r := ‖b₂‖ / ‖b₁‖
  have hr : 0 < r := div_pos n₂ n₁
  have hb : b₂ = (r : ℂ) * b₁ := by
    have h1 : (‖b₁‖ : ℂ) ≠ 0 := by exact_mod_cast n₁.ne'
    have h2 : (‖b₂‖ : ℂ) ≠ 0 := by exact_mod_cast n₂.ne'
    field_simp at he'
    simp only [r]
    push_cast
    field_simp
    linear_combination -he'
  have hjj : j₁ = j₂ := inCone_unique h (hb ▸ inCone_smul hr hc₁) hc₂
  subst hjj
  have hr1 : r = 1 := by
    have e := ell_edge h j₁ t₂
    rw [← hb₂, hb, ell_smul, hb₁, ell_edge h] at e
    linarith
  have hbb : edgePt V j₁ t₁ = edgePt V j₁ t₂ := by
    rw [← hb₁, ← hb₂, hb, hr1]; simp
  have := congrArg (cr (V j₁)) hbb
  rw [cr_edge_left, cr_edge_left] at this
  have ht : t₁ = t₂ := mul_right_cancel₀ (D_pos h j₁).ne' this
  rw [ht]

theorem dirMap_surjective (h : IsHex V) (hβ : OnEdges V β) :
    Function.Surjective (dirMap h hβ) := by
  rintro ⟨u, hu⟩
  have hu1 : ‖u‖ = 1 := by simpa using hu
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu1
  obtain ⟨j, hj⟩ := exists_inCone h hu0
  have hD := D_pos h j
  set p := cr u (V (j + 1))
  set q := cr (V j) u
  have hp : 0 < p := hj.2
  have hq : 0 ≤ q := hj.1
  have hpq : 0 < p + q := by linarith
  set t := q / (p + q)
  have ht : t ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg hq hpq.le, by
    rw [div_lt_one hpq]; linarith⟩
  set r := D V j / (p + q)
  have hr : 0 < r := div_pos hD hpq
  have hedge : edgePt V j t = (r : ℂ) * u := by
    have hd := cr_decomp (V j) (V (j + 1)) u
    change (D V j : ℂ) * u = (p : ℂ) * V j + (q : ℂ) * V (j + 1) at hd
    have e1 : (1 - t : ℝ) = p / (p + q) := by simp only [t]; field_simp; ring
    have hpqc : (p : ℂ) + q ≠ 0 := by exact_mod_cast hpq.ne'
    simp only [edgePt, e1, r, t]
    push_cast
    rw [div_mul_eq_mul_div (D V j : ℂ), hd]
    field_simp
  refine ⟨angOf j t, Subtype.ext ?_⟩
  change β (angOf j t) / (‖β (angOf j t)‖ : ℂ) = u
  rw [hβ j t ht, hedge, norm_mul, norm_real, Real.norm_of_nonneg hr.le, hu1, mul_one]
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

theorem continuous_dirMap (h : IsHex V) (hβ : OnEdges V β) (hc : Continuous β) :
    Continuous (dirMap h hβ) :=
  (hc.div (continuous_ofReal.comp (continuous_norm.comp hc)) fun θ => by
    simpa using hβ.ne_zero h θ).subtype_mk _

/-- The boundary homeomorphism onto the unit circle. -/
def dirHomeo (h : IsHex V) (hβ : OnEdges V β) (hc : Continuous β) :
    Circle2Pi ≃ₜ sphere (0 : ℂ) 1 :=
  (continuous_dirMap h hβ hc).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨dirMap_injective h hβ, dirMap_surjective h hβ⟩)

theorem dirHomeo_apply (h : IsHex V) (hβ : OnEdges V β) (hc : Continuous β) (θ : Circle2Pi) :
    (dirHomeo h hβ hc θ : ℂ) = β θ / (‖β θ‖ : ℂ) := rfl

/-! ### Covering -/

/-- The direction of `β θ - w` is never opposite to `β θ` when `w` is in the open hexagon. -/
theorem slit_of_lt (h : IsHex V) (hβ : OnEdges V β) (hc : Continuous β) {w : ℂ}
    (hw : ∀ j, ell V j w < 1) (θ : Circle2Pi) :
    (β θ - w) * (starRingEnd ℂ) (dirHomeo h hβ hc θ : ℂ) ∈ slitPlane := by
  obtain ⟨j, t, -, -, hb, hcone⟩ := hβ.inCone h θ
  have hb0 : β θ ≠ 0 := ne_zero_of_inCone hcone
  have hn : 0 < ‖β θ‖ := norm_pos_iff.2 hb0
  rw [dirHomeo_apply, mem_slitPlane_iff_not_le_zero]
  intro hle
  rw [Complex.le_def] at hle
  set z := (β θ - w) * (starRingEnd ℂ) (β θ / (‖β θ‖ : ℂ))
  have hre : z.re ≤ 0 := by simpa using hle.1
  have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hle.2)
  have hconj : (starRingEnd ℂ) (β θ / (‖β θ‖ : ℂ)) * (β θ / (‖β θ‖ : ℂ)) = 1 := by
    rw [conj_mul', norm_div, norm_real, Real.norm_eq_abs, abs_norm, div_self hn.ne']
    simp
  have hwz : w = (((1 : ℝ) - z.re / ‖β θ‖ : ℝ) : ℂ) * β θ := by
    have e1 : β θ - w = z * (β θ / (‖β θ‖ : ℂ)) := by
      simp only [z]; rw [mul_assoc, hconj, mul_one]
    rw [hzr] at e1
    rw [show w = β θ - (β θ - w) by ring, e1]
    push_cast
    ring
  have hs : 0 ≤ -z.re / ‖β θ‖ := div_nonneg (by linarith) hn.le
  have := hw j
  have hl : ell V j (β θ) = 1 := by rw [hb, ell_edge h]
  rw [hwz, ell_smul, hl, mul_one] at this
  have e2 : (1 : ℝ) - z.re / ‖β θ‖ = 1 + -z.re / ‖β θ‖ := by ring
  linarith

/-- **Hexagon covering.** If `f ∘ ι` runs along the edges of the hexagon `V`, then `range f`
contains the closed hexagon. -/
theorem closedHex_subset_range (h : IsHex V) (hβ : OnEdges V β) (hc : Continuous β)
    (F : IsometricFilling M) (f : M → ℂ) (hf : Continuous f) (hfb : ∀ θ, f (F.ι θ) = β θ) :
    {w | ∀ j, ell V j w ≤ 1} ⊆ range f := by
  have hopen : ∀ w : ℂ, (∀ j, ell V j w < 1) → w ∈ range f := fun w hw =>
    WindingCovering.mem_range_of_slit F f hf w (dirHomeo h hβ hc) fun θ => by
      rw [hfb]; exact slit_of_lt h hβ hc hw θ
  intro w hw
  have hclosed : IsClosed (range f) := (isCompact_range hf).isClosed
  have ht : Tendsto (fun r : ℝ => (r : ℂ) * w) (𝓝[<] 1) (𝓝 w) := by
    have := ((continuous_ofReal.mul continuous_const).tendsto (1 : ℝ) :
      Tendsto (fun r : ℝ => (r : ℂ) * w) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * w)))
    rw [show (((1 : ℝ) : ℂ) * w) = w by simp] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hclosed.mem_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
  refine hopen _ fun j => ?_
  rw [ell_smul]
  have := hw j
  nlinarith [hr.1, hr.2]

end HexCover
