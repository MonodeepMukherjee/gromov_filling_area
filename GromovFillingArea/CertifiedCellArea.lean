/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Lebesgue measure of grid cells cut by Züst's regions `R_k`

The Züst `ℓ∞^n` LP (`GromovFillingArea.CertifiedZustBoxes*`) weights the step function on the
cell pair `(a, b)` by `area_k(a, b) = |cell a × cell b ∩ R_k|`, where
`R_k = {(s, t) : |s - t| ≤ k, |s + t| ≤ n - k}`.  Until now that table came from Python
polygon clipping.  Here it is a theorem about `MeasureTheory.volume` on `ℝ × ℝ`.

The boundary lines of `R_k` pass through grid corners, so each open grid square is either
outside `R_k`, inside it, or cut by **one** diagonal into two triangles.  We prove:

* `vol_slices`: Fubini slices — if every vertical slice of `S` lies between `Ioo` and `Icc`
  of `lo x`, `hi x`, then `volume S = ∫⁻ x, ofReal (hi x - lo x)`.
* `lint_affine`: `∫⁻` of an affine function over an interval.
* `vol_full`, `vol_empty`, `vol_cutA` … `vol_cutD`: the square `Q` meets `R_k` in measure
  `h²`, `0`, or `h² / 2`, under real linear conditions on its corner.
* `code`, `vol_of_code`: a `Bool` test on natural scaled coordinates (for `decide`) and the
  theorem `volume (cell a ×ˢ cell b ∩ R_k) = ofReal (q / (2 u²))` whenever it passes.
-/

@[expose] public section

namespace CertifiedCellArea

open MeasureTheory Set

/-- Züst's region `R = {(s, t) : |s - t| ≤ k, |s + t| ≤ m}` (with `m = n - k`). -/
def Rk (k m : ℝ) : Set (ℝ × ℝ) := {p | |p.1 - p.2| ≤ k ∧ |p.1 + p.2| ≤ m}

theorem measurableSet_Rk (k m : ℝ) : MeasurableSet (Rk k m) := by
  have h1 : Measurable fun p : ℝ × ℝ => |p.1 - p.2| :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => |p.1 - p.2|).measurable
  have h2 : Measurable fun p : ℝ × ℝ => |p.1 + p.2| :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => |p.1 + p.2|).measurable
  exact (measurableSet_le h1 measurable_const).inter (measurableSet_le h2 measurable_const)

/-- Fubini by slices: a set whose vertical slices over `Ioo x0 x1` lie between the open and
closed intervals with endpoints `lo x`, `hi x` (and which is empty elsewhere). -/
theorem vol_slices {x0 x1 : ℝ} {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (lo hi : ℝ → ℝ)
    (hsub : ∀ x t, (x, t) ∈ S → x ∈ Ioo x0 x1 ∧ t ∈ Icc (lo x) (hi x))
    (hsup : ∀ x t, x ∈ Ioo x0 x1 → t ∈ Ioo (lo x) (hi x) → (x, t) ∈ S) :
    volume S = ∫⁻ x in Ioo x0 x1, ENNReal.ofReal (hi x - lo x) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply hS]
  have key : ∀ x, volume (Prod.mk x ⁻¹' S) =
      (Ioo x0 x1).indicator (fun x => ENNReal.ofReal (hi x - lo x)) x := by
    intro x
    by_cases hx : x ∈ Ioo x0 x1
    · rw [indicator_of_mem hx]
      apply le_antisymm
      · calc volume (Prod.mk x ⁻¹' S) ≤ volume (Icc (lo x) (hi x)) :=
              measure_mono fun t ht => (hsub x t ht).2
          _ = _ := Real.volume_Icc
      · calc ENNReal.ofReal (hi x - lo x) = volume (Ioo (lo x) (hi x)) := Real.volume_Ioo.symm
          _ ≤ _ := measure_mono fun t ht => hsup x t hx ht
    · rw [indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' S = ∅ := by
        ext t
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        exact fun h => hx (hsub x t h).1
      rw [this, measure_empty]
  simp_rw [key]
  rw [lintegral_indicator measurableSet_Ioo]

/-- `∫⁻` of a nonnegative affine function over `Ioo x0 (x0 + h)`. -/
theorem lint_affine {x0 h α β : ℝ} (hh : 0 ≤ h)
    (hnn : ∀ x ∈ Ioo x0 (x0 + h), 0 ≤ α + β * (x - x0)) :
    ∫⁻ x in Ioo x0 (x0 + h), ENNReal.ofReal (α + β * (x - x0)) =
      ENNReal.ofReal (α * h + β * h ^ 2 / 2) := by
  have hc : Continuous fun x : ℝ => α + β * (x - x0) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hnn))]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have hd : ∀ x ∈ uIcc x0 (x0 + h),
      HasDerivAt (fun x => α * x + β * ((x - x0) * (x - x0)) / 2) (α + β * (x - x0)) x := by
    intro x _
    have h1 := ((hasDerivAt_id' x).sub_const x0).mul ((hasDerivAt_id' x).sub_const x0)
    have h3 := ((hasDerivAt_id' x).const_mul α).add ((h1.const_mul β).div_const 2)
    convert h3 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  ring

/-- The open square `Ioo x0 (x0 + h) ×ˢ Ioo y0 (y0 + h)`. -/
def Q (x0 y0 h : ℝ) : Set (ℝ × ℝ) := Ioo x0 (x0 + h) ×ˢ Ioo y0 (y0 + h)

/-- Lower end of the vertical slice of `Q ∩ R` over `x`. -/
noncomputable def lo (y0 k m : ℝ) (x : ℝ) : ℝ := max y0 (max (x - k) (-m - x))

/-- Upper end of the vertical slice of `Q ∩ R` over `x`. -/
noncomputable def hi (y0 h k m : ℝ) (x : ℝ) : ℝ := min (y0 + h) (min (x + k) (m - x))

theorem vol_QR (x0 y0 h k m : ℝ) :
    volume (Q x0 y0 h ∩ Rk k m) =
      ∫⁻ x in Ioo x0 (x0 + h), ENNReal.ofReal (hi y0 h k m x - lo y0 k m x) := by
  refine vol_slices ((measurableSet_Ioo.prod measurableSet_Ioo).inter (measurableSet_Rk k m))
    _ _ ?_ ?_
  · rintro x t ⟨⟨hx, ht⟩, hk, hm⟩
    obtain ⟨hk1, hk2⟩ := abs_le.mp hk
    obtain ⟨hm1, hm2⟩ := abs_le.mp hm
    simp only [mem_Ioo] at hx ht
    refine ⟨hx, ?_, ?_⟩
    · exact max_le ht.1.le (max_le (by linarith) (by linarith))
    · exact le_min ht.2.le (le_min (by linarith) (by linarith))
  · rintro x t hx ⟨h1, h2⟩
    simp only [lo, max_lt_iff] at h1
    simp only [hi, lt_min_iff] at h2
    refine ⟨⟨hx, h1.1, h2.1⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Generic: if `hi - lo` is affine on the cell, the measure is its integral. -/
theorem vol_affine {x0 y0 h k m α β : ℝ} (hh : 0 ≤ h)
    (hl : ∀ x ∈ Ioo x0 (x0 + h), hi y0 h k m x - lo y0 k m x = α + β * (x - x0))
    (hnn : ∀ x ∈ Ioo x0 (x0 + h), 0 ≤ α + β * (x - x0)) :
    volume (Q x0 y0 h ∩ Rk k m) = ENNReal.ofReal (α * h + β * h ^ 2 / 2) := by
  rw [vol_QR, setLIntegral_congr_fun measurableSet_Ioo (fun x hx => by rw [hl x hx]),
    lint_affine hh hnn]

theorem vol_full {x0 y0 h k m : ℝ} (hh : 0 < h) (hA : x0 - y0 + h ≤ k) (hB : y0 - x0 + h ≤ k)
    (hC : x0 + y0 + 2 * h ≤ m) (hD : -(x0 + y0) ≤ m) :
    volume (Q x0 y0 h ∩ Rk k m) = ENNReal.ofReal (h ^ 2) := by
  have := vol_affine (α := h) (β := 0) (x0 := x0) (y0 := y0) (k := k) (m := m) hh.le
    (fun x hx => by
      obtain ⟨h1, h2⟩ := hx
      simp only [hi, lo, min_def, max_def]
      split_ifs <;> linarith)
    (fun x _ => by linarith)
  rw [this]
  congr 1
  ring

theorem vol_empty {x0 y0 h k m : ℝ}
    (hn : k ≤ x0 - y0 - h ∨ k ≤ y0 - x0 - h ∨ m ≤ x0 + y0 ∨ m ≤ -(x0 + y0 + 2 * h)) :
    volume (Q x0 y0 h ∩ Rk k m) = 0 := by
  have : Q x0 y0 h ∩ Rk k m = ∅ := by
    ext ⟨x, t⟩
    simp only [Q, Rk, mem_inter_iff, mem_prod, mem_Ioo, mem_ofPred_eq, mem_empty_iff_false,
      iff_false, not_and]
    intro hxt hk hm
    obtain ⟨hx, ht⟩ := hxt
    obtain ⟨hk1, hk2⟩ := abs_le.mp hk
    obtain ⟨hm1, hm2⟩ := abs_le.mp hm
    rcases hn with hn | hn | hn | hn <;> linarith
  rw [this, measure_empty]

theorem vol_cutA {x0 y0 h k m : ℝ} (hh : 0 < h) (hA : x0 - y0 = k) (hB : y0 - x0 + h ≤ k)
    (hC : x0 + y0 + 2 * h ≤ m) (hD : -(x0 + y0) ≤ m) :
    volume (Q x0 y0 h ∩ Rk k m) = ENNReal.ofReal (h ^ 2 / 2) := by
  have := vol_affine (α := h) (β := -1) (x0 := x0) (y0 := y0) (k := k) (m := m) hh.le
    (fun x hx => by
      obtain ⟨h1, h2⟩ := hx
      simp only [hi, lo, min_def, max_def]
      split_ifs <;> linarith)
    (fun x hx => by obtain ⟨h1, h2⟩ := hx; linarith)
  rw [this]
  congr 1
  ring

theorem vol_cutB {x0 y0 h k m : ℝ} (hh : 0 < h) (hA : x0 - y0 + h ≤ k) (hB : y0 - x0 = k)
    (hC : x0 + y0 + 2 * h ≤ m) (hD : -(x0 + y0) ≤ m) :
    volume (Q x0 y0 h ∩ Rk k m) = ENNReal.ofReal (h ^ 2 / 2) := by
  have := vol_affine (α := 0) (β := 1) (x0 := x0) (y0 := y0) (k := k) (m := m) hh.le
    (fun x hx => by
      obtain ⟨h1, h2⟩ := hx
      simp only [hi, lo, min_def, max_def]
      split_ifs <;> linarith)
    (fun x hx => by obtain ⟨h1, h2⟩ := hx; linarith)
  rw [this]
  congr 1
  ring

theorem vol_cutC {x0 y0 h k m : ℝ} (hh : 0 < h) (hA : x0 - y0 + h ≤ k) (hB : y0 - x0 + h ≤ k)
    (hC : x0 + y0 + h = m) (hD : -(x0 + y0) ≤ m) :
    volume (Q x0 y0 h ∩ Rk k m) = ENNReal.ofReal (h ^ 2 / 2) := by
  have := vol_affine (α := h) (β := -1) (x0 := x0) (y0 := y0) (k := k) (m := m) hh.le
    (fun x hx => by
      obtain ⟨h1, h2⟩ := hx
      simp only [hi, lo, min_def, max_def]
      split_ifs <;> linarith)
    (fun x hx => by obtain ⟨h1, h2⟩ := hx; linarith)
  rw [this]
  congr 1
  ring

theorem vol_cutD {x0 y0 h k m : ℝ} (hh : 0 < h) (hA : x0 - y0 + h ≤ k) (hB : y0 - x0 + h ≤ k)
    (hC : x0 + y0 + 2 * h ≤ m) (hD : -(x0 + y0 + h) = m) :
    volume (Q x0 y0 h ∩ Rk k m) = ENNReal.ofReal (h ^ 2 / 2) := by
  have := vol_affine (α := 0) (β := 1) (x0 := x0) (y0 := y0) (k := k) (m := m) hh.le
    (fun x hx => by
      obtain ⟨h1, h2⟩ := hx
      simp only [hi, lo, min_def, max_def]
      split_ifs <;> linarith)
    (fun x hx => by obtain ⟨h1, h2⟩ := hx; linarith)
  rw [this]
  congr 1
  ring

/-! ### Natural scaled coordinates

Cells `cell a = (a/u - C/u, (a+1)/u - C/u)` as in `CertifiedBoxLP`; the region `R_k` with
`k = c1 / u`, `n - k = c2 / u`.  In units of `1/u` the four constraints are
`S - T ≤ c1`, `T - S ≤ c1`, `S + T - 2C ≤ c2`, `2C - S - T ≤ c2` for `(S, T) ∈ cell a × cell b`
(scaled), and each is decided by integer comparisons of `a`, `b`. -/

/-- The open cell `(a/u - C/u, (a+1)/u - C/u)`. -/
noncomputable def cell (u C a : ℕ) : Set ℝ :=
  Ioo ((a : ℝ) / u - (C : ℝ) / u) (((a : ℝ) + 1) / u - (C : ℝ) / u)

/-- Decidable case test: `q` half-squares (`q ∈ {0, 1, 2}`) of `cell a × cell b` lie in `R`. -/
def code (C c1 c2 a b q : ℕ) : Bool :=
  let allA := Nat.ble (a + 1) (b + c1)
  let allB := Nat.ble (b + 1) (a + c1)
  let allC := Nat.ble (a + b + 2) (2 * C + c2)
  let allD := Nat.ble (2 * C) (a + b + c2)
  let noA := Nat.ble (b + c1 + 1) a
  let noB := Nat.ble (a + c1 + 1) b
  let noC := Nat.ble (2 * C + c2) (a + b)
  let noD := Nat.ble (a + b + 2 + c2) (2 * C)
  let cutA := Nat.beq a (b + c1)
  let cutB := Nat.beq b (a + c1)
  let cutC := Nat.beq (a + b + 1) (2 * C + c2)
  let cutD := Nat.beq (2 * C) (a + b + 1 + c2)
  (Nat.beq q 0 && (noA || noB || noC || noD)) ||
  (Nat.beq q 2 && (allA && allB && allC && allD)) ||
  (Nat.beq q 1 && ((cutA && allB && allC && allD) || (allA && cutB && allC && allD) ||
    (allA && allB && cutC && allD) || (allA && allB && allC && cutD)))

theorem div_le_div' {p q u : ℝ} (hu : 0 < u) (h : p ≤ q) : p / u ≤ q / u :=
  div_le_div_of_nonneg_right h hu.le

theorem vol_of_code {u C c1 c2 a b q : ℕ} (hu : 0 < u) (h : code C c1 c2 a b q = true) :
    volume (cell u C a ×ˢ cell u C b ∩ Rk ((c1 : ℝ) / u) ((c2 : ℝ) / u)) =
      ENNReal.ofReal ((q : ℝ) / (2 * (u : ℝ) ^ 2)) := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  set x0 : ℝ := (a : ℝ) / u - (C : ℝ) / u with hx0
  set y0 : ℝ := (b : ℝ) / u - (C : ℝ) / u with hy0
  have hQ : cell u C a ×ˢ cell u C b = Q x0 y0 (1 / u) := by
    simp only [cell, Q, hx0, hy0]
    congr 2 <;> ring
  rw [hQ]
  have hh : (0 : ℝ) < 1 / u := by positivity
  have eA : x0 - y0 + 1 / u = ((a : ℝ) + 1 - b) / u := by rw [hx0, hy0]; ring
  have eB : y0 - x0 + 1 / u = ((b : ℝ) + 1 - a) / u := by rw [hx0, hy0]; ring
  have eC : x0 + y0 + 2 * (1 / u) = ((a : ℝ) + b + 2 - 2 * C) / u := by rw [hx0, hy0]; ring
  have eD : -(x0 + y0) = (2 * (C : ℝ) - a - b) / u := by rw [hx0, hy0]; ring
  have fA : x0 - y0 - 1 / u = ((a : ℝ) - 1 - b) / u := by rw [hx0, hy0]; ring
  have fB : y0 - x0 - 1 / u = ((b : ℝ) - 1 - a) / u := by rw [hx0, hy0]; ring
  have fC : x0 + y0 = ((a : ℝ) + b - 2 * C) / u := by rw [hx0, hy0]; ring
  have fD : -(x0 + y0 + 2 * (1 / u)) = (2 * (C : ℝ) - a - b - 2) / u := by
    rw [hx0, hy0]; ring
  have gA : x0 - y0 = ((a : ℝ) - b) / u := by rw [hx0, hy0]; ring
  have gB : y0 - x0 = ((b : ℝ) - a) / u := by rw [hx0, hy0]; ring
  have gC : x0 + y0 + 1 / u = ((a : ℝ) + b + 1 - 2 * C) / u := by rw [hx0, hy0]; ring
  have gD : -(x0 + y0 + 1 / u) = (2 * (C : ℝ) - a - b - 1) / u := by rw [hx0, hy0]; ring
  have hq2 : (1 / (u : ℝ)) ^ 2 = 2 / (2 * (u : ℝ) ^ 2) := by field_simp
  have hq1 : (1 / (u : ℝ)) ^ 2 / 2 = 1 / (2 * (u : ℝ) ^ 2) := by field_simp
  simp only [code, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  have cA : a + 1 ≤ b + c1 → x0 - y0 + 1 / u ≤ (c1 : ℝ) / u := fun h' => by
    rw [eA]; apply div_le_div' hu'
    have : ((a + 1 : ℕ) : ℝ) ≤ ((b + c1 : ℕ) : ℝ) := by exact_mod_cast h'
    push_cast at this; linarith
  have cB : b + 1 ≤ a + c1 → y0 - x0 + 1 / u ≤ (c1 : ℝ) / u := fun h' => by
    rw [eB]; apply div_le_div' hu'
    have : ((b + 1 : ℕ) : ℝ) ≤ ((a + c1 : ℕ) : ℝ) := by exact_mod_cast h'
    push_cast at this; linarith
  have cC : a + b + 2 ≤ 2 * C + c2 → x0 + y0 + 2 * (1 / u) ≤ (c2 : ℝ) / u := fun h' => by
    rw [eC]; apply div_le_div' hu'
    have : ((a + b + 2 : ℕ) : ℝ) ≤ ((2 * C + c2 : ℕ) : ℝ) := by exact_mod_cast h'
    push_cast at this; linarith
  have cD : 2 * C ≤ a + b + c2 → -(x0 + y0) ≤ (c2 : ℝ) / u := fun h' => by
    rw [eD]; apply div_le_div' hu'
    have : ((2 * C : ℕ) : ℝ) ≤ ((a + b + c2 : ℕ) : ℝ) := by exact_mod_cast h'
    push_cast at this; linarith
  rcases h with (⟨rfl, hn⟩ | ⟨rfl, ⟨⟨hA, hB⟩, hC⟩, hD⟩) | ⟨rfl, hc⟩
  · rw [vol_empty]
    · simp
    rcases hn with ((hn | hn) | hn) | hn
    · left; rw [fA]; apply div_le_div' hu'
      have : ((b + c1 + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hn
      push_cast at this; linarith
    · right; left; rw [fB]; apply div_le_div' hu'
      have : ((a + c1 + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hn
      push_cast at this; linarith
    · right; right; left; rw [fC]; apply div_le_div' hu'
      have : ((2 * C + c2 : ℕ) : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hn
      push_cast at this; linarith
    · right; right; right; rw [fD]; apply div_le_div' hu'
      have : ((a + b + 2 + c2 : ℕ) : ℝ) ≤ ((2 * C : ℕ) : ℝ) := by exact_mod_cast hn
      push_cast at this; linarith
  · rw [vol_full hh (cA hA) (cB hB) (cC hC) (cD hD), hq2]
    norm_num
  · have hq : ((1 : ℕ) : ℝ) / (2 * (u : ℝ) ^ 2) = (1 / u) ^ 2 / 2 := by rw [hq1]; simp
    rw [hq]
    rcases hc with (((⟨⟨⟨hA, hB⟩, hC⟩, hD⟩ | ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩) |
      ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩) | ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩)
    · refine vol_cutA hh ?_ (cB hB) (cC hC) (cD hD)
      rw [gA, hA]; push_cast; ring
    · refine vol_cutB hh (cA hA) ?_ (cC hC) (cD hD)
      rw [gB, hB]; push_cast; ring
    · refine vol_cutC hh (cA hA) (cB hB) ?_ (cD hD)
      rw [gC]
      have : ((a + b + 1 : ℕ) : ℝ) = ((2 * C + c2 : ℕ) : ℝ) := by exact_mod_cast hC
      push_cast at this
      congr 1; linarith
    · refine vol_cutD hh (cA hA) (cB hB) (cC hC) ?_
      rw [gD]
      have : ((2 * C : ℕ) : ℝ) = ((a + b + 1 + c2 : ℕ) : ℝ) := by exact_mod_cast hD
      push_cast at this
      congr 1; linarith

/-! ### Bounded sums for kernel evaluation -/

/-- `∑ i < n, f i` by structural recursion with raw `Nat.add` (fast in `decide +kernel`). -/
def sumBelow : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => Nat.add (f n) (sumBelow n f)

theorem sumBelow_eq (n : ℕ) (f : ℕ → ℕ) : sumBelow n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumBelow, Finset.sum_range_succ, ← ih, Nat.add_eq, Nat.add_comm]

end CertifiedCellArea
