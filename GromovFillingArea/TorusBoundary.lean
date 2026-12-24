/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Boundary identity for the torus calibration

On the rim `[0, 24]` (the parameter `s = 12 t / π`), the boundary functions of the torus
calibration are piecewise affine with integer values at the integers, and consecutive values
differ by at most one. Their unit ramps `clampc c (u s) = max 0 (min 1 (u s - c))` are then
affine on each unit interval, and the Stieltjes integral of one against the derivative of
another is an exact trapezoid sum:

  `∫₀²⁴ clampc a (u s) · (clampc b ∘ v)' (s) ds = ∑_{m<24} (α_m + α_{m+1})/2 · (β_{m+1} - β_m)`

with `α_m = clampc a (u m)`, `β_m = clampc b (v m)`.

* `affine_piece`: the integral of `F · G'` over an interval on which `F` and `G` are affine;
* `band_of_ends`, `clamp_piece`: the unit ramp of an affine function with integer endpoints;
* `rim_trapezoid`: the sum over the twenty-four unit intervals.
-/

@[expose] public section

namespace TorusBoundary

open MeasureTheory Set intervalIntegral

/-! ### Helpers (copied from `BoundaryCirculation`, to keep the import closure small) -/

theorem continuous_affine (p q : ℝ) : Continuous fun t : ℝ => p + q * t := by fun_prop

theorem integral_affine (p q a b : ℝ) :
    ∫ t in a..b, (p + q * t) = p * (b - a) + q * ((b ^ 2 - a ^ 2) / 2) := by
  rw [intervalIntegral.integral_add (f := fun _ => p) (g := fun t => q * t)
      intervalIntegrable_const (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
    smul_eq_mul]
  ring

theorem deriv_eq_of_eqOn {f : ℝ → ℝ} {a b : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (h : EqOn f (fun s => a + b * s) U) {t : ℝ} (ht : t ∈ U) : deriv f t = b := by
  have he : f =ᶠ[nhds t] fun s => a + b * s := Filter.eventuallyEq_of_mem (hU.mem_nhds ht) h
  rw [he.deriv_eq]
  simp

theorem piece {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : Continuous g)
    (h : EqOn f g (Ioo a b)) :
    IntervalIntegrable f volume a b ∧ ∫ t in a..b, f t = ∫ t in a..b, g t := by
  have hgi : IntegrableOn g (Ioo a b) := hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hfi : IntegrableOn f (Ioo a b) := hgi.congr_fun h.symm measurableSet_Ioo
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hfi, ?_⟩
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- The unit ramp at the integer `c`. -/
def clampc (c : ℤ) (x : ℝ) : ℝ := max 0 (min 1 (x - c))

/-- On an interval where `F` and `G` are affine, `∫ F · G'` is the trapezoid rule. -/
theorem affine_piece {F G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∃ p q : ℝ, ∀ t ∈ Icc a b, F t = p + q * t)
    (hG : ∃ r w : ℝ, ∀ t ∈ Icc a b, G t = r + w * t) :
    IntervalIntegrable (fun t => F t * deriv G t) volume a b ∧
      ∫ t in a..b, F t * deriv G t = (F a + F b) / 2 * (G b - G a) := by
  obtain ⟨p, q, hf⟩ := hF
  obtain ⟨r, w, hg⟩ := hG
  have hderiv : ∀ t ∈ Ioo a b, deriv G t = w := fun t ht =>
    deriv_eq_of_eqOn isOpen_Ioo (fun s hs => hg s (Ioo_subset_Icc_self hs)) ht
  obtain ⟨hi, he⟩ := piece (f := fun t => F t * deriv G t)
    (g := fun t => (p + q * t) * w) hab ((continuous_affine p q).mul continuous_const)
    (fun t ht => by
      simp only
      rw [hf t (Ioo_subset_Icc_self ht), hderiv t ht])
  refine ⟨hi, ?_⟩
  rw [he, intervalIntegral.integral_mul_const, integral_affine,
    hf a ⟨le_rfl, hab⟩, hf b ⟨hab, le_rfl⟩, hg a ⟨le_rfl, hab⟩, hg b ⟨hab, le_rfl⟩]
  ring

/-- An affine function on `[a, b]` with integer endpoint values `na`, `nb` differing by at most
one stays in a unit interval `[k, k + 1]` with `k = min na nb`. -/
theorem band_of_ends {u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : ∃ p q : ℝ, ∀ t ∈ Icc a b, u t = p + q * t) (na nb : ℤ)
    (ha : u a = na) (hb : u b = nb) (hd1 : (nb : ℝ) - na ≤ 1) (hd2 : (na : ℝ) - nb ≤ 1) :
    ∃ k : ℤ, ∀ t ∈ Icc a b, (k : ℝ) ≤ u t ∧ u t ≤ k + 1 := by
  obtain ⟨p, q, hp⟩ := hu
  refine ⟨min na nb, fun t ht => ?_⟩
  have hi1 : nb - na ≤ 1 := by exact_mod_cast hd1
  have hi2 : na - nb ≤ 1 := by exact_mod_cast hd2
  have hna : ((min na nb : ℤ) : ℝ) ≤ na := by exact_mod_cast min_le_left na nb
  have hnb : ((min na nb : ℤ) : ℝ) ≤ nb := by exact_mod_cast min_le_right na nb
  have hna' : (na : ℝ) ≤ min na nb + 1 := by
    have : na ≤ min na nb + 1 := by omega
    exact_mod_cast this
  have hnb' : (nb : ℝ) ≤ min na nb + 1 := by
    have : nb ≤ min na nb + 1 := by omega
    exact_mod_cast this
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with hEq | hpos
  · -- degenerate interval: `a = b = t`
    have hat : t = a := le_antisymm (hEq ▸ ht.2) ht.1
    rw [hat, ha]
    exact ⟨hna, hna'⟩
  · set lam := (t - a) / (b - a) with hlam
    have hba : 0 < b - a := by linarith [ht.1, ht.2]
    have h0 : 0 ≤ lam := div_nonneg (by linarith [ht.1]) hba.le
    have h1 : lam ≤ 1 := (div_le_one hba).2 (by linarith [ht.2])
    have hut : u t = (1 - lam) * na + lam * nb := by
      have hat : (u a : ℝ) = p + q * a := hp a ⟨le_rfl, hab⟩
      have hbt : (u b : ℝ) = p + q * b := hp b ⟨hab, le_rfl⟩
      rw [hp t ht, ← ha, ← hb, hat, hbt, hlam]
      field_simp
      ring
    have hmin1 : ((min na nb : ℤ) : ℝ) ≤ u t := by
      rw [hut]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hna), mul_nonneg h0 (sub_nonneg.2 hnb)]
    have hmax1 : u t ≤ ((min na nb : ℤ) : ℝ) + 1 := by
      rw [hut]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hna'),
        mul_nonneg h0 (sub_nonneg.2 hnb')]
    exact ⟨hmin1, hmax1⟩

/-- Inside a unit band `[k, k + 1]`, the unit ramp at `c` is affine. -/
theorem clamp_piece (c : ℤ) {u : ℝ → ℝ} {a b : ℝ}
    (hu : ∃ p q : ℝ, ∀ t ∈ Icc a b, u t = p + q * t) (k : ℤ)
    (hk : ∀ t ∈ Icc a b, (k : ℝ) ≤ u t ∧ u t ≤ k + 1) :
    ∃ P Q : ℝ, ∀ t ∈ Icc a b, clampc c (u t) = P + Q * t := by
  obtain ⟨p, q, hp⟩ := hu
  rcases (show c + 1 ≤ k ∨ k = c ∨ k + 1 ≤ c by omega) with h | h | h
  · refine ⟨1, 0, fun t ht => ?_⟩
    have h1 : (1 : ℝ) ≤ u t - c := by
      have : ((c + 1 : ℤ) : ℝ) ≤ k := by exact_mod_cast h
      push_cast at this
      linarith [(hk t ht).1]
    unfold clampc
    rw [min_eq_left h1, max_eq_right zero_le_one]
    ring
  · have hkc : (k : ℝ) = c := by exact_mod_cast h
    refine ⟨p - c, q, fun t ht => ?_⟩
    have h1 : 0 ≤ u t - c := by linarith [(hk t ht).1]
    have h2 : u t - c ≤ 1 := by linarith [(hk t ht).2]
    unfold clampc
    rw [min_eq_right (by linarith), max_eq_right h1, hp t ht]
    ring
  · refine ⟨0, 0, fun t ht => ?_⟩
    have h1 : u t - c ≤ 0 := by
      have : ((k + 1 : ℤ) : ℝ) ≤ c := by exact_mod_cast h
      push_cast at this
      linarith [(hk t ht).2]
    unfold clampc
    rw [min_eq_right (by linarith), max_eq_left h1]
    ring

/-- **Boundary identity.** Trapezoid sum for the rim integral of unit ramps. -/
theorem rim_trapezoid (a b : ℤ) {u v : ℝ → ℝ}
    (hu : ∀ m : ℕ, m < 24 → ∃ p q : ℝ, ∀ t ∈ Icc (m : ℝ) (m + 1), u t = p + q * t)
    (hv : ∀ m : ℕ, m < 24 → ∃ r w : ℝ, ∀ t ∈ Icc (m : ℝ) (m + 1), v t = r + w * t)
    (hun : ∀ m : ℕ, m ≤ 24 → ∃ n : ℤ, u m = n)
    (hvn : ∀ m : ℕ, m ≤ 24 → ∃ n : ℤ, v m = n)
    (hus : ∀ m : ℕ, m < 24 → u ((m : ℝ) + 1) - u m ≤ 1 ∧ u m - u ((m : ℝ) + 1) ≤ 1)
    (hvs : ∀ m : ℕ, m < 24 → v ((m : ℝ) + 1) - v m ≤ 1 ∧ v m - v ((m : ℝ) + 1) ≤ 1) :
    ∫ s in (0 : ℝ)..24, clampc a (u s) * deriv (fun t => clampc b (v t)) s =
      ∑ m ∈ Finset.range 24, (clampc a (u m) + clampc a (u ((m + 1 : ℕ) : ℝ))) / 2 *
        (clampc b (v ((m + 1 : ℕ) : ℝ)) - clampc b (v m)) := by
  have piece_m : ∀ m : ℕ, m < 24 →
      IntervalIntegrable (fun s => clampc a (u s) * deriv (fun t => clampc b (v t)) s) volume
        (m : ℝ) ((m + 1 : ℕ) : ℝ) ∧
      ∫ s in (m : ℝ)..((m + 1 : ℕ) : ℝ), clampc a (u s) * deriv (fun t => clampc b (v t)) s =
        (clampc a (u m) + clampc a (u ((m + 1 : ℕ) : ℝ))) / 2 *
          (clampc b (v ((m + 1 : ℕ) : ℝ)) - clampc b (v m)) := by
    intro m hm
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    obtain ⟨n₁, hn₁⟩ := hun m (by omega)
    obtain ⟨n₂, hn₂⟩ := hun (m + 1) (by omega)
    obtain ⟨r₁, hr₁⟩ := hvn m (by omega)
    obtain ⟨r₂, hr₂⟩ := hvn (m + 1) (by omega)
    have hn₂' : u ((m : ℝ) + 1) = n₂ := by
      have := hn₂; push_cast at this; exact this
    have hr₂' : v ((m : ℝ) + 1) = r₂ := by
      have := hr₂; push_cast at this; exact this
    have hstep := hus m hm
    have hstepv := hvs m hm
    have hd1 : (n₂ : ℝ) - n₁ ≤ 1 := by rw [← hn₁, ← hn₂']; exact hstep.1
    have hd2 : (n₁ : ℝ) - n₂ ≤ 1 := by rw [← hn₁, ← hn₂']; exact hstep.2
    have hd1' : (r₂ : ℝ) - r₁ ≤ 1 := by rw [← hr₁, ← hr₂']; exact hstepv.1
    have hd2' : (r₁ : ℝ) - r₂ ≤ 1 := by rw [← hr₁, ← hr₂']; exact hstepv.2
    have hab : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
    obtain ⟨k₁, hk₁⟩ := band_of_ends hab (hu m hm) n₁ n₂ hn₁ hn₂' hd1 hd2
    obtain ⟨k₂, hk₂⟩ := band_of_ends hab (hv m hm) r₁ r₂ hr₁ hr₂' hd1' hd2'
    obtain ⟨P₁, Q₁, hF⟩ := clamp_piece a (hu m hm) k₁ hk₁
    obtain ⟨P₂, Q₂, hG⟩ := clamp_piece b (hv m hm) k₂ hk₂
    exact affine_piece hab ⟨P₁, Q₁, hF⟩ ⟨P₂, Q₂, hG⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k : ℝ))
    (f := fun s => clampc a (u s) * deriv (fun t => clampc b (v t)) s) (n := 24)
    (fun k hk => (piece_m k hk).1)
  simp only [Nat.cast_zero, Nat.cast_ofNat] at hsum
  rw [← hsum]
  exact Finset.sum_congr rfl fun m hm => (piece_m m (Finset.mem_range.1 hm)).2

end TorusBoundary
