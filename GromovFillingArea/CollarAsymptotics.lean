module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The sharp collar bound near the rim: the checked inequalities

`results/collar_area/README.md` proves on paper that the area within distance `r` of the rim of
a filling exceeds `2π sin r` for small `r`, unless the collar is round to infinite order. The
geometry (Fermi coordinates, averaging over rotations, Taylor expansion) is not in Lean.

* `length_le_tangent`: the averaging loss of a path is at most quadratic in the oscillation.
* `exists_bend_gain`: bending the path by a small multiple gains more than it costs.
* `leading_coeff_nonneg`: an expansion that is nonnegative near `0` has leading coefficient `≥ 0`.
* `eventually_pos_of_leading`: a positive leading coefficient makes the area excess positive.
-/

@[expose] public section

namespace GromovFillingArea.CollarAsymptotics

open Real

/-- Length element of a path with vertical speed `p` when the horizontal factor changes from `x`
to `x + v`. The term linear in `v` averages out over rotations. -/
theorem length_le_tangent (p v : ℝ) {x : ℝ} (hx : 0 < x) :
    √(p ^ 2 + (x + v) ^ 2) ≤
      √(p ^ 2 + x ^ 2) + (x * v + v ^ 2 / 2) / √(p ^ 2 + x ^ 2) := by
  have hl : 0 < √(p ^ 2 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs : √(p ^ 2 + x ^ 2) ^ 2 = p ^ 2 + x ^ 2 := Real.sq_sqrt (by positivity)
  set l := √(p ^ 2 + x ^ 2)
  have e : l + (x * v + v ^ 2 / 2) / l = (l ^ 2 + (p ^ 2 + (x + v) ^ 2)) / (2 * l) := by
    field_simp
    linarith
  rw [e, le_div_iff₀ (by positivity)]
  have h := Real.sq_sqrt (show 0 ≤ p ^ 2 + (x + v) ^ 2 by positivity)
  nlinarith [sq_nonneg (l - √(p ^ 2 + (x + v) ^ 2))]

/-- Bending a path by `e` times a profile gains `e G` at first order and costs `e² B`. -/
theorem exists_bend_gain {G B : ℝ} (hG : 0 < G) (hB : 0 < B) :
    ∃ e₀ > 0, ∀ e, 0 < e → e ≤ e₀ → -(e * G) + e ^ 2 * B ≤ -(e * G / 2) := by
  refine ⟨G / (2 * B), by positivity, fun e he h => ?_⟩
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith

/-- If `a b^j + E b^(j+1)` is nonnegative for all small `b > 0`, then `0 ≤ a`. -/
theorem leading_coeff_nonneg {a E d : ℝ} {j : ℕ} (hd : 0 < d)
    (h : ∀ b, 0 < b → b < d → 0 ≤ a * b ^ j + E * b ^ (j + 1)) : 0 ≤ a := by
  by_contra ha
  push Not at ha
  have hE : 0 < |E| + 1 := by positivity
  set b := min (d / 2) (-a / (2 * (|E| + 1)))
  have hb : 0 < b := lt_min (by linarith) (div_pos (by linarith) (by positivity))
  have h1 := h b hb (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have h2 : b * (2 * (|E| + 1)) ≤ -a := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h3 : a + E * b < 0 := by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self E) hb.le]
  have h4 : a * b ^ j + E * b ^ (j + 1) = b ^ j * (a + E * b) := by ring
  rw [h4] at h1
  exact absurd h1 (not_le.2 (mul_neg_of_pos_of_neg (pow_pos hb j) h3))

/-- If the excess is at least `a r^n - E r^(n+1)` with `a > 0`, it is positive for small `r`. -/
theorem eventually_pos_of_leading {a E : ℝ} {n : ℕ} (ha : 0 < a) (hE : 0 ≤ E) {D : ℝ → ℝ}
    (h : ∀ r, 0 < r → a * r ^ n - E * r ^ (n + 1) ≤ D r) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → 0 < D r := by
  refine ⟨a / (E + 1), by positivity, fun r hr hr0 => lt_of_lt_of_le ?_ (h r hr)⟩
  rw [lt_div_iff₀ (by positivity)] at hr0
  have : a * r ^ n - E * r ^ (n + 1) = r ^ n * (a - E * r) := by ring
  rw [this]
  exact mul_pos (pow_pos hr n) (by nlinarith)

end GromovFillingArea.CollarAsymptotics
