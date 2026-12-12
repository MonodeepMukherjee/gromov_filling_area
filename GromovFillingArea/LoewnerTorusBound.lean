/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Hermite's constant in dimension 2 and Loewner's flat torus inequality

A lattice `ℤ v₁ + ℤ v₂ ⊂ ℝ²` is encoded by its Gram form
`Q(m, n) = A m² + 2 B m n + C n²` with `A = ‖v₁‖²`, `B = ⟪v₁, v₂⟫`, `C = ‖v₂‖²`.
Its discriminant `A C - B²` is the squared covolume `det(v₁, v₂)²`.

* `exists_gauss_reduced`: Lagrange–Gauss reduction. There is a unimodular change of
  basis to `(p, q)` with `p` a shortest nonzero vector, `Q(p) ≤ Q(q)` and
  `|⟪p, q⟫| ≤ Q(p) / 2`.
* `hermite_two`: if every nonzero lattice vector has `Q ≥ s²`, then `A C - B² ≥ (3/4) s⁴`
  (Hermite's constant `γ₂ = 2/√3`).
* `loewner_flat_torus`: `|det(v₁, v₂)| ≥ (√3 / 2) · sys²`, i.e. the flat torus `ℝ² / Λ`
  has `Area ≥ (√3/2) sys₁²`.
* `hexagonal_systole`, `hexagonal_area`: equality for the hexagonal lattice.
-/

@[expose] public section

namespace LoewnerTorus

/-- The Gram quadratic form `A m² + 2 B m n + C n²` on integer vectors. -/
def gram (A B C : ℝ) (m n : ℤ) : ℝ := A * m ^ 2 + 2 * B * m * n + C * n ^ 2

/-- The associated symmetric bilinear form. -/
def bil (A B C : ℝ) (m n m' n' : ℤ) : ℝ := A * m * m' + B * (m * n' + n * m') + C * n * n'

variable {A B C : ℝ}

lemma A_mul_gram (m n : ℤ) :
    A * gram A B C m n = (A * m + B * n) ^ 2 + (A * C - B ^ 2) * (n : ℝ) ^ 2 := by
  unfold gram; ring

lemma C_mul_gram (m n : ℤ) :
    C * gram A B C m n = (B * m + C * n) ^ 2 + (A * C - B ^ 2) * (m : ℝ) ^ 2 := by
  unfold gram; ring

lemma C_pos (hA : 0 < A) (hD : 0 < A * C - B ^ 2) : 0 < C := by
  nlinarith [sq_nonneg B]

lemma gram_pos (hA : 0 < A) (hD : 0 < A * C - B ^ 2) {m n : ℤ} (h : (m, n) ≠ (0, 0)) :
    0 < gram A B C m n := by
  have key := A_mul_gram (A := A) (B := B) (C := C) m n
  by_cases hn : n = 0
  · subst hn
    have hm : m ≠ 0 := fun hm => h (by simp [hm])
    have : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    simp only [gram, Int.cast_zero]; nlinarith
  · have : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    by_contra hc
    nlinarith [sq_nonneg (A * m + B * n), mul_pos hD this]

/-- Integer vectors of bounded norm have bounded coordinates. -/
lemma abs_le_of_gram_le (hA : 0 < A) (hD : 0 < A * C - B ^ 2) {R : ℝ} {N : ℕ}
    (hN : A * R / (A * C - B ^ 2) + C * R / (A * C - B ^ 2) + 1 ≤ N)
    {m n : ℤ} (h : gram A B C m n ≤ R) : |m| ≤ N ∧ |n| ≤ N := by
  have hC := C_pos hA hD
  have h0 : 0 ≤ gram A B C m n := by
    rcases eq_or_ne (m, n) (0, 0) with e | e
    · simp only [Prod.mk.injEq] at e; simp [gram, e.1, e.2]
    · exact (gram_pos hA hD e).le
  have hR : 0 ≤ R := h0.trans h
  have hn2 : (n : ℝ) ^ 2 ≤ A * R / (A * C - B ^ 2) := by
    rw [le_div_iff₀ hD]
    nlinarith [A_mul_gram (A := A) (B := B) (C := C) m n, sq_nonneg (A * m + B * n)]
  have hm2 : (m : ℝ) ^ 2 ≤ C * R / (A * C - B ^ 2) := by
    rw [le_div_iff₀ hD]
    nlinarith [C_mul_gram (A := A) (B := B) (C := C) m n, sq_nonneg (B * m + C * n)]
  have hX1 : 0 ≤ A * R / (A * C - B ^ 2) := by positivity
  have hX2 : 0 ≤ C * R / (A * C - B ^ 2) := by positivity
  have bound : ∀ k : ℤ, (k : ℝ) ^ 2 + 1 ≤ N → |k| ≤ N := by
    intro k hk
    have : |(k : ℝ)| ≤ N := by
      by_contra hc
      push Not at hc
      nlinarith [sq_abs (k : ℝ), abs_nonneg (k : ℝ)]
    exact_mod_cast this
  exact ⟨bound m (by linarith), bound n (by linarith)⟩

/-- A shortest nonzero vector of a positive definite binary form exists. -/
lemma exists_min (hA : 0 < A) (hD : 0 < A * C - B ^ 2) :
    ∃ a b : ℤ, (a, b) ≠ (0, 0) ∧
      ∀ m n : ℤ, (m, n) ≠ (0, 0) → gram A B C a b ≤ gram A B C m n := by
  obtain ⟨N, hN⟩ := exists_nat_ge (A * A / (A * C - B ^ 2) + C * A / (A * C - B ^ 2) + 1)
  have hN1 : (1 : ℝ) ≤ N := by
    have : 0 ≤ A * A / (A * C - B ^ 2) + C * A / (A * C - B ^ 2) := by
      have := C_pos hA hD; positivity
    linarith
  set S : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)).filter (fun p => p ≠ (0, 0))
  have h10 : ((1 : ℤ), (0 : ℤ)) ∈ S := by
    have : (1 : ℤ) ≤ N := by exact_mod_cast hN1
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by omega, this⟩, ⟨by omega, by omega⟩⟩, by simp⟩
  obtain ⟨p, hpS, hpmin⟩ := Set.exists_min_image (S : Set (ℤ × ℤ))
    (fun p => gram A B C p.1 p.2) S.finite_toSet ⟨_, h10⟩
  have hp0 : p ≠ (0, 0) := (Finset.mem_filter.mp hpS).2
  refine ⟨p.1, p.2, hp0, fun m n hmn => ?_⟩
  have hpA : gram A B C p.1 p.2 ≤ A := by
    have := hpmin _ h10; simpa [gram] using this
  by_cases hle : gram A B C m n ≤ A
  · obtain ⟨hm, hn⟩ := abs_le_of_gram_le hA hD hN hle
    refine hpmin (m, n) ?_
    simp only [S, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq]
    exact ⟨⟨abs_le.mp hm, abs_le.mp hn⟩, hmn⟩
  · linarith

lemma gram_smul (g m n : ℤ) :
    gram A B C (g * m) (g * n) = (g : ℝ) ^ 2 * gram A B C m n := by
  unfold gram; push_cast; ring

/-- A shortest vector is primitive. -/
lemma gcd_eq_one_of_min (hA : 0 < A) (hD : 0 < A * C - B ^ 2) {a b : ℤ}
    (h0 : (a, b) ≠ (0, 0))
    (hmin : ∀ m n : ℤ, (m, n) ≠ (0, 0) → gram A B C a b ≤ gram A B C m n) :
    Int.gcd a b = 1 := by
  set g := Int.gcd a b with hg
  have gpos : 0 < g := by
    apply Int.gcd_pos_iff.mpr
    by_contra hc; push Not at hc; exact h0 (by simp [hc.1, hc.2])
  by_contra hne
  have g2 : 2 ≤ g := by omega
  obtain ⟨a', ha⟩ : (g : ℤ) ∣ a := Int.gcd_dvd_left a b
  obtain ⟨b', hb⟩ : (g : ℤ) ∣ b := Int.gcd_dvd_right a b
  have h0' : (a', b') ≠ (0, 0) := by
    intro e; simp only [Prod.mk.injEq] at e; apply h0
    rw [ha, hb, e.1, e.2]; simp
  have hpos := gram_pos (B := B) hA hD h0'
  have key := hmin a' b' h0'
  have e : gram A B C a b = ((g : ℤ) : ℝ) ^ 2 * gram A B C a' b' := by
    rw [← gram_smul, ← ha, ← hb]
  rw [e] at key
  have : (4 : ℝ) ≤ ((g : ℤ) : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ ((g : ℤ) : ℝ) := by exact_mod_cast g2
    nlinarith
  nlinarith

lemma gram_mul_gram_sub (a b c d : ℤ) :
    gram A B C a b * gram A B C c d - bil A B C a b c d ^ 2
      = ((a * d - b * c : ℤ) : ℝ) ^ 2 * (A * C - B ^ 2) := by
  unfold gram bil; push_cast; ring

lemma gram_shift (a b c d k : ℤ) :
    gram A B C (c - k * a) (d - k * b)
      = gram A B C c d - 2 * k * bil A B C a b c d + (k : ℝ) ^ 2 * gram A B C a b := by
  unfold gram bil; push_cast; ring

lemma bil_shift (a b c d k : ℤ) :
    bil A B C a b (c - k * a) (d - k * b) = bil A B C a b c d - k * gram A B C a b := by
  unfold gram bil; push_cast; ring

/-- **Lagrange–Gauss reduction.** Every positive definite binary form has a unimodular
basis `(p, q)` with `p` shortest, `Q(p) ≤ Q(q)` and `|⟪p, q⟫| ≤ Q(p) / 2`. -/
theorem exists_gauss_reduced (hA : 0 < A) (hD : 0 < A * C - B ^ 2) :
    ∃ a b c d : ℤ, a * d - b * c = 1 ∧
      (∀ m n : ℤ, (m, n) ≠ (0, 0) → gram A B C a b ≤ gram A B C m n) ∧
      gram A B C a b ≤ gram A B C c d ∧
      |bil A B C a b c d| ≤ gram A B C a b / 2 := by
  obtain ⟨a, b, h0, hmin⟩ := exists_min hA hD
  have hg := gcd_eq_one_of_min hA hD h0 hmin
  have bez := Int.gcd_eq_gcd_ab a b
  rw [hg] at bez
  set c₀ := -Int.gcdB a b
  set d₀ := Int.gcdA a b
  have hdet₀ : a * d₀ - b * c₀ = 1 := by simp only [c₀]; push_cast at bez; linarith
  set μ := gram A B C a b
  have hμ : 0 < μ := gram_pos hA hD h0
  set k := round (bil A B C a b c₀ d₀ / μ)
  refine ⟨a, b, c₀ - k * a, d₀ - k * b, by linear_combination hdet₀, hmin, ?_, ?_⟩
  · apply hmin
    intro e; simp only [Prod.mk.injEq] at e
    have : a * (d₀ - k * b) - b * (c₀ - k * a) = 1 := by linear_combination hdet₀
    rw [e.1, e.2] at this; simp at this
  · rw [bil_shift]
    have hr := abs_sub_round (bil A B C a b c₀ d₀ / μ)
    have : bil A B C a b c₀ d₀ - k * μ = μ * (bil A B C a b c₀ d₀ / μ - k) := by
      field_simp
    rw [this, abs_mul, abs_of_pos hμ]
    nlinarith

/-- **Hermite's constant in dimension 2** (`γ₂ = 2/√3`): a positive definite binary form
whose nonzero integer values are all `≥ s²` has discriminant `≥ (3/4) s⁴`. -/
theorem hermite_two (hA : 0 < A) (hD : 0 < A * C - B ^ 2) {s : ℝ}
    (hs : ∀ m n : ℤ, (m, n) ≠ (0, 0) → s ^ 2 ≤ gram A B C m n) :
    3 / 4 * s ^ 4 ≤ A * C - B ^ 2 := by
  obtain ⟨a, b, c, d, hdet, hmin, hle, hbil⟩ := exists_gauss_reduced hA hD
  have h0 : (a, b) ≠ (0, 0) := by
    intro e; simp only [Prod.mk.injEq] at e; rw [e.1, e.2] at hdet; simp at hdet
  have hμ := gram_pos hA hD h0
  have hsμ := hs a b h0
  have id := gram_mul_gram_sub (A := A) (B := B) (C := C) a b c d
  rw [hdet] at id
  have hb2 : bil A B C a b c d ^ 2 ≤ (gram A B C a b / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbil 2
  have hs4 : s ^ 4 ≤ gram A B C a b ^ 2 := by
    have : s ^ 4 = (s ^ 2) ^ 2 := by ring
    rw [this]; exact pow_le_pow_left₀ (sq_nonneg s) hsμ 2
  push_cast at id
  nlinarith [mul_le_mul_of_nonneg_left hle hμ.le]

/-- Gram data of an explicit basis `v₁ = (x₁, y₁)`, `v₂ = (x₂, y₂)` of `ℝ²`. -/
lemma gram_vec (x₁ y₁ x₂ y₂ : ℝ) (m n : ℤ) :
    gram (x₁ ^ 2 + y₁ ^ 2) (x₁ * x₂ + y₁ * y₂) (x₂ ^ 2 + y₂ ^ 2) m n
      = (m * x₁ + n * x₂) ^ 2 + (m * y₁ + n * y₂) ^ 2 := by
  unfold gram; ring

/-- **Loewner's inequality for flat tori.** If `v₁, v₂` span a lattice `Λ ⊂ ℝ²` all of whose
nonzero vectors have length `≥ s`, then `Area(ℝ² / Λ) = |det(v₁, v₂)| ≥ (√3 / 2) s²`. -/
theorem loewner_flat_torus {x₁ y₁ x₂ y₂ s : ℝ} (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0)
    (hs : ∀ m n : ℤ, (m, n) ≠ (0, 0) →
      s ^ 2 ≤ (m * x₁ + n * x₂) ^ 2 + (m * y₁ + n * y₂) ^ 2) :
    √3 / 2 * s ^ 2 ≤ |x₁ * y₂ - x₂ * y₁| := by
  have hD : 0 < (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) - (x₁ * x₂ + y₁ * y₂) ^ 2 := by
    have : (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) - (x₁ * x₂ + y₁ * y₂) ^ 2
        = (x₁ * y₂ - x₂ * y₁) ^ 2 := by ring
    rw [this]; positivity
  have hA : 0 < x₁ ^ 2 + y₁ ^ 2 := by
    by_contra hc
    have hx : x₁ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg y₁]
    have hy : y₁ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg y₁]
    exact hdet (by simp [hx, hy])
  have H := hermite_two hA hD (s := s) (fun m n h => by rw [gram_vec]; exact hs m n h)
  have e : (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) - (x₁ * x₂ + y₁ * y₂) ^ 2
      = |x₁ * y₂ - x₂ * y₁| ^ 2 := by rw [sq_abs]; ring
  rw [e] at H
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : 0 ≤ √3 := Real.sqrt_nonneg 3
  by_contra hc
  push Not at hc
  have hl : 0 ≤ √3 / 2 * s ^ 2 := by positivity
  nlinarith [abs_nonneg (x₁ * y₂ - x₂ * y₁)]

/-- The hexagonal lattice `ℤ (1, 0) + ℤ (1/2, √3/2)` has systole `1`. -/
theorem hexagonal_systole (m n : ℤ) (h : (m, n) ≠ (0, 0)) :
    (1 : ℝ) ^ 2 ≤ (m * 1 + n * (1 / 2)) ^ 2 + (m * 0 + n * (√3 / 2)) ^ 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : (m * 1 + n * (1 / 2) : ℝ) ^ 2 + (m * 0 + n * (√3 / 2)) ^ 2
      = ((m ^ 2 + m * n + n ^ 2 : ℤ) : ℝ) := by push_cast; nlinarith
  rw [e]
  have hpos : 0 < m ^ 2 + m * n + n ^ 2 := by
    have : (m, n) ≠ (0, 0) := h
    by_cases hn : n = 0
    · have hm : m ≠ 0 := fun hm => h (by simp [hm, hn])
      subst hn; nlinarith [sq_pos_of_ne_zero hm]
    · nlinarith [sq_nonneg (2 * m + n), sq_pos_of_ne_zero hn]
  have : (1 : ℤ) ≤ m ^ 2 + m * n + n ^ 2 := hpos
  exact_mod_cast (by simpa using this)

/-- The hexagonal torus attains equality: area `√3/2` with systole `1`. -/
theorem hexagonal_area : |(1 : ℝ) * (√3 / 2) - (1 / 2) * 0| = √3 / 2 * 1 ^ 2 := by
  have : 0 ≤ √3 / 2 := by positivity
  simp [abs_of_nonneg this]

end LoewnerTorus
