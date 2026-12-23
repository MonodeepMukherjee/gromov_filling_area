/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.BoundaryPolygonFlux
public import GromovFillingArea.FinslerFourAnchor

/-!
# Every oriented PL Finsler filling has Holmes–Thompson area at least `3π/2`

`PLFinsler F` equips an oriented PL filling `F` of the circle of length `2π` with a norm on every
triangle: `ball f` is the unit ball in the frame of the face `f`, in which the triangle is the
standard simplex of Lebesgue area `1/2`. The Holmes–Thompson area is
`htArea = ∑_f HT(ball f) / 2`.

A vertex function `x` is `1`-Lipschitz (`OneLipschitz`) if its affine extension to each triangle
has differential in the dual unit ball. For the four boundary anchors `ι (kπ/4)`,
`k = 0, 1, 2, 3`, the distance coordinates are assumed `1`-Lipschitz in this sense.

`htArea_ge` proves `3π/2 ≤ htArea`: the constant is `75 %` of the value `2π` predicted by
Gromov's conjecture, for reversible Finsler metrics, with no hypothesis on the genus.

Per face the bound is the four-anchor inequality `FinslerFourAnchor.four_anchor_le`; the sum over
faces is discrete Stokes, and each of the four boundary circulations equals `3π²/8`.
-/

open MeasureTheory PlanarPolar BoundaryCirculation

@[expose] public section

noncomputable section

namespace FinslerPL

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- A norm on every triangle of an oriented PL filling, given by its unit ball in the frame of the
face. Finiteness of the dual ball says that the norm is nondegenerate. -/
structure PLFinsler (F : OrientedPLFilling M) where
  /-- unit ball of the norm on the face, in the frame `(v₁ - v₀, v₂ - v₀)` -/
  ball : F.Face → Set (Fin 2 → ℝ)
  finite : ∀ f, volume (polar (ball f)) ≠ ⊤

variable {F : OrientedPLFilling M}

/-- Holmes–Thompson area of a PL Finsler filling. -/
def PLFinsler.htArea (m : PLFinsler F) : ℝ :=
  ∑ f, FinslerArea.holmesThompsonDensity (m.ball f) / 2

/-- Differential of the affine extension of `x` to the face `f`. -/
def cov (F : OrientedPLFilling M) (x : M → ℝ) (f : F.Face) : Fin 2 → ℝ :=
  ![x (F.vert f 1) - x (F.vert f 0), x (F.vert f 2) - x (F.vert f 0)]

/-- `x` is `1`-Lipschitz for the face norms. -/
def PLFinsler.OneLipschitz (m : PLFinsler F) (x : M → ℝ) : Prop :=
  ∀ f, cov F x f ∈ polar (m.ball f)

theorem det2_cov (x y : M → ℝ) (f : F.Face) :
    det2 (cov F x f) (cov F y f) = 2 * F.faceArea x y f := by
  simp only [det2, cov, OrientedPLFilling.faceArea, triArea, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- The signed sum of the four coordinate areas on a face, `x₀x₁ + x₁x₂ + x₂x₃ + x₀x₃`. -/
def fourArea (F : OrientedPLFilling M) (x : Fin 4 → M → ℝ) (f : F.Face) : ℝ :=
  F.faceArea (x 0) (x 1) f + F.faceArea (x 1) (x 2) f + F.faceArea (x 2) (x 3) f +
    F.faceArea (x 0) (x 3) f

/-- **Face inequality.** For either orientation the four coordinate areas are at most `π` times
the Holmes–Thompson area of the face. -/
theorem sign_mul_fourArea_le (m : PLFinsler F) (x : Fin 4 → M → ℝ)
    (hx : ∀ i, m.OneLipschitz (x i)) (f : F.Face) :
    F.sign f * fourArea F x f ≤
      Real.pi * (FinslerArea.holmesThompsonDensity (m.ball f) / 2) := by
  have hp := FinslerFourAnchor.four_anchor_le_holmesThompson (hx 0 f) (hx 1 f) (hx 2 f) (hx 3 f)
    (m.finite f)
  have hn := FinslerFourAnchor.four_anchor_le_holmesThompson (neg_mem_polar (hx 0 f)) (hx 1 f)
    (neg_mem_polar (hx 2 f)) (hx 3 f) (m.finite f)
  have e : det2 (-cov F (x 0) f) (cov F (x 1) f) + det2 (cov F (x 1) f) (-cov F (x 2) f) +
      det2 (-cov F (x 2) f) (cov F (x 3) f) + det2 (-cov F (x 0) f) (cov F (x 3) f) =
      -(det2 (cov F (x 0) f) (cov F (x 1) f) + det2 (cov F (x 1) f) (cov F (x 2) f) +
        det2 (cov F (x 2) f) (cov F (x 3) f) + det2 (cov F (x 0) f) (cov F (x 3) f)) := by
    simp only [det2, Pi.neg_apply]; ring
  rw [e] at hn
  simp only [det2_cov] at hp hn
  unfold fourArea
  have hs : F.sign f * F.sign f = 1 := by rw [← sq]; exact F.sign_sq f
  rcases mul_self_eq_one_iff.1 hs with h | h
  · rw [h]; linarith
  · rw [h]; linarith

/-! ### The boundary term -/

/-- The anchor coordinate `x_k = dist(·, ι (2πk/8))`; for `k < 4` the anchors are a quarter turn
of half the circle apart. -/
def anchor (F : OrientedPLFilling M) (k : Fin 4) : M → ℝ :=
  fun x => dist x (F.ι ((2 * Real.pi * (k.val : ℝ) / 8 : ℝ) : Circle2Pi))

/-- No multiple of `π/4` strictly inside `(a, b)` rules out kinks of the four anchor profiles. -/
theorem noKink_anchor (k : Fin 4) {a b : ℝ} (h : NoMultiple 4 a b) :
    NoKink (2 * Real.pi * (k.val : ℝ) / 8) a b := by
  intro l hl
  have e : 2 * Real.pi * (k.val : ℝ) / 8 + l * Real.pi =
      (((k.val : ℤ) + 4 * l : ℤ) : ℝ) * Real.pi / (4 : ℕ) := by
    push_cast
    ring
  rw [e] at hl
  exact h _ hl

theorem circulation_one {i j : ℝ} (h : j - i = 1) :
    circulation (2 * Real.pi * i / 8) (2 * Real.pi * j / 8) = 3 * Real.pi ^ 2 / 8 := by
  rw [circulation_anchor (by norm_num) (by linarith) (by linarith), h, sCirc]
  norm_num
  ring

theorem circulation_three {i j : ℝ} (h : j - i = 3) :
    circulation (2 * Real.pi * i / 8) (2 * Real.pi * j / 8) = 3 * Real.pi ^ 2 / 8 := by
  rw [circulation_anchor (by norm_num) (by linarith) (by linarith), h, sCirc]
  norm_num
  ring

/-- **Holmes–Thompson filling bound, every genus.** Let `F` be an oriented PL filling of the
circle of length `2π` whose boundary polygon runs once around the circle (lift
`t₀ ≤ … ≤ t_N = t₀ + 2π`) and has a vertex at every multiple of `π/4`. If the four coordinates
`dist(·, ι (kπ/4))` are `1`-Lipschitz for the face norms, the Holmes–Thompson area is at least
`3π/2`. -/
theorem htArea_ge (F : OrientedPLFilling M) (m : PLFinsler F)
    (hlip : ∀ k, m.OneLipschitz (anchor F k)) (t : ℕ → ℝ)
    (hbdry : ∀ k < F.N, F.bdry (k : ZMod F.N) = (t k : Circle2Pi))
    (hmono : ∀ k < F.N, t k ≤ t (k + 1)) (hper : t F.N = t 0 + 2 * Real.pi)
    (hkink : ∀ k < F.N, NoMultiple 4 (t k) (t (k + 1))) :
    3 * Real.pi / 2 ≤ m.htArea := by
  have hflux : ∀ i j : Fin 4, F.boundaryFlux (anchor F i) (anchor F j) =
      circulation (2 * Real.pi * (i.val : ℝ) / 8) (2 * Real.pi * (j.val : ℝ) / 8) := fun i j =>
    F.boundaryFlux_eq_circulation t hbdry hmono hper
      (fun k hk => noKink_anchor i (hkink k hk)) (fun k hk => noKink_anchor j (hkink k hk))
  have hsum : ∑ f, F.sign f * fourArea F (anchor F) f = 3 * Real.pi ^ 2 / 2 := by
    have split : ∑ f, F.sign f * fourArea F (anchor F) f =
        F.boundaryFlux (anchor F 0) (anchor F 1) + F.boundaryFlux (anchor F 1) (anchor F 2) +
          F.boundaryFlux (anchor F 2) (anchor F 3) + F.boundaryFlux (anchor F 0) (anchor F 3) := by
      simp only [← F.discrete_stokes, ← Finset.sum_add_distrib, fourArea, mul_add]
    rw [split, hflux, hflux, hflux, hflux, circulation_one, circulation_one, circulation_one,
      circulation_three]
    · ring
    all_goals norm_num
  have hle : 3 * Real.pi ^ 2 / 2 ≤ Real.pi * m.htArea := by
    rw [← hsum, PLFinsler.htArea, Finset.mul_sum]
    exact Finset.sum_le_sum fun f _ => sign_mul_fourArea_le m (anchor F) hlip f
  have hπ := Real.pi_pos
  have : Real.pi * (3 * Real.pi / 2) ≤ Real.pi * m.htArea := by
    calc Real.pi * (3 * Real.pi / 2) = 3 * Real.pi ^ 2 / 2 := by ring
      _ ≤ _ := hle
  exact le_of_mul_le_mul_left this hπ

/-- The bound beats the one-pair Kuratowski bound `π` and is `3/4` of the conjectured `2π`. -/
theorem htArea_ge_three_quarters (F : OrientedPLFilling M) (m : PLFinsler F)
    (hlip : ∀ k, m.OneLipschitz (anchor F k)) (t : ℕ → ℝ)
    (hbdry : ∀ k < F.N, F.bdry (k : ZMod F.N) = (t k : Circle2Pi))
    (hmono : ∀ k < F.N, t k ≤ t (k + 1)) (hper : t F.N = t 0 + 2 * Real.pi)
    (hkink : ∀ k < F.N, NoMultiple 4 (t k) (t (k + 1))) :
    3 / 4 * (2 * Real.pi) ≤ m.htArea := by
  have := htArea_ge F m hlip t hbdry hmono hper hkink
  linarith

end FinslerPL

end

end
