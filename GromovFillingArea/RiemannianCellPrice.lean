/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# What a Riemannian surface of any genus pays to imitate a normed plane

Cut a polygon `P` out of a normed plane and replace it by a Riemannian surface `S` with the same
boundary, of any genus, that has no shortcuts: boundary points are at least as far apart in `S` as
in the norm. How small can the area of `S` be?

Choose coordinates in which the largest ellipse inside the unit ball of the norm is the Euclidean
unit disk. John's theorem gives unit covectors `ξ i` in the dual ball and weights `c i ≥ 0` with
`∑ c i ξ i ⊗ ξ i = 1` (`JohnFrame`). Each `ξ i` is `1`-Lipschitz for the norm, so its boundary
values extend to a function `h i` on `S` that is `1`-Lipschitz for the metric of `S`.

* `abs_polyArea_le_area`: then `area S ≥ |P|`, the Euclidean area of `P` in these coordinates. The
  flat metric of the inscribed ellipse attains this (`flatTriangle_area`). So handles never pay: no
  surface of higher genus is cheaper than the flat patch.
* `two_mul_abs_polyArea_le_area`: for the `ℓ¹` norm the price is `2 |P|`, against `4/π |P|` for
  Holmes–Thompson area and `|P|` for Gromov's mass.

The proof: `Φ = ∑ c i (h i) ξ i` maps `S` to the plane and is the identity on the boundary. On a
face its derivative is `w ↦ α w + β conj w` with `|α|, |β| ≤ ½ ∑ c i = 1`, and its Jacobian is
`|α|² - |β|²`, so `Φ` does not increase area. Discrete Stokes does the rest.

`S` is an oriented triangulated surface with a piecewise flat metric. The genus does not appear in
the statement because nothing depends on it.
-/

open Finset ComplexConjugate

@[expose] public section

noncomputable section

namespace RiemannianCell

/-- Oriented triangulated surface whose boundary is one closed polygon `bdry`. `coherent` says that
interior edges cancel: this is what "oriented, with boundary `bdry`" means. No assumption is made
on the genus. -/
structure OrientedSurface (V : Type*) where
  /-- triangles -/
  Face : Type
  [fintypeFace : Fintype Face]
  /-- corners of a triangle, in the order given by the orientation -/
  vert : Face → Fin 3 → V
  /-- number of boundary edges -/
  N : ℕ
  [neZeroN : NeZero N]
  /-- boundary polygon -/
  bdry : ZMod N → V
  coherent : ∀ g : V → V → ℝ, (∀ p q, g q p = -g p q) →
    ∑ f, (g (vert f 0) (vert f 1) + g (vert f 1) (vert f 2) + g (vert f 2) (vert f 0)) =
      ∑ k : ZMod N, g (bdry k) (bdry (k + 1))

attribute [instance] OrientedSurface.fintypeFace OrientedSurface.neZeroN

variable {V : Type*}

/-- Twice the oriented area of the triangle `0, z, w`. -/
def cross (z w : ℂ) : ℝ := (conj z * w).im

theorem cross_eq (z w : ℂ) : cross z w = z.re * w.im - z.im * w.re := by
  simp [cross, Complex.mul_im]
  ring

/-- Riemannian (piecewise flat) metric: each triangle is a Euclidean triangle with corners `pos f`,
and triangles that share an edge agree on its length. -/
structure FlatMetric (S : OrientedSurface V) where
  /-- corners of the Euclidean triangle `f` -/
  pos : S.Face → Fin 3 → ℂ
  /-- edge lengths -/
  len : V → V → ℝ
  norm_sub : ∀ f i j, ‖pos f i - pos f j‖ = len (S.vert f i) (S.vert f j)

variable {S : OrientedSurface V}

/-- Riemannian area. -/
def FlatMetric.area (m : FlatMetric S) : ℝ :=
  ∑ f, |cross (m.pos f 1 - m.pos f 0) (m.pos f 2 - m.pos f 0)| / 2

/-- `h` is `1`-Lipschitz: on each triangle it is affine with a gradient `a` of norm at most `1`. -/
def FlatMetric.OneLipschitz (m : FlatMetric S) (h : V → ℝ) : Prop :=
  ∀ f, ∃ a : ℂ, ‖a‖ ≤ 1 ∧
    ∀ i j, h (S.vert f i) - h (S.vert f j) = (conj a * (m.pos f i - m.pos f j)).re

/-- Area of a closed polygon in the plane, with sign (shoelace formula). -/
def polyArea {N : ℕ} [NeZero N] (P : ZMod N → ℂ) : ℝ := ∑ k, cross (P k) (P (k + 1)) / 2

/-- John's decomposition of the identity by unit vectors: `∑ c i ξ i ⊗ ξ i = 1`, written with
complex numbers (trace `2`, and no anisotropic part). -/
structure JohnFrame (ι : Type*) [Fintype ι] where
  /-- weights -/
  c : ι → ℝ
  /-- contact covectors -/
  ξ : ι → ℂ
  c_nonneg : ∀ i, 0 ≤ c i
  norm_ξ : ∀ i, ‖ξ i‖ = 1
  sum_c : ∑ i, c i = 2
  sum_sq : ∑ i, (c i : ℂ) * ξ i ^ 2 = 0

variable {ι : Type*} [Fintype ι]

/-- `∑ c i t i ξ i`. -/
def JohnFrame.recon (J : JohnFrame ι) (t : ι → ℝ) : ℂ := ∑ i, (J.c i * t i : ℝ) * J.ξ i

theorem JohnFrame.recon_sub (J : JohnFrame ι) (s t : ι → ℝ) :
    J.recon s - J.recon t = J.recon fun i => s i - t i := by
  simp only [recon, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

theorem re_eq (z w : ℂ) : (((conj z * w).re : ℝ) : ℂ) = (conj z * w + z * conj w) / 2 := by
  rw [Complex.re_eq_add_conj]
  simp

/-- Derivative of `∑ c i (h i) ξ i` when `h i` has gradient `a i`, split into its complex linear
and antilinear parts. -/
theorem JohnFrame.recon_gradient (J : JohnFrame ι) (a : ι → ℂ) (w : ℂ) :
    J.recon (fun i => (conj (a i) * w).re) =
      (∑ i, (J.c i : ℂ) * (conj (a i) * J.ξ i)) / 2 * w +
        (∑ i, (J.c i : ℂ) * (a i * J.ξ i)) / 2 * conj w := by
  simp only [recon, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  rw [re_eq]
  ring

/-- `∑ c i ξ i(P) ξ i = P`. -/
theorem JohnFrame.recon_self (J : JohnFrame ι) (P : ℂ) :
    J.recon (fun i => (conj (J.ξ i) * P).re) = P := by
  have h1 : ∑ i, (J.c i : ℂ) * (conj (J.ξ i) * J.ξ i) = 2 := by
    have : ∀ i, (J.c i : ℂ) * (conj (J.ξ i) * J.ξ i) = ((J.c i : ℝ) : ℂ) := fun i => by
      rw [mul_comm (conj (J.ξ i)), Complex.mul_conj, Complex.normSq_eq_norm_sq, J.norm_ξ i]
      simp
    rw [Finset.sum_congr rfl fun i _ => this i, ← Complex.ofReal_sum, J.sum_c]
    simp
  have h2 : ∑ i, (J.c i : ℂ) * (J.ξ i * J.ξ i) = 0 := by
    simpa only [sq] using J.sum_sq
  rw [J.recon_gradient, h1, h2]
  ring

theorem JohnFrame.norm_half_sum_le (J : JohnFrame ι) (b : ι → ℂ) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖(∑ i, (J.c i : ℂ) * (b i * J.ξ i)) / 2‖ ≤ 1 := by
  rw [norm_div, Complex.norm_two, div_le_one (by norm_num)]
  calc ‖∑ i, (J.c i : ℂ) * (b i * J.ξ i)‖ ≤ ∑ i, ‖(J.c i : ℂ) * (b i * J.ξ i)‖ :=
        _root_.norm_sum_le _ _
    _ ≤ ∑ i, J.c i := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, norm_mul, J.norm_ξ, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (J.c_nonneg i)]
        exact mul_le_of_le_one_right (J.c_nonneg i) (hb i)
    _ = 2 := J.sum_c

/-- The Jacobian of `w ↦ α w + β conj w` is `|α|² - |β|²`. -/
theorem cross_linear (α β z w : ℂ) :
    cross (α * z + β * conj z) (α * w + β * conj w) =
      (Complex.normSq α - Complex.normSq β) * cross z w := by
  simp only [cross_eq, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **The reconstruction map does not increase area**: gradients of norm at most `1` give a map
`∑ c i (h i) ξ i` of Jacobian at most `1`. -/
theorem JohnFrame.abs_cross_recon_le (J : JohnFrame ι) (a : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1)
    (z w : ℂ) :
    |cross (J.recon fun i => (conj (a i) * z).re) (J.recon fun i => (conj (a i) * w).re)| ≤
      |cross z w| := by
  rw [J.recon_gradient, J.recon_gradient, cross_linear, abs_mul]
  have h1 := J.norm_half_sum_le (fun i => conj (a i)) fun i => by simpa using ha i
  have h2 := J.norm_half_sum_le a ha
  set α := (∑ i, (J.c i : ℂ) * (conj (a i) * J.ξ i)) / 2
  set β := (∑ i, (J.c i : ℂ) * (a i * J.ξ i)) / 2
  have h3 : |Complex.normSq α - Complex.normSq β| ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, abs_le]
    constructor <;> nlinarith [norm_nonneg α, norm_nonneg β]
  exact mul_le_of_le_one_left (abs_nonneg _) h3

/-- **Handles never pay.** Let `S` be an oriented surface of any genus with a piecewise flat
metric. Let `P` be a polygon in the plane, in coordinates in which the largest ellipse inside the
unit ball of a norm is the unit disk, with John frame `J`. If the boundary values `ξ i (P k)`
extend to `1`-Lipschitz functions on `S`, then `S` has at least the area of `P`.

The extensions exist (McShane) if boundary points are at least as far apart in `S` as in the norm,
because `ξ i` lies in the dual ball. -/
theorem abs_polyArea_le_area (m : FlatMetric S) (J : JohnFrame ι) (P : ZMod S.N → ℂ)
    (h : ι → V → ℝ) (hlip : ∀ i, m.OneLipschitz (h i))
    (hb : ∀ i k, h i (S.bdry k) = (conj (J.ξ i) * P k).re) :
    |polyArea P| ≤ m.area := by
  set Φ : V → ℂ := fun v => J.recon fun i => h i v with hΦ
  have hbd : ∀ k, Φ (S.bdry k) = P k := fun k => by
    simp only [hΦ, hb]
    exact J.recon_self (P k)
  have hst := S.coherent (fun p q => cross (Φ p) (Φ q) / 2) fun p q => by
    simp only [cross_eq]; ring
  simp only [hbd] at hst
  rw [polyArea, ← hst]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  choose a ha1 ha2 using fun i => hlip i f
  have hd : ∀ j, Φ (S.vert f j) - Φ (S.vert f 0) =
      J.recon fun i => (conj (a i) * (m.pos f j - m.pos f 0)).re := fun j => by
    simp only [hΦ, J.recon_sub, ha2]
  have e : cross (Φ (S.vert f 0)) (Φ (S.vert f 1)) / 2 +
      cross (Φ (S.vert f 1)) (Φ (S.vert f 2)) / 2 + cross (Φ (S.vert f 2)) (Φ (S.vert f 0)) / 2 =
      cross (Φ (S.vert f 1) - Φ (S.vert f 0)) (Φ (S.vert f 2) - Φ (S.vert f 0)) / 2 := by
    simp only [cross_eq, Complex.sub_re, Complex.sub_im]
    ring
  rw [e, hd, hd, abs_div, abs_two]
  exact div_le_div_of_nonneg_right (J.abs_cross_recon_le a ha1 _ _) (by norm_num)

/-! ### The `ℓ¹` norm costs twice the area -/

/-- John frame of the `ℓ¹` norm: the two covectors `(x ± y) / √2`, each with weight `1`. -/
def l1Frame : JohnFrame (Fin 2) where
  c := fun _ => 1
  ξ := ![(1 + Complex.I) / (√2 : ℝ), (1 - Complex.I) / (√2 : ℝ)]
  c_nonneg := fun _ => zero_le_one
  norm_ξ := fun i => by
    have h2 : (0 : ℝ) < √2 := by positivity
    have h1 : ‖(1 : ℂ) + Complex.I‖ = √2 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; norm_num
    have h3 : ‖(1 : ℂ) - Complex.I‖ = √2 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; norm_num
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, norm_div, h1, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos h2]
      exact div_self h2.ne'
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_div, h3,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2]
      exact div_self h2.ne'
  sum_c := by norm_num
  sum_sq := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, add_sq,
      sub_sq, Complex.I_sq]
    push_cast
    ring

/-- **An `ℓ¹` patch costs a Riemannian surface of any genus twice its area.** Suppose that the
boundary values `x + y` and `x - y` of the polygon `P` extend to `1`-Lipschitz functions on `S`.
They do if boundary points are at least as far apart in `S` as in the `ℓ¹` norm. Then
`area S ≥ 2 |P|`. -/
theorem two_mul_abs_polyArea_le_area (m : FlatMetric S) (P : ZMod S.N → ℂ) (u v : V → ℝ)
    (hu : m.OneLipschitz u) (hv : m.OneLipschitz v)
    (hub : ∀ k, u (S.bdry k) = (P k).re + (P k).im)
    (hvb : ∀ k, v (S.bdry k) = (P k).re - (P k).im) : 2 * |polyArea P| ≤ m.area := by
  have h2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h20 : (√2 : ℝ) ≠ 0 := by positivity
  have key := abs_polyArea_le_area m l1Frame (fun k => (√2 : ℝ) * P k) ![u, v]
    (fun i => by fin_cases i <;> simpa) fun i k => by
      fin_cases i
      · simp only [l1Frame, Fin.zero_eta, Matrix.cons_val_zero, hub, map_div₀, map_add, map_one,
          Complex.conj_I, Complex.conj_ofReal]
        rw [show (1 + -Complex.I) / (√2 : ℝ) * ((√2 : ℝ) * P k) = (1 - Complex.I) * P k by
          have : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h20
          field_simp
          ring]
        simp [Complex.mul_re]
      · simp only [l1Frame, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, hvb,
          map_div₀, map_sub, map_one, Complex.conj_I, Complex.conj_ofReal]
        rw [show (1 - -Complex.I) / (√2 : ℝ) * ((√2 : ℝ) * P k) = (1 + Complex.I) * P k by
          have : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h20
          field_simp
          ring]
        simp [Complex.mul_re]
  have e : polyArea (fun k => ((√2 : ℝ) : ℂ) * P k) = 2 * polyArea P := by
    simp only [polyArea, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [cross_eq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    linear_combination ((P k).re * (P (k + 1)).im - (P k).im * (P (k + 1)).re) / 2 * h2
  rwa [e, abs_mul, abs_two] at key

/-! ### The bound is attained by the flat patch -/

/-- One triangle, as an oriented surface. -/
def oneTriangle : OrientedSurface (ZMod 3) where
  Face := Unit
  vert := fun _ => ![0, 1, 2]
  N := 3
  bdry := id
  coherent := fun g _ => by
    have h : ∀ F : ZMod 3 → ℝ, ∑ k : ZMod 3, F k = F 0 + F 1 + F 2 := fun F =>
      Fin.sum_univ_three F
    rw [h]
    simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, id]
    rfl

/-- The flat metric of the inscribed ellipse on a triangular patch `P`. -/
def flatTriangle (P : ZMod 3 → ℂ) : FlatMetric oneTriangle where
  pos := fun _ => ![P 0, P 1, P 2]
  len := fun p q => ‖P p - P q‖
  norm_sub := fun _ i j => by fin_cases i <;> fin_cases j <;> rfl

/-- **Sharpness.** The flat patch attains `abs_polyArea_le_area`, so genus zero is already
optimal. -/
theorem flatTriangle_area (P : ZMod 3 → ℂ) : (flatTriangle P).area = |polyArea P| := by
  have h : ∀ F : ZMod 3 → ℝ, ∑ k : ZMod 3, F k = F 0 + F 1 + F 2 := fun F =>
    Fin.sum_univ_three F
  have e : polyArea P = cross (P 1 - P 0) (P 2 - P 0) / 2 := by
    rw [polyArea, h]
    simp only [cross_eq, Complex.sub_re, Complex.sub_im]
    rw [show (0 : ZMod 3) + 1 = 1 by decide, show (1 : ZMod 3) + 1 = 2 by decide,
      show (2 : ZMod 3) + 1 = 0 by decide]
    ring
  rw [e, abs_div, abs_two]
  exact Finset.sum_singleton _ _

end RiemannianCell

end

end
