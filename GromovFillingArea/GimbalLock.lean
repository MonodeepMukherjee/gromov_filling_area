/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FourierCoverageTopology
public import GromovFillingArea.SU2AreaBound

/-!
# Every filling crosses gimbal lock

Every element of `SU(2)` has Euler angles `(α, β, γ)` (`exists_eq_euler`), but they are not
coordinates where `sin β = 0`. There the first and the third rotation have the same axis, which is
called gimbal lock. This happens on two great circles, `β = 0` and `β = π`. This file shows that
every surface in `SU(2)` with a great circle as boundary meets both of them. So Euler angles are
never coordinates on the whole surface.

## Results

* `exists_injOn_iff`, `injective_fderiv_euler_iff`: the Euler map is injective near `(α, β, γ)`,
  and an immersion at this point, exactly when `sin β ≠ 0`.
* `crosses_gimbal_lock`, **the crossing theorem**. Let `f : S → SU(2)` be a continuous map with a
  great circle as boundary values, such that the boundary circle is not a retract of `S`. Then
  `f S` meets both circles `β = 0` and `β = π`. It even takes every value of `β` in `[0, π]`
  (`exists_eq_euler_of_mem_Icc`).
* `crosses_gimbal_lock_mul`, `not_range_subset_image_euler`: other axes do not help, and no Euler
  chart covers a filling.
* `crosses_gimbal_lock_of_mem_squares`: the crossing theorem for compact surfaces of every genus,
  orientable or not, and loops in Euler angles.
* `crosses_gimbal_lock_of_orientable_surface`: the crossing theorem for compact orientable
  Riemannian surfaces of every genus.
* `exists_eq_greatCircle`: a filling of a great circle meets every great circle.
* `linking_eulerLoop`: the loop `α ↦ (α, β₀, 0)` has linking number `1` with both circles.
  `exists_apply_eq_zero_of_odd_linking` and `exists_apply_eq_zero_of_linking_ne_zero` give
  crossings for loops that are not great circles.

## Proof

In the coordinates `z₁ = cos (β / 2) e^{i (α + γ) / 2}` and `z₂ = sin (β / 2) e^{i (α - γ) / 2}`
the two circles are `z₂ = 0` and `z₁ = 0`. On a great circle each coordinate runs through an
ellipse around `0` or a segment through `0`. If it had no zero on the surface, then the surface
would retract to its boundary circle (`exists_eq_zero`).
-/

open Metric Set Filter Topology Manifold LeftInvariantSU2 LeftInvariantSU2.SU2 SU2Filling
open TopologicalSurfaceFilling (boundaryClass boundaryLoop squares)
open scoped Quaternion Bundle

@[expose] public section

noncomputable section

namespace GimbalLock

/-! ### Euler angles in complex coordinates -/

section Coordinates

variable {A : V3 ≃L[ℝ] V3}

/-- The first complex coordinate of a quaternion, `q.re + q.imK i`. In Euler angles it equals
`cos (β / 2) e^{i (α + γ) / 2}`. -/
def z₁ : ℍ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => ⟨q.re, q.imK⟩
      map_add' := fun a b => by apply Complex.ext <;> simp
      map_smul' := fun c a => by apply Complex.ext <;> simp }

/-- The second complex coordinate of a quaternion, `q.imJ - q.imI i`. In Euler angles it equals
`sin (β / 2) e^{i (α - γ) / 2}`. -/
def z₂ : ℍ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => ⟨q.imJ, -q.imI⟩
      map_add' := fun a b => by
        apply Complex.ext
        · simp
        · simp [add_comm]
      map_smul' := fun c a => by apply Complex.ext <;> simp }

theorem z₁_apply (q : ℍ) : z₁ q = ⟨q.re, q.imK⟩ := rfl

theorem z₂_apply (q : ℍ) : z₂ q = ⟨q.imJ, -q.imI⟩ := rfl

theorem norm_sq_z₁_add (q : SU2 A) : ‖z₁ q‖ ^ 2 + ‖z₂ q‖ ^ 2 = 1 := by
  have h := norm_sq_quaternion (q : ℍ)
  rw [norm_val] at h
  rw [SphericalFilling.norm_sq_re_im, SphericalFilling.norm_sq_re_im, z₁_apply, z₂_apply]
  linear_combination -h

theorem ext_z {p q : SU2 A} (h₁ : z₁ p = z₁ q) (h₂ : z₂ p = z₂ q) : p = q :=
  val_injective (Quaternion.ext _ _ (congrArg Complex.re h₁)
    (neg_injective (congrArg Complex.im h₂)) (congrArg Complex.re h₂) (congrArg Complex.im h₁))

theorem z₁_euler (α β γ : ℝ) : z₁ (euler α β γ : SU2 A) =
    Real.cos (β / 2) * Complex.exp (((α + γ) / 2 : ℝ) * Complex.I) := by
  rw [z₁_apply, val_euler]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem z₂_euler (α β γ : ℝ) : z₂ (euler α β γ : SU2 A) =
    Real.sin (β / 2) * Complex.exp (((α - γ) / 2 : ℝ) * Complex.I) := by
  rw [z₂_apply, val_euler]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    simp

theorem norm_z₂_euler (α β γ : ℝ) : ‖z₂ (euler α β γ : SU2 A)‖ = |Real.sin (β / 2)| := by
  rw [z₂_euler, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- For `0 ≤ β ≤ π` the elements with Euler angle `β` are those with `‖z₂‖ = sin (β / 2)`. -/
theorem exists_eq_euler_iff {q : SU2 A} {β : ℝ} (hβ : β ∈ Icc 0 Real.pi) :
    (∃ α γ, q = euler α β γ) ↔ ‖z₂ q‖ = Real.sin (β / 2) := by
  have hs : 0 ≤ Real.sin (β / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hβ.1])
    (by linarith [hβ.2, Real.pi_pos])
  have hc : 0 ≤ Real.cos (β / 2) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [hβ.1, Real.pi_pos]) (by linarith [hβ.2])
  constructor
  · rintro ⟨α, γ, rfl⟩
    rw [norm_z₂_euler, abs_of_nonneg hs]
  · intro h
    have h1 : ‖z₁ q‖ = Real.cos (β / 2) := by
      refine (sq_eq_sq₀ (norm_nonneg _) hc).1 ?_
      have h2 := norm_sq_z₁_add q
      rw [h] at h2
      linarith [Real.sin_sq_add_cos_sq (β / 2)]
    refine ⟨Complex.arg (z₁ q) + Complex.arg (z₂ q), Complex.arg (z₁ q) - Complex.arg (z₂ q),
      ext_z ?_ ?_⟩
    · rw [z₁_euler, ← h1]
      ring_nf
      exact (Complex.norm_mul_exp_arg_mul_I _).symm
    · rw [z₂_euler, ← h]
      ring_nf
      exact (Complex.norm_mul_exp_arg_mul_I _).symm

/-- Every element of `SU(2)` has Euler angles, with `0 ≤ β ≤ π`. -/
theorem exists_eq_euler (q : SU2 A) : ∃ β ∈ Icc 0 Real.pi, ∃ α γ, q = euler α β γ := by
  have h := norm_sq_z₁_add q
  have h1 : ‖z₂ q‖ ≤ 1 := by nlinarith [sq_nonneg ‖z₁ q‖, norm_nonneg (z₂ q)]
  have h2 := Real.arcsin_nonneg.2 (norm_nonneg (z₂ q))
  have h3 := Real.arcsin_le_pi_div_two ‖z₂ q‖
  refine ⟨2 * Real.arcsin ‖z₂ q‖, ⟨by linarith, by linarith⟩, ?_⟩
  rw [exists_eq_euler_iff ⟨by linarith, by linarith⟩, mul_div_cancel_left₀ _ two_ne_zero,
    Real.sin_arcsin (by linarith [norm_nonneg (z₂ q)]) h1]

/-- The circle `β = 0` is `z₂ = 0`. -/
theorem exists_eq_euler_zero_iff {q : SU2 A} : (∃ α γ, q = euler α 0 γ) ↔ z₂ q = 0 := by
  rw [exists_eq_euler_iff ⟨le_rfl, Real.pi_pos.le⟩, zero_div, Real.sin_zero, norm_eq_zero]

/-- The circle `β = π` is `z₁ = 0`. -/
theorem exists_eq_euler_pi_iff {q : SU2 A} : (∃ α γ, q = euler α Real.pi γ) ↔ z₁ q = 0 := by
  rw [exists_eq_euler_iff ⟨Real.pi_pos.le, le_rfl⟩, Real.sin_pi_div_two, ← norm_eq_zero]
  have h := norm_sq_z₁_add q
  constructor <;> intro h1 <;> rw [h1] at h
  · simpa using h
  · exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by linarith)

/-- The Euler angle `β` is determined up to its sign and multiples of `2π`. -/
theorem cos_eq_of_euler_eq {α β γ α' β' γ' : ℝ}
    (h : (euler α β γ : SU2 A) = euler α' β' γ') : Real.cos β = Real.cos β' := by
  have h1 : |Real.sin (β / 2)| ^ 2 = |Real.sin (β' / 2)| ^ 2 := by
    rw [← norm_z₂_euler (A := A) α β γ, h, norm_z₂_euler]
  rw [sq_abs, sq_abs] at h1
  rw [cos_eq_half, cos_eq_half, h1]

end Coordinates

/-! ### Where the Euler angles degenerate -/

section Degenerate

variable {A : V3 ≃L[ℝ] V3}

/-- Where `sin β = 0`, the angles `α` and `γ` can change without any effect. -/
theorem euler_add_sub (α γ s : ℝ) {β : ℝ} (h : Real.sin β = 0) :
    (euler (α + s) β (γ - s * Real.cos β) : SU2 A) = euler α β γ := by
  have h0 : Real.sin (β / 2) = 0 ∨ Real.cos (β / 2) = 0 := by
    rw [sin_eq_half, mul_assoc] at h
    simpa using h
  have hcos := cos_eq_half β
  have h1 := Real.sin_sq_add_cos_sq (β / 2)
  refine ext_z ?_ ?_
  · rw [z₁_euler, z₁_euler]
    rcases h0 with h0 | h0
    · rw [hcos, h0]
      ring_nf
    · simp [h0]
  · rw [z₂_euler, z₂_euler]
    rcases h0 with h0 | h0
    · simp [h0]
    · rw [h0] at h1
      rw [show Real.cos β = -1 by linarith]
      ring_nf

/-- Numbers in an open interval of length `2π` that differ by a multiple of `2π` are equal. -/
theorem eq_of_eq_add_int_mul {x x' y : ℝ} {k : ℤ} (hx : x ∈ Ioo (y - Real.pi) (y + Real.pi))
    (hx' : x' ∈ Ioo (y - Real.pi) (y + Real.pi)) (h : x = x' + k * (2 * Real.pi)) : x = x' := by
  have h1 : |(k : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [hx.1, hx.2, hx'.1, hx'.2, Real.pi_pos]
  have h2 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  simpa [h2] using h

/-- If `sin β ≠ 0`, then `β` and the element of `SU(2)` determine `α` and `γ` up to multiples of
`2π`. -/
theorem exists_int_of_euler_eq {α β γ α' γ' : ℝ} (h : Real.sin β ≠ 0)
    (he : (euler α β γ : SU2 A) = euler α' β γ') :
    ∃ m n : ℤ, α = α' + m * (2 * Real.pi) ∧ γ = γ' + n * (2 * Real.pi) := by
  rw [sin_eq_half, mul_assoc, mul_ne_zero_iff, mul_ne_zero_iff] at h
  have h1 := congrArg (fun q : SU2 A => z₁ q) he
  have h2 := congrArg (fun q : SU2 A => z₂ q) he
  simp only [z₁_euler, z₂_euler] at h1 h2
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    (Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h.2.2) h1))
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1
    (Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h.2.1) h2))
  exact ⟨m + n, m - n, by push_cast; linarith, by push_cast; linarith⟩

/-- **The Euler angles are coordinates near `(α, β, γ)` exactly when `sin β ≠ 0`.** -/
theorem exists_injOn_iff {a : ℝ × ℝ × ℝ} :
    (∃ U ∈ 𝓝 a, InjOn (fun a : ℝ × ℝ × ℝ => (euler a.1 a.2.1 a.2.2 : SU2 A)) U) ↔
      Real.sin a.2.1 ≠ 0 := by
  obtain ⟨α, β, γ⟩ := a
  constructor
  · rintro ⟨U, hU, hinj⟩ h
    have hc : Continuous fun s : ℝ => (α + s, β, γ - s * Real.cos β) := by fun_prop
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), (α + s, β, γ - s * Real.cos β) ∈ U :=
      (hc.tendsto' 0 (α, β, γ) (by simp)).eventually hU |>.filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hs, hs0⟩ := (h1.and self_mem_nhdsWithin).exists
    have h2 := hinj hs (mem_of_mem_nhds hU) (euler_add_sub α γ s h)
    exact hs0 (by simpa using congrArg Prod.fst h2)
  · intro h
    -- near `β` the cosine is injective and the sine does not vanish
    have h1 : Real.sin β ≠ 0 := h
    have hV := ((Real.hasStrictDerivAt_cos β).eventually_left_inverse (neg_ne_zero.2 h1)).and
      (Real.continuous_sin.continuousAt.eventually_ne h1)
    have hI : ∀ x : ℝ, Ioo (x - Real.pi) (x + Real.pi) ∈ 𝓝 x := fun x =>
      Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    refine ⟨Ioo (α - Real.pi) (α + Real.pi) ×ˢ _ ×ˢ Ioo (γ - Real.pi) (γ + Real.pi),
      prod_mem_nhds (hI α) (prod_mem_nhds hV (hI γ)), ?_⟩
    rintro ⟨a, b, c⟩ ⟨ha, ⟨hb, hb0⟩, hc⟩ ⟨a', b', c'⟩ ⟨ha', ⟨hb', -⟩, hc'⟩ he
    have he : (euler a b c : SU2 A) = euler a' b' c' := he
    obtain rfl : b = b' := hb.symm.trans ((congrArg _ (cos_eq_of_euler_eq he)).trans hb')
    obtain ⟨m, n, hm, hn⟩ := exists_int_of_euler_eq hb0 he
    exact Prod.ext (eq_of_eq_add_int_mul ha ha' hm)
      (Prod.ext rfl (eq_of_eq_add_int_mul hc hc' hn))

theorem differentiable_euler :
    Differentiable ℝ (fun a : ℝ × ℝ × ℝ => ((euler a.1 a.2.1 a.2.2 : SU2 A) : ℍ)) := by
  have h : ContDiff ℝ 1 (fun a : ℝ × ℝ × ℝ => ((euler a.1 a.2.1 a.2.2 : SU2 A) : ℍ)) :=
    ((contDiff_expQ.comp (contDiff_fst.div_const 2)).mul
      (contDiff_expQ.comp (contDiff_snd.fst.div_const 2))).mul
        (contDiff_expQ.comp (contDiff_snd.snd.div_const 2))
  exact h.differentiable one_ne_zero

/-- The derivative of the Euler map. -/
theorem fderiv_euler_apply (α β γ x y z : ℝ) :
    fderiv ℝ (fun a : ℝ × ℝ × ℝ => ((euler a.1 a.2.1 a.2.2 : SU2 A) : ℍ)) (α, β, γ) (x, y, z) =
      (euler α β γ : SU2 A) * ofVec !₂[(Real.sin γ * y - Real.sin β * Real.cos γ * x) / 2,
        (Real.cos γ * y + Real.sin β * Real.sin γ * x) / 2, (z + Real.cos β * x) / 2] := by
  have hl : ∀ u v : ℝ, HasDerivAt (fun s : ℝ => u + s * v) v 0 := fun u v => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add u
  have h1 := hasDerivAt_euler (A := A) (hl α x) (hl β y) (hl γ z)
  have h2 : HasDerivAt (fun s : ℝ => (α + s * x, β + s * y, γ + s * z)) (x, y, z) 0 :=
    (hl α x).prodMk ((hl β y).prodMk (hl γ z))
  have h3 := (differentiable_euler (A := A) (α, β, γ)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2
    (by simp)
  simpa using h3.unique h1

/-- **The Euler map is an immersion at `(α, β, γ)` exactly when `sin β ≠ 0`.** -/
theorem injective_fderiv_euler_iff {a : ℝ × ℝ × ℝ} :
    Function.Injective (fderiv ℝ (fun a : ℝ × ℝ × ℝ => ((euler a.1 a.2.1 a.2.2 : SU2 A) : ℍ)) a) ↔
      Real.sin a.2.1 ≠ 0 := by
  obtain ⟨α, β, γ⟩ := a
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h h0
    have h0 : Real.sin β = 0 := h0
    have h1 := h (1, 0, -Real.cos β) (by
      rw [fderiv_euler_apply, h0]
      ext <;> simp)
    simpa using congrArg Prod.fst h1
  · rintro h ⟨x, y, z⟩ h0
    have h1 : Real.sin β ≠ 0 := h
    rw [fderiv_euler_apply, mul_eq_zero,
      or_iff_right (norm_ne_zero_iff.1 (by rw [norm_val]; exact one_ne_zero))] at h0
    have e0 : (Real.sin γ * y - Real.sin β * Real.cos γ * x) / 2 = 0 :=
      congrArg QuaternionAlgebra.imI h0
    have e1 : (Real.cos γ * y + Real.sin β * Real.sin γ * x) / 2 = 0 :=
      congrArg QuaternionAlgebra.imJ h0
    have e2 : (z + Real.cos β * x) / 2 = 0 := congrArg QuaternionAlgebra.imK h0
    have h2 := Real.sin_sq_add_cos_sq γ
    have hx : x = 0 := by
      refine (mul_eq_zero_iff_left h1).1 ?_
      linear_combination 2 * Real.sin γ * e1 - 2 * Real.cos γ * e0 - Real.sin β * x * h2
    have hy : y = 0 := by
      linear_combination 2 * Real.sin γ * e0 + 2 * Real.cos γ * e1 - y * h2
    rw [hx] at e2
    simp [hx, hy, show z = 0 by linarith]

end Degenerate

/-! ### Fillings of great circles -/

section Planar

variable {S : Type*} [TopologicalSpace S] {ι : Circle2Pi → S}

/-- If `a` and `b` are parallel, then `cos t • a + sin t • b` vanishes for some `t`. -/
theorem exists_cos_smul_add_sin_smul_eq_zero {a b : ℂ} (h : a.re * b.im - a.im * b.re = 0) :
    ∃ t : ℝ, Real.cos t • a + Real.sin t • b = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, by simp⟩
  · set z : ℂ := ⟨-(a.re * b.re + a.im * b.im), a.re ^ 2 + a.im ^ 2⟩ with hz
    have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 => by
      have h1 : a.re ^ 2 + a.im ^ 2 = 0 := congrArg Complex.im h0
      rw [← SphericalFilling.norm_sq_re_im] at h1
      exact ha (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))
    refine ⟨Complex.arg z, (smul_eq_zero.1 ?_).resolve_left hz0⟩
    rw [smul_add, smul_smul, smul_smul, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    apply Complex.ext <;>
      simp only [hz, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul, Complex.zero_re, Complex.zero_im]
    · linear_combination -a.im * h
    · linear_combination a.re * h

/-- Let `ι` be a circle in a space `S` that is not a retract of `S`. A continuous map `S → ℂ` with
boundary values `cos t • a + sin t • b`, an ellipse around `0` or a segment through `0`, has a
zero. -/
theorem exists_eq_zero {g : S → ℂ} (hg : Continuous g) {a b : ℂ}
    (hb : ∀ t : ℝ, g (ι (t : Circle2Pi)) = Real.cos t • a + Real.sin t • b)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) : ∃ s, g s = 0 := by
  rcases eq_or_ne (a.re * b.im - a.im * b.re) 0 with hd | hd
  · obtain ⟨t, ht⟩ := exists_cos_smul_add_sin_smul_eq_zero hd
    exact ⟨ι (t : Circle2Pi), by rw [hb, ht]⟩
  · -- a linear change of the plane turns the ellipse into the unit circle
    set d := a.re * b.im - a.im * b.re with hd'
    set h : ℂ → ℂ := fun w => ⟨(b.im * w.re - b.re * w.im) / d, (a.re * w.im - a.im * w.re) / d⟩
      with hh
    have hc : Continuous fun s => h (g s) := by
      refine Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ ?_) <;> fun_prop
    have h1 : ∀ θ, h (g (ι θ)) = SphericalFilling.circleHomeo θ := fun θ => by
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
      refine Eq.trans ?_ (SphericalFilling.circleHomeo_coe t).symm
      have hb' : g (ι (QuotientAddGroup.mk t)) = _ := hb t
      rw [hb']
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re]
        simp only [hh, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
          smul_eq_mul]
        rw [div_eq_iff hd, hd']
        ring
      · rw [Complex.exp_ofReal_mul_I_im]
        simp only [hh, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
          smul_eq_mul]
        rw [div_eq_iff hd, hd']
        ring
    obtain ⟨s, hs⟩ := SU2AreaBound.ball_subset_range hc h1 hr (mem_ball_self one_pos)
    have e1 : (b.im * (g s).re - b.re * (g s).im) / d = 0 := congrArg Complex.re hs
    have e2 : (a.re * (g s).im - a.im * (g s).re) / d = 0 := congrArg Complex.im hs
    rw [div_eq_zero_iff, or_iff_left hd] at e1 e2
    refine ⟨s, Complex.ext ((mul_eq_zero_iff_left hd).1 ?_) ((mul_eq_zero_iff_left hd).1 ?_)⟩
    · rw [hd']
      linear_combination a.re * e1 + b.re * e2
    · rw [hd']
      linear_combination a.im * e1 + b.im * e2

end Planar

section Crossing

variable {A : V3 ≃L[ℝ] V3} {S : Type*} [TopologicalSpace S] {ι : Circle2Pi → S} {f : S → SU2 A}
  {e₁ e₂ : ℍ}

/-- A linear map from `ℍ` to `ℂ` has a zero on every filling of a great circle. If the map is onto,
its zeros in `SU(2)` form a great circle. -/
theorem exists_apply_eq_zero (P : ℍ →L[ℝ] ℂ) (hf : Continuous f)
    (hbd : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) : ∃ s, P (f s) = 0 :=
  exists_eq_zero (P.continuous.comp (continuous_val.comp hf))
    (fun t => by rw [hbd, map_add, map_smul, map_smul]) hr

/-- The zero of `exists_apply_eq_zero` can be found in every clopen set that contains the loop. -/
theorem exists_mem_apply_eq_zero (P : ℍ →L[ℝ] ℂ) (hf : Continuous f)
    (hbd : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) {T : Set S} (hT : IsClopen T)
    (hιT : ∀ θ, ι θ ∈ T) : ∃ s ∈ T, P (f s) = 0 := by
  classical
  have hc : Continuous (T.piecewise f fun _ => f (ι 0)) :=
    hf.piecewise (by simp [hT.frontier_eq]) continuous_const
  obtain ⟨s, hs⟩ := exists_apply_eq_zero P hc
    (fun t => by rw [piecewise_eq_of_mem _ _ _ (hιT _), hbd]) hr
  by_cases h : s ∈ T
  · exact ⟨s, h, by rwa [piecewise_eq_of_mem _ _ _ h] at hs⟩
  · exact ⟨ι 0, hιT 0, by rwa [piecewise_eq_of_notMem _ _ _ h] at hs⟩

/-! ### Every filling crosses gimbal lock -/

/-- **A filling takes every value of the Euler angle `β` in `[0, π]`.** -/
theorem exists_eq_euler_of_mem_Icc (hf : Continuous f)
    (hbd : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) {β : ℝ}
    (hβ : β ∈ Icc 0 Real.pi) : ∃ s α γ, f s = euler α β γ := by
  simp only [exists_eq_euler_iff hβ]
  by_contra! h0
  have hc : Continuous fun s => ‖z₂ (f s)‖ := (z₂.continuous.comp (continuous_val.comp hf)).norm
  -- the loop stays on one side of the missed value
  have hl : Continuous fun t : ℝ => ‖z₂ (f (ι (t : Circle2Pi)))‖ := by
    simp only [hbd]
    fun_prop
  have hside : (∀ θ, ‖z₂ (f (ι θ))‖ < Real.sin (β / 2)) ∨
      ∀ θ, Real.sin (β / 2) < ‖z₂ (f (ι θ))‖ := by
    by_contra! h
    obtain ⟨⟨θ, h1⟩, φ, h2⟩ := h
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective φ
    obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hl ⟨u, h2⟩ ⟨t, h1⟩
    exact h0 _ hx
  -- so one of the two circles is missed on the clopen part of the surface next to the loop
  rcases hside with h | h
  · obtain ⟨s, hs, h1⟩ := exists_mem_apply_eq_zero z₁ hf hbd hr
      (T := {s | ‖z₂ (f s)‖ < Real.sin (β / 2)})
      ⟨by simpa only [(h0 _).le_iff_lt] using
        isClosed_le hc (continuous_const (y := Real.sin (β / 2))),
        isOpen_lt hc continuous_const⟩ h
    have h2 := norm_sq_z₁_add (f s)
    have h3 : ‖z₂ (f s)‖ < Real.sin (β / 2) := hs
    rw [h1, norm_zero] at h2
    nlinarith [Real.sin_le_one (β / 2), norm_nonneg (z₂ (f s))]
  · obtain ⟨s, hs, h1⟩ := exists_mem_apply_eq_zero z₂ hf hbd hr
      (T := {s | Real.sin (β / 2) < ‖z₂ (f s)‖})
      ⟨by simpa only [(h0 _).symm.le_iff_lt] using
        isClosed_le (continuous_const (y := Real.sin (β / 2))) hc,
        isOpen_lt continuous_const hc⟩ h
    have h3 : Real.sin (β / 2) < ‖z₂ (f s)‖ := hs
    rw [h1, norm_zero] at h3
    exact h3.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hβ.1])
      (by linarith [hβ.2, Real.pi_pos]))

/-- **Every filling crosses gimbal lock.** Let `S` be a space and `ι` a circle in `S` that is not a
retract of `S`. Let `f : S → SU(2)` be continuous, with a great circle as boundary values. Then
`f S` meets both circles `β = 0` and `β = π`, where the Euler angles are not coordinates. -/
theorem crosses_gimbal_lock (hf : Continuous f)
    (hbd : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) :
    (∃ s α γ, f s = euler α 0 γ) ∧ ∃ s α γ, f s = euler α Real.pi γ :=
  ⟨exists_eq_euler_of_mem_Icc hf hbd hr ⟨le_rfl, Real.pi_pos.le⟩,
    exists_eq_euler_of_mem_Icc hf hbd hr ⟨Real.pi_pos.le, le_rfl⟩⟩

/-- **Other axes do not help.** The factors `p` and `q` rotate the axes of the fixed frame and of
the moving frame. Every filling crosses gimbal lock for the new axes too. -/
theorem crosses_gimbal_lock_mul (p q : SU2 A) (hf : Continuous f)
    (hbd : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) :
    (∃ s α γ, f s = p * euler α 0 γ * q) ∧ ∃ s α γ, f s = p * euler α Real.pi γ * q := by
  have h := crosses_gimbal_lock (f := fun s => p⁻¹ * f s * q⁻¹)
    (e₁ := ((p⁻¹ : SU2 A) : ℍ) * e₁ * ((q⁻¹ : SU2 A) : ℍ))
    (e₂ := ((p⁻¹ : SU2 A) : ℍ) * e₂ * ((q⁻¹ : SU2 A) : ℍ)) (by fun_prop)
    (fun t => by
      rw [val_mul, val_mul, hbd, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
        smul_mul_assoc]) hr
  refine h.imp ?_ ?_ <;>
  · rintro ⟨s, α, γ, h1⟩
    exact ⟨s, α, γ, by rw [← h1]; group⟩

/-- Some point of the filling is in gimbal lock, whichever Euler angles are chosen for it. -/
theorem exists_forall_sin_eq_zero (p q : SU2 A) (hf : Continuous f)
    (hbd : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) :
    ∃ s, ∀ α β γ, f s = p * euler α β γ * q → Real.sin β = 0 := by
  obtain ⟨⟨s, α₀, γ₀, hs⟩, -⟩ := crosses_gimbal_lock_mul p q hf hbd hr
  refine ⟨s, fun α β γ h => ?_⟩
  have h1 : (euler α β γ : SU2 A) = euler α₀ 0 γ₀ := by simpa [hs] using h.symm
  have h2 := Real.sin_sq_add_cos_sq β
  rw [cos_eq_of_euler_eq h1, Real.cos_zero] at h2
  simpa using h2

/-- **No Euler chart covers a filling,** whatever the axes. An Euler chart is an open set `U` of
angles on which the Euler map is injective. -/
theorem not_range_subset_image_euler (p q : SU2 A) (hf : Continuous f)
    (hbd : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hinj : InjOn (fun a : ℝ × ℝ × ℝ => (euler a.1 a.2.1 a.2.2 : SU2 A)) U) :
    ¬ range f ⊆ (fun a : ℝ × ℝ × ℝ => p * euler a.1 a.2.1 a.2.2 * q) '' U := by
  intro h
  obtain ⟨s, hs⟩ := exists_forall_sin_eq_zero p q hf hbd hr
  obtain ⟨a, ha, h1⟩ := h ⟨s, rfl⟩
  exact exists_injOn_iff.1 ⟨U, hU.mem_nhds ha, hinj⟩ (hs _ _ _ h1.symm)

/-- The hypotheses of `crosses_gimbal_lock` are satisfiable: they hold for great hemispheres. -/
theorem crosses_gimbal_lock_hemisphere (x : SU2 A) {u w : V3} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (huw : inner ℝ u w = 0) :
    (∃ s α γ, hemisphere x hu hw huw s = euler α 0 γ) ∧
      ∃ s α γ, hemisphere x hu hw huw s = euler α Real.pi γ :=
  crosses_gimbal_lock (ι := Hemisphere.ι) (continuous_hemisphere x hu hw huw)
    (fun t => by rw [hemisphere_ι, val_greatCircle_coe])
    Hemisphere.hemiIsometricFilling.no_boundary_retraction

/-! ### Every great circle -/

theorem linearIndependent_pair (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) :
    LinearIndependent ℝ ![(x : ℍ), (x : ℍ) * ofVec u] := by
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h1 := congrArg (inner ℝ (x : ℍ)) h
  have h2 := congrArg (inner ℝ ((x : ℍ) * ofVec u)) h
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_zero_right,
    inner_mul_ofVec, real_inner_self_eq_norm_sq, norm_val] at h1
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_zero_right,
    real_inner_comm, inner_mul_ofVec, real_inner_self_eq_norm_sq, norm_mul_ofVec _ hu] at h2
  constructor <;> linarith

/-- The points of `SU(2)` in the plane of a great circle lie on the great circle. -/
theorem exists_eq_greatCircle_of_mem_span (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) {q : SU2 A}
    (hq : (q : ℍ) ∈ Submodule.span ℝ (range ![(x : ℍ), (x : ℍ) * ofVec u])) :
    ∃ θ, q = greatCircle x hu θ := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hq
  rw [Fin.sum_univ_two] at hc
  have hc : c 0 • (x : ℍ) + c 1 • ((x : ℍ) * ofVec u) = q := hc
  have hn : ‖(⟨c 0, c 1⟩ : ℂ)‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    have h3 := norm_add_sq_real (c 0 • (x : ℍ)) (c 1 • ((x : ℍ) * ofVec u))
    rw [hc, norm_val, real_inner_smul_left, real_inner_smul_right, inner_mul_ofVec, norm_smul,
      norm_smul, norm_val, norm_mul_ofVec _ hu, Real.norm_eq_abs, Real.norm_eq_abs] at h3
    rw [SphericalFilling.norm_sq_re_im, ← sq_abs (c 0), ← sq_abs (c 1)]
    linarith
  have hcos := Complex.norm_mul_cos_arg ⟨c 0, c 1⟩
  have hsin := Complex.norm_mul_sin_arg ⟨c 0, c 1⟩
  rw [hn, one_mul] at hcos hsin
  refine ⟨((Complex.arg ⟨c 0, c 1⟩ : ℝ) : Circle2Pi), val_injective ?_⟩
  rw [val_greatCircle_coe, hcos, hsin, ← hc]

/-- **A filling of a great circle meets every great circle.** -/
theorem exists_eq_greatCircle (x : SU2 A) {u : V3} (hu : ‖u‖ = 1) (hf : Continuous f)
    (hbd : ∀ t : ℝ, (f (ι (t : Circle2Pi)) : ℍ) = Real.cos t • e₁ + Real.sin t • e₂)
    (hr : ¬ ∃ r : S → Circle2Pi, Continuous r ∧ ∀ θ, r (ι θ) = θ) :
    ∃ s θ, f s = greatCircle x hu θ := by
  -- apply `exists_apply_eq_zero` to the projection along the plane of the great circle
  set K : Submodule ℝ ℍ := Submodule.span ℝ (range ![(x : ℍ), (x : ℍ) * ofVec u]) with hK
  have h1 : Module.finrank ℝ Kᗮ = Module.finrank ℝ ℂ := by
    have h2 := K.finrank_add_finrank_orthogonal
    rw [hK, finrank_span_eq_card (linearIndependent_pair x hu), ← hK, Quaternion.finrank_eq_four,
      Fintype.card_fin] at h2
    rw [Complex.finrank_real_complex]
    omega
  let e : Kᗮ ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq h1
  obtain ⟨s, hs⟩ := exists_apply_eq_zero ((e : Kᗮ →L[ℝ] ℂ) ∘L Kᗮ.orthogonalProjectionOnto)
    hf hbd hr
  refine ⟨s, exists_eq_greatCircle_of_mem_span x hu ?_⟩
  rw [← hK, ← K.orthogonal_orthogonal, ← Submodule.orthogonalProjectionOnto_eq_zero_iff]
  exact e.map_eq_zero_iff.1 hs

end Crossing

/-! ### Winding numbers and linking numbers -/

section Linking

variable {A : V3 ≃L[ℝ] V3} {S : Type*} [TopologicalSpace S] {ι : Circle2Pi → S} {g : S → ℂ}

/-- The argument of a nonzero complex number depends continuously on it, modulo `2π`. -/
theorem continuous_arg (hg : Continuous g) (h0 : ∀ s, g s ≠ 0) :
    Continuous fun s => ((Complex.arg (g s) : ℝ) : Circle2Pi) :=
  continuous_iff_continuousAt.2 fun s =>
    (Complex.continuousAt_arg_coe_angle (h0 s)).comp hg.continuousAt

theorem arg_mul_exp {a : ℂ} (ha : a ≠ 0) (t : ℝ) :
    ((Complex.arg (a * Complex.exp (t * Complex.I)) : ℝ) : Circle2Pi) =
      ((Complex.arg a + t : ℝ) : Circle2Pi) := by
  have h1 : ((Complex.arg (Complex.exp (t * Complex.I)) : ℝ) : Real.Angle) = t := by
    have h := Complex.arg_cos_add_sin_mul_I_coe_angle (t : Real.Angle)
    rwa [Real.Angle.cos_coe, Real.Angle.sin_coe, Complex.ofReal_cos, Complex.ofReal_sin,
      ← Complex.exp_mul_I] at h
  have h2 := Complex.arg_mul_coe_angle ha (Complex.exp_ne_zero (t * Complex.I))
  rw [h1] at h2
  exact h2

open Classical in
/-- The winding number around `0` of a continuous loop in `ℂ ∖ {0}`. For all other maps it is
defined as `0`. -/
def winding (c : Circle2Pi → ℂ) : ℤ :=
  if h : Continuous c ∧ ∀ θ, c θ ≠ 0 then
    AddCircle.windingNumber (boundaryClass _ (continuous_arg h.1 h.2))
  else 0

/-- The loop `t ↦ a e^{it}` with `a ≠ 0` winds once around `0`. -/
theorem winding_mul_exp {a : ℂ} (ha : a ≠ 0) {c : Circle2Pi → ℂ}
    (hc : ∀ t : ℝ, c (t : Circle2Pi) = a * Complex.exp (t * Complex.I)) : winding c = 1 := by
  have h : Continuous c ∧ ∀ θ, c θ ≠ 0 := by
    have h1 : c = fun θ => a * SphericalFilling.circleHomeo θ := funext fun θ => by
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
      exact (hc t).trans (congrArg (a * ·) (SphericalFilling.circleHomeo_coe t).symm)
    refine ⟨?_, fun θ => ?_⟩
    · rw [h1]
      exact continuous_const.mul
        (continuous_subtype_val.comp SphericalFilling.circleHomeo.continuous)
    · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
      exact (hc t).trans_ne (mul_ne_zero ha (Complex.exp_ne_zero _))
  rw [winding, dite_eq_left h]
  let f : C(unitInterval, ℝ) := ⟨fun t => Complex.arg a + 2 * Real.pi * t, by fun_prop⟩
  have h2 := AddCircle.windingNumber_eq_div
    (boundaryLoop _ (continuous_arg h.1 h.2)) f (funext fun t =>
      (arg_mul_exp ha (2 * Real.pi * t)).symm.trans
        (congrArg (fun z => ((Complex.arg z : ℝ) : Circle2Pi)) (hc _).symm))
  have h3 : (f 1 - f 0) / (2 * Real.pi) = 1 := by
    change (Complex.arg a + 2 * Real.pi * ((1 : unitInterval) : ℝ) -
      (Complex.arg a + 2 * Real.pi * ((0 : unitInterval) : ℝ))) / (2 * Real.pi) = 1
    simp [Real.pi_ne_zero]
  rw [h3] at h2
  exact_mod_cast h2

theorem winding_comp (hg : Continuous g) (h0 : ∀ s, g s ≠ 0) (hι : Continuous ι) :
    winding (g ∘ ι) = AddCircle.windingNumber
      (FundamentalGroup.map ⟨_, continuous_arg hg h0⟩ (ι 0) (boundaryClass ι hι)) := by
  rw [winding, dite_eq_left ⟨hg.comp hι, fun θ => h0 (ι θ)⟩]
  rfl

/-- **The linking number** of a loop `c` in `SU(2)` with the great circle `P = 0`, where `P` is a
linear map from `ℍ` onto `ℂ`. For each `φ` the points `q` with `P q ∈ [0, ∞) e^{iφ}` form a
hemisphere with boundary `P = 0`. The linking number counts with signs how often the loop passes
through it, and this is the winding number of `P ∘ c` around `0`. If the loop meets the great
circle, then `linking P c` is defined as `0`. -/
def linking (P : ℍ →L[ℝ] ℂ) (c : Circle2Pi → SU2 A) : ℤ := winding fun θ => P (c θ)

/-- **The loop `α ↦ (α, β₀, 0)` has linking number `1` with both circles `β = 0` and `β = π`,**
unless it lies on one of them. The circles are `z₂ = 0` and `z₁ = 0`, see
`exists_eq_euler_zero_iff` and `exists_eq_euler_pi_iff`. -/
theorem linking_eulerLoop {β₀ : ℝ} (hβ : Real.sin β₀ ≠ 0) :
    linking z₂ (eulerLoop β₀ : Circle2Pi → SU2 A) = 1 ∧
      linking z₁ (eulerLoop β₀ : Circle2Pi → SU2 A) = 1 := by
  rw [sin_eq_half, mul_assoc, mul_ne_zero_iff, mul_ne_zero_iff] at hβ
  constructor
  · refine winding_mul_exp (Complex.ofReal_ne_zero.2 hβ.2.1) fun t => ?_
    rw [eulerLoop_coe, z₂_euler, sub_zero, mul_div_cancel_left₀ _ two_ne_zero]
  · refine winding_mul_exp (Complex.ofReal_ne_zero.2 hβ.2.2) fun t => ?_
    rw [eulerLoop_coe, z₁_euler, add_zero, mul_div_cancel_left₀ _ two_ne_zero]

variable {f : S → SU2 A}

/-- **An odd linking number forces a crossing.** Let `S` be a compact surface with boundary circle
`ι`, orientable or not. Its boundary is a product of commutators or of squares in the fundamental
group (see `TopologicalSurfaceFilling`), which is all that the proof uses. Let `f : S → SU(2)` be
continuous. If the loop `f ∘ ι` has an odd linking number with a great circle `P = 0`, then `f S`
meets this great circle. -/
theorem exists_apply_eq_zero_of_odd_linking (P : ℍ →L[ℝ] ℂ) (hf : Continuous f)
    (hι : Continuous ι) (hrel : boundaryClass ι hι ∈ squares (FundamentalGroup S (ι 0)))
    (h : Odd (linking P (f ∘ ι))) : ∃ s, P (f s) = 0 := by
  by_contra! h0
  have h1 := winding_comp (P.continuous.comp (continuous_val.comp hf)) h0 hι
  rw [linking, show (fun θ => P ((f ∘ ι) θ)) = (P ∘ val ∘ f) ∘ ι from rfl, h1] at h
  exact Int.not_even_iff_odd.2 h
    (GromovFillingArea.FourierCoverage.even_windingNumber_map_boundaryClass ι hι hrel _)

/-- **On orientable surfaces every nonzero linking number forces a crossing.** The boundary of such
a surface is a product of commutators in the fundamental group, which is all that the proof
uses. -/
theorem exists_apply_eq_zero_of_linking_ne_zero (P : ℍ →L[ℝ] ℂ) (hf : Continuous f)
    (hι : Continuous ι) (hrel : boundaryClass ι hι ∈ commutator (FundamentalGroup S (ι 0)))
    (h : linking P (f ∘ ι) ≠ 0) : ∃ s, P (f s) = 0 := by
  by_contra! h0
  have hg := P.continuous.comp (continuous_val.comp hf)
  have h1 := winding_comp hg h0 hι
  rw [linking, show (fun θ => P ((f ∘ ι) θ)) = (P ∘ val ∘ f) ∘ ι from rfl, h1] at h
  have h2 := Group.Abelianization.commutator_le_ker
    ((AddCircle.windingNumberIso (p := 2 * Real.pi) _).toMonoidHom.comp
      (FundamentalGroup.map ⟨_, continuous_arg hg h0⟩ (ι 0))) hrel
  exact h (congrArg Multiplicative.toAdd h2)

end Linking

/-! ### Surfaces of every genus -/

section Surfaces

variable {A : V3 ≃L[ℝ] V3} {β₀ : ℝ}

/-- The loop `α ↦ (α, β₀, 0)` is a great circle. -/
theorem val_euler_two_mul (β₀ t : ℝ) : ((euler (2 * t) β₀ 0 : SU2 A) : ℍ) =
    Real.cos t • ((euler 0 β₀ 0 : SU2 A) : ℍ) +
      Real.sin t • (((euler 0 β₀ 0 : SU2 A) : ℍ) * ofVec (loopDir β₀)) := by
  rw [← eulerLoop_coe, eulerLoop, val_greatCircle_coe]

/-- **Every filling crosses gimbal lock, in every genus.** Let `S` be a compact surface with
boundary circle `ι`, of any genus, orientable or not. Its boundary is a product of commutators or
of squares in the fundamental group (see `TopologicalSurfaceFilling`), which is all that the proof
uses. Let `f : S → SU(2)` be continuous, with the loop `α ↦ (α, β₀, 0)` as boundary values. Then
`f S` meets both circles `β = 0` and `β = π`. -/
theorem crosses_gimbal_lock_of_mem_squares {S : Type*} [TopologicalSpace S] {f : S → SU2 A}
    (hf : Continuous f) (ι : Circle2Pi → S) (hι : Continuous ι)
    (hbd : ∀ t : ℝ, f (ι (t : Circle2Pi)) = euler (2 * t) β₀ 0)
    (hrel : boundaryClass ι hι ∈ squares (FundamentalGroup S (ι 0))) :
    (∃ s α γ, f s = euler α 0 γ) ∧ ∃ s α γ, f s = euler α Real.pi γ :=
  crosses_gimbal_lock hf (fun t => by rw [hbd, val_euler_two_mul])
    (TopologicalSurfaceFilling.no_retraction_of_mem_squares ι hι hrel)

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) 1 M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡∂ 2) x)]
  [IsRiemannianManifold (𝓡∂ 2) M] {ι : Circle2Pi → M}

/-- **Every orientable filling crosses gimbal lock.** Let `M` be a compact orientable `C¹` surface
of any genus with a continuous Riemannian metric, whose boundary is an isometric copy of the circle
of length `2π`. Let `f : M → SU(2)` be continuous, with the loop `α ↦ (α, β₀, 0)` as boundary
values. Then `f M` meets both circles `β = 0` and `β = π`. -/
theorem crosses_gimbal_lock_of_orientable_surface (hor : SurfaceOrientation.IsOrientable M)
    (hι : Isometry ι) (hbd : (𝓡∂ 2).boundary M = range ι) {f : M → SU2 A} (hf : Continuous f)
    (hc : ∀ t : ℝ, f (ι (t : Circle2Pi)) = euler (2 * t) β₀ 0) :
    (∃ s α γ, f s = euler α 0 γ) ∧ ∃ s α γ, f s = euler α Real.pi γ :=
  crosses_gimbal_lock hf (fun t => by rw [hc, val_euler_two_mul])
    (OrientableSurface.no_retraction hor hι hbd)

/-- **No Euler chart covers an orientable filling,** whatever the axes. -/
theorem not_range_subset_image_euler_of_orientable_surface
    (hor : SurfaceOrientation.IsOrientable M) (hι : Isometry ι)
    (hbd : (𝓡∂ 2).boundary M = range ι) {f : M → SU2 A} (hf : Continuous f)
    (hc : ∀ t : ℝ, f (ι (t : Circle2Pi)) = euler (2 * t) β₀ 0) (p q : SU2 A)
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hinj : InjOn (fun a : ℝ × ℝ × ℝ => (euler a.1 a.2.1 a.2.2 : SU2 A)) U) :
    ¬ range f ⊆ (fun a : ℝ × ℝ × ℝ => p * euler a.1 a.2.1 a.2.2 * q) '' U :=
  not_range_subset_image_euler p q hf (fun t => by rw [hc, val_euler_two_mul])
    (OrientableSurface.no_retraction hor hι hbd) hU hinj

end Surfaces

end GimbalLock

end

end
