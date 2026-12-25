/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PlanarDirOrder
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The disk automorphism moving an interior point to the centre

`mob x z = (z - x) / (1 - x̄ z)` for `‖x‖ < 1`.

* `norm_sq_identity`: `‖1 - x̄z‖² - ‖z - x‖² = (1 - ‖x‖²)(1 - ‖z‖²)`, so `mob x` keeps the
  open disk and the unit circle.
* `mob_injective`, `mob_self`, `tendsto_dir_mob`: arcs from `x` go to arcs from `0` with the
  same initial direction.
* `boundary lift`: `mob x (e^{iθ}) = e^{iΘ(θ)}` with `Θ θ = θ + 2 arg (1 - x e^{-iθ})`
  continuous, strictly increasing and `Θ (θ + 2π) = Θ θ + 2π`, so the boundary cyclic order is
  kept.
* `dir_order_at`: `PlanarDirOrder.dir_order` for arcs starting at any interior point.
-/

open Set Filter Topology Complex Real

@[expose] public section

noncomputable section

namespace PlanarMobius

/-- The disk automorphism sending `x` to `0`. -/
def mob (x z : ℂ) : ℂ := (z - x) / (1 - (starRingEnd ℂ) x * z)

theorem norm_conj_mul_lt {x z : ℂ} (hx : ‖x‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖(starRingEnd ℂ) x * z‖ < 1 := by
  rw [norm_mul, norm_conj]
  calc ‖x‖ * ‖z‖ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    _ < 1 := by linarith

theorem denom_ne_zero {x z : ℂ} (hx : ‖x‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - (starRingEnd ℂ) x * z ≠ 0 := by
  intro h
  have := norm_conj_mul_lt hx hz
  have h' : (starRingEnd ℂ) x * z = 1 := (sub_eq_zero.1 h).symm
  rw [h'] at this
  simp at this

theorem norm_sq_identity (x z : ℂ) :
    ‖1 - (starRingEnd ℂ) x * z‖ ^ 2 - ‖z - x‖ ^ 2 = (1 - ‖x‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re,
    conj_im, one_re, one_im]
  ring

theorem norm_mob_sq {x z : ℂ} (hx : ‖x‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - ‖mob x z‖ ^ 2 =
      (1 - ‖x‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - (starRingEnd ℂ) x * z‖ ^ 2 := by
  have hd := norm_pos_iff.2 (denom_ne_zero hx hz)
  have hd2 : ‖1 - (starRingEnd ℂ) x * z‖ ^ 2 ≠ 0 := by positivity
  rw [mob, norm_div, div_pow, ← norm_sq_identity, eq_div_iff hd2, sub_mul,
    div_mul_cancel₀ _ hd2, one_mul]

theorem norm_mob_lt {x z : ℂ} (hx : ‖x‖ < 1) (hz : ‖z‖ < 1) : ‖mob x z‖ < 1 := by
  have h := norm_mob_sq hx hz.le
  have hd := norm_pos_iff.2 (denom_ne_zero hx hz.le)
  have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have : 0 < 1 - ‖mob x z‖ ^ 2 := by rw [h]; positivity
  nlinarith [norm_nonneg (mob x z)]

theorem norm_mob_eq_one {x z : ℂ} (hx : ‖x‖ < 1) (hz : ‖z‖ = 1) : ‖mob x z‖ = 1 := by
  have h := norm_mob_sq hx hz.le
  rw [hz] at h
  simp only [one_pow, sub_self, mul_zero, zero_div] at h
  have : ‖mob x z‖ ^ 2 = 1 := by linarith
  nlinarith [norm_nonneg (mob x z)]

theorem mob_self (x : ℂ) : mob x x = 0 := by simp [mob]

theorem mob_eq_zero_iff {x z : ℂ} (hx : ‖x‖ < 1) (hz : ‖z‖ ≤ 1) : mob x z = 0 ↔ z = x := by
  rw [mob, div_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h => h.resolve_right (denom_ne_zero hx hz), Or.inl⟩

theorem mob_injective {x z w : ℂ} (hx : ‖x‖ < 1) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (h : mob x z = mob x w) : z = w := by
  have hz' := denom_ne_zero hx hz
  have hw' := denom_ne_zero hx hw
  rw [mob, mob, div_eq_div_iff hz' hw'] at h
  have hxx : (1 : ℂ) - x * (starRingEnd ℂ) x ≠ 0 := by
    rw [mul_conj, normSq_eq_norm_sq]
    intro h0
    have : ‖x‖ ^ 2 = 1 := by exact_mod_cast (sub_eq_zero.1 h0).symm
    nlinarith [norm_nonneg x]
  have : (z - w) * (1 - x * (starRingEnd ℂ) x) = 0 := by linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hxx)

theorem continuousOn_mob {x : ℂ} (hx : ‖x‖ < 1) :
    ContinuousOn (mob x) (Metric.closedBall 0 1) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => denom_ne_zero hx ?_
  simpa using hz

/-- The direction of `mob x z` is that of `z - x`, times a factor tending to `1` at `x`. -/
theorem dir_mob {x z : ℂ} (hx : ‖x‖ < 1) (hz : ‖z‖ ≤ 1) :
    mob x z / (‖mob x z‖ : ℂ) = (z - x) / (‖z - x‖ : ℂ) *
      ((‖1 - (starRingEnd ℂ) x * z‖ : ℂ) / (1 - (starRingEnd ℂ) x * z)) := by
  have hd := denom_ne_zero hx hz
  have hd' : (‖1 - (starRingEnd ℂ) x * z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hd
  rw [mob, norm_div]
  push_cast
  rcases eq_or_ne z x with rfl | hzx
  · simp
  have hn : (‖z - x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (sub_ne_zero.2 hzx)
  field_simp

/-- **Directions are kept.** -/
theorem tendsto_dir_mob {x : ℂ} (hx : ‖x‖ < 1) {ψ : ℝ} (γ : ℝ → ℂ)
    (hbd : ∀ t ∈ Ioc (0 : ℝ) 1, ‖γ t‖ ≤ 1) (hγx : Tendsto γ (𝓝[>] 0) (𝓝 x))
    (hdir : Tendsto (fun t => (γ t - x) / (‖γ t - x‖ : ℂ)) (𝓝[>] 0) (𝓝 (exp (ψ * I)))) :
    Tendsto (fun t => mob x (γ t) / (‖mob x (γ t)‖ : ℂ)) (𝓝[>] 0) (𝓝 (exp (ψ * I))) := by
  have hd0 : 1 - (starRingEnd ℂ) x * x ≠ 0 := denom_ne_zero hx hx.le
  have hc : ContinuousAt (fun z => (‖1 - (starRingEnd ℂ) x * z‖ : ℂ) /
      (1 - (starRingEnd ℂ) x * z)) x :=
    ContinuousAt.div (by fun_prop) (by fun_prop) hd0
  have hval : (‖1 - (starRingEnd ℂ) x * x‖ : ℂ) / (1 - (starRingEnd ℂ) x * x) = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq]
    have h1 : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have h2 : (1 : ℂ) - ((‖x‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have h3 : (1 - ‖x‖ ^ 2 : ℝ) ≠ 0 := by nlinarith [norm_nonneg x]
    rw [h2, norm_real, Real.norm_of_nonneg h1, div_self (by exact_mod_cast h3)]
  have := hdir.mul (hc.tendsto.comp hγx)
  rw [hval, mul_one] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds one_pos)] with t ht ht1
  exact (dir_mob hx (hbd t ⟨ht, ht1.le⟩)).symm

/-! ### The boundary circle -/

/-- The boundary factor `1 - x e^{-iθ}`. -/
def wfac (x : ℂ) (θ : ℝ) : ℂ := 1 - x * exp (-(θ * I))

theorem wfac_re_pos {x : ℂ} (hx : ‖x‖ < 1) (θ : ℝ) : 0 < (wfac x θ).re := by
  have h : ‖x * exp (-(θ * I))‖ = ‖x‖ := by
    rw [norm_mul, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, mul_one]
  have := re_le_norm (x * exp (-(θ * I)))
  simp only [wfac, sub_re, one_re]
  linarith

theorem wfac_mem_slitPlane {x : ℂ} (hx : ‖x‖ < 1) (θ : ℝ) : wfac x θ ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inl (wfac_re_pos hx θ))

/-- The boundary angle map. -/
def bdry (x : ℂ) (θ : ℝ) : ℝ := θ + 2 * arg (wfac x θ)

theorem continuous_bdry {x : ℂ} (hx : ‖x‖ < 1) : Continuous (bdry x) := by
  have hw : Continuous (wfac x) := by unfold wfac; fun_prop
  refine continuous_id.add (continuous_const.mul ?_)
  exact continuous_iff_continuousAt.2 fun θ =>
    (continuousAt_arg (wfac_mem_slitPlane hx θ)).comp hw.continuousAt

theorem wfac_add_int (x : ℂ) (θ : ℝ) (k : ℤ) : wfac x (θ + 2 * π * k) = wfac x θ := by
  unfold wfac
  congr 2
  push_cast
  rw [show -((θ + 2 * π * k : ℂ) * I) = -(θ * I) + (-k) * (2 * π * I) by ring, Complex.exp_add]
  rw [show ((-k : ℂ)) = ((-k : ℤ) : ℂ) by push_cast; ring, exp_int_mul_two_pi_mul_I, mul_one]

theorem bdry_add_int (x : ℂ) (θ : ℝ) (k : ℤ) : bdry x (θ + 2 * π * k) = bdry x θ + 2 * π * k := by
  unfold bdry; rw [wfac_add_int]; ring

theorem mob_exp {x : ℂ} (hx : ‖x‖ < 1) (θ : ℝ) :
    mob x (exp (θ * I)) = exp (bdry x θ * I) := by
  unfold bdry
  set w := wfac x θ
  set a := arg w
  have hw0 : w ≠ 0 := slitPlane_ne_zero (wfac_mem_slitPlane hx θ)
  have hE : exp (θ * I) * exp (-(θ * I)) = 1 := by rw [← Complex.exp_add]; simp
  have hnum : exp (θ * I) - x = exp (θ * I) * w := by
    simp only [w, wfac]; linear_combination x * hE
  have hconj : (starRingEnd ℂ) (exp (-(θ * I))) = exp (θ * I) := by
    rw [← Complex.exp_conj]; simp
  have hden : 1 - (starRingEnd ℂ) x * exp (θ * I) = (starRingEnd ℂ) w := by
    simp only [w, wfac, map_sub, map_one, map_mul, hconj]
  have hpol : (‖w‖ : ℂ) * exp (a * I) = w := norm_mul_exp_arg_mul_I w
  have hpolc : (starRingEnd ℂ) w = ‖w‖ * exp (-(a * I)) := by
    rw [← hpol, map_mul, ← Complex.exp_conj]; simp
  have hcw : (starRingEnd ℂ) w ≠ 0 := by simpa using hw0
  rw [mob, hnum, hden]
  refine (eq_div_of_mul_eq hcw ?_).symm
  have e1 : exp ((θ + 2 * a : ℝ) * I) = exp (θ * I) * exp (a * I) * exp (a * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; push_cast; ring_nf
  have e2 : exp (a * I) * exp (-(a * I)) = 1 := by rw [← Complex.exp_add]; simp
  rw [hpolc]
  linear_combination ((‖w‖ : ℂ) * exp (-(a * I))) * e1 +
    exp (θ * I) * exp (a * I) * (‖w‖ : ℂ) * e2 + exp (θ * I) * hpol

theorem bdry_injective {x : ℂ} (hx : ‖x‖ < 1) : Function.Injective (bdry x) := by
  intro a b h
  have he : exp (a * I) = exp (b * I) := by
    have hb : ‖exp (b * I)‖ ≤ 1 := (norm_exp_ofReal_mul_I b).le
    have ha : ‖exp (a * I)‖ ≤ 1 := (norm_exp_ofReal_mul_I a).le
    exact mob_injective hx ha hb (by rw [mob_exp hx, mob_exp hx, h])
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have hab : a = b + 2 * π * k := by
    have := congrArg Complex.im hk; simp at this; linarith
  rw [hab, bdry_add_int] at h
  have hk0 : (k : ℝ) = 0 := by
    have : 2 * π * (k : ℝ) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  rw [hab, hk0]; ring

theorem bdry_strictMono {x : ℂ} (hx : ‖x‖ < 1) : StrictMono (bdry x) := by
  refine ((continuous_bdry hx).strictMono_of_inj (bdry_injective hx)).resolve_right
    fun hanti => ?_
  have h1 := hanti (show (0 : ℝ) < 0 + 2 * π * (1 : ℤ) by push_cast; positivity)
  rw [bdry_add_int] at h1
  push_cast at h1
  linarith [Real.pi_pos]

/-- **Direction order from boundary order at any interior point.** Only arcs with different
initial directions have to be disjoint. -/
theorem dir_order_at {n : ℕ} {x : ℂ} (hx : ‖x‖ < 1) (γ : ℕ → ℝ → ℂ) (θ ψ : ℕ → ℝ)
    (hc : ∀ i < n, ContinuousOn (γ i) (Ioc 0 1))
    (hbdd : ∀ i < n, ∀ t ∈ Ioc (0 : ℝ) 1, ‖γ i t‖ ≤ 1)
    (hne : ∀ i < n, ∀ t ∈ Ioc (0 : ℝ) 1, γ i t ≠ x)
    (hdir : ∀ i < n,
      Tendsto (fun t => (γ i t - x) / (‖γ i t - x‖ : ℂ)) (𝓝[>] 0) (𝓝 (exp (ψ i * I))))
    (hγx : ∀ i < n, Tendsto (γ i) (𝓝[>] 0) (𝓝 x))
    (hin : ∀ i < n, ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ i t‖ < 1)
    (hend : ∀ i < n, γ i 1 = exp (θ i * I))
    (hdisj : ∀ i < n, ∀ j < n, exp (ψ i * I) ≠ exp (ψ j * I) →
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, γ i s ≠ γ j t)
    (hθ : ∀ i j, i < j → j < n → θ i < θ j) (hθw : ∀ i < n, θ i < θ 0 + 2 * π) :
    ∃ ψ' : ℕ → ℝ, (∀ i < n, exp (ψ' i * I) = exp (ψ i * I)) ∧
      (∀ i j, i < j → j < n → ψ' i ≤ ψ' j) ∧ ∀ i < n, ψ' i ≤ ψ' 0 + 2 * π := by
  have hmob : ContinuousAt (mob x) x := by
    unfold mob
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (denom_ne_zero hx hx.le)
  have hball : ∀ i < n, MapsTo (γ i) (Ioc 0 1) (Metric.closedBall 0 1) :=
    fun i hi t ht => by simpa using hbdd i hi t ht
  refine PlanarDirOrder.dir_order (fun i t => mob x (γ i t)) (fun i => bdry x (θ i)) ψ
    (fun i hi => (continuousOn_mob hx).comp (hc i hi) (hball i hi))
    (fun i hi t ht h => hne i hi t ht ((mob_eq_zero_iff hx (hbdd i hi t ht)).1 h))
    (fun i hi => tendsto_dir_mob hx (γ i) (hbdd i hi) (hγx i hi) (hdir i hi))
    (fun i hi => by
      have := hmob.tendsto.comp (hγx i hi); rw [mob_self] at this; exact this)
    (fun i hi t ht => norm_mob_lt hx (hin i hi t ht))
    (fun i hi => by rw [hend i hi, mob_exp hx])
    (fun i hi j hj hij s hs t ht h => hdisj i hi j hj hij s hs t ht
      (mob_injective hx (hbdd i hi s hs) (hbdd j hj t ht) h))
    (fun i j hij hj => bdry_strictMono hx (hθ i j hij hj))
    (fun i hi => ?_)
  have := bdry_strictMono hx (hθw i hi)
  have h2 := bdry_add_int x (θ 0) 1
  push_cast at h2
  rw [mul_one] at h2
  linarith

end PlanarMobius
