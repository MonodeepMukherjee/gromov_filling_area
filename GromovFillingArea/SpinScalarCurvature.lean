module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Scalar curvature, spin structures and the fundamental group against the filling area

In dimension two the scalar curvature is `2 K`, with `K` the Gauss curvature.

* `sin_le_jacobi`: a Jacobi field with `K ≤ 1` dominates `sin` on `[0, π]` (no sign assumption on
  the field, `K` arbitrary below `1`).
* `two_pi_le_of_half_disc`: a half disc of radius `π` swept by such fields has area at least `2 π`.
* `two_pi_le_capArea`: for `0 < κ ≤ 1` and systole `s ≥ 4 arcsin √κ / √κ` the half-disc bound
  `π (1 - cos (√κ s / 2)) / κ` is at least `2 π`.
* `two_pi_le_of_gaussBonnet_handles`, `two_pi_le_of_gaussBonnet_disk`: the Gauss-Bonnet side.
* `sum_arfSign`, `card_odd_spin`: the number of odd spin structures in genus `g`; there is one as
  soon as `g ≥ 1` (`exists_odd_spin`), and odd ones carry harmonic spinors on every metric.
* `spin_product_collapses`: on flat tori with an even spin structure the scale-free quantity
  `λ₁² · Area` takes arbitrarily small positive values, so no bound `λ₁² · Area ≥ c > 0` survives
  a handle.

The geometric inputs (no conjugate points or short loops, polar coordinates, Gauss-Bonnet, the
index theorem, the spectrum of a flat torus) appear as hypotheses or definitions, not as theorems.
-/

@[expose] public section

open Real Set MeasureTheory intervalIntegral

namespace GromovFillingArea.SpinScalarCurvature

/-! ### Sturm comparison -/

/-- Data of a normal Jacobi field along a unit-speed geodesic: `J'' = -K J`, `J 0 = 0`,
`J' 0 = 1`, with curvature `K ≤ 1`. -/
structure IsJacobi (J J' K : ℝ → ℝ) : Prop where
  deriv_J : ∀ r, HasDerivAt J (J' r) r
  deriv_J' : ∀ r, HasDerivAt J' (-(K r * J r)) r
  init : J 0 = 0
  init' : J' 0 = 1
  curv : ∀ r, K r ≤ 1

variable {J J' K : ℝ → ℝ}

/-- The Wronskian of `J` against `sin`. -/
theorem IsJacobi.hasDerivAt_wronskian (h : IsJacobi J J' K) (r : ℝ) :
    HasDerivAt (fun t => J' t * sin t - J t * cos t) ((1 - K r) * J r * sin r) r := by
  have h1 := (h.deriv_J' r).mul (hasDerivAt_sin r)
  have h2 := (h.deriv_J r).mul (hasDerivAt_cos r)
  exact (h1.sub h2).congr_deriv (by ring)

/-- While `J ≥ 0` the Wronskian is nonnegative. -/
theorem IsJacobi.wronskian_nonneg (h : IsJacobi J J' K) {T : ℝ} (hT : T ≤ π)
    (hJ : ∀ r ∈ Icc 0 T, 0 ≤ J r) {r : ℝ} (hr : r ∈ Icc 0 T) :
    0 ≤ J' r * sin r - J r * cos r := by
  have hmono : MonotoneOn (fun t => J' t * sin t - J t * cos t) (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun x _ => (h.hasDerivAt_wronskian x).continuousAt.continuousWithinAt)
      (fun x _ => (h.hasDerivAt_wronskian x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(h.hasDerivAt_wronskian x).deriv]
    have h1 := hJ x (Ioo_subset_Icc_self hx)
    have h2 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1.le (hx.2.le.trans hT)
    have h3 := h.curv x
    exact mul_nonneg (mul_nonneg (by linarith) h1) h2
  have h0 := hmono (left_mem_Icc.2 (hr.1.trans hr.2)) hr hr.1
  simpa [h.init] using h0

/-- `J r / r → 1` at `0`, in the form used below: `J` beats `c · sin` just after `0` if `c < 1`. -/
theorem IsJacobi.exists_small (h : IsJacobi J J' K) {c : ℝ} (hc : c < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Ioo 0 ε, c * sin r < J r := by
  have hd : HasDerivAt (fun t => J t - c * sin t) (1 - c) 0 := by
    refine ((h.deriv_J 0).sub ((hasDerivAt_sin 0).const_mul c)).congr_deriv ?_
    rw [h.init', cos_zero, mul_one]
  have hpos : ∀ᶠ t in nhdsWithin 0 (Ioi 0), 0 < slope (fun t => J t - c * sin t) 0 t :=
    ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono 0 fun _ hx => (mem_Ioi.1 hx).ne')).eventually (lt_mem_nhds (by linarith))
  obtain ⟨r, h1, h2⟩ := (hpos.and (Ioo_mem_nhdsGT hε)).exists
  refine ⟨r, h2, ?_⟩
  rw [slope_def_field] at h1
  simp only [h.init, sin_zero, mul_zero, sub_zero] at h1
  have := (div_pos_iff_of_pos_right h2.1).1 h1
  linarith

/-- Comparison on any interval where `J` is already known to be nonnegative. -/
theorem IsJacobi.sin_le_of_nonneg (h : IsJacobi J J' K) {T : ℝ} (hT : T ≤ π)
    (hJ : ∀ r ∈ Icc 0 T, 0 ≤ J r) {r : ℝ} (hr : r ∈ Ioo 0 π) (hrT : r ≤ T) : sin r ≤ J r := by
  have hmono : MonotoneOn (fun t => J t / sin t) (Ioc 0 r) := by
    have hs : ∀ x ∈ Ioc 0 r, 0 < sin x := fun x hx =>
      sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans_lt hr.2)
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 r)
      (fun x hx => ((h.deriv_J x).div (hasDerivAt_sin x)
        (hs x hx).ne').continuousAt.continuousWithinAt)
      (fun x hx => ((h.deriv_J x).div (hasDerivAt_sin x)
        (hs x (interior_subset hx)).ne').differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    have hd := (h.deriv_J x).div (hasDerivAt_sin x) (hs x hx').ne'
    have he : deriv (fun t => J t / sin t) x = (J' x * sin x - J x * cos x) / sin x ^ 2 :=
      hd.deriv
    rw [he]
    exact div_nonneg (h.wronskian_nonneg hT hJ ⟨hx'.1.le, hx'.2.trans hrT⟩) (sq_nonneg _)
  have hsr : 0 < sin r := sin_pos_of_pos_of_lt_pi hr.1 hr.2
  by_contra hlt
  push Not at hlt
  have hc : J r / sin r < 1 := (div_lt_one hsr).2 hlt
  obtain ⟨x, hx, hxc⟩ := h.exists_small hc hr.1
  have hsx : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans hr.2)
  have h1 : J x / sin x ≤ J r / sin r := hmono ⟨hx.1, hx.2.le⟩ ⟨hr.1, le_rfl⟩ hx.2.le
  have h2 := (div_le_iff₀ hsx).1 h1
  linarith

/-- `J` is nonnegative on `[0, π]`: it cannot return to `0` before `π`. -/
theorem IsJacobi.nonneg (h : IsJacobi J J' K) : ∀ r ∈ Icc 0 π, 0 ≤ J r := by
  have hcont : Continuous J := continuous_iff_continuousAt.2 fun r => (h.deriv_J r).continuousAt
  have key : Icc 0 π ⊆ {r | ∀ t ∈ Icc 0 r, 0 ≤ J t} := by
    have hclosed : IsClosed ({r | ∀ t ∈ Icc 0 r, 0 ≤ J t} ∩ Icc 0 π) := by
      refine isClosed_of_closure_subset fun r hr => ?_
      have hrI : r ∈ Icc 0 π :=
        isClosed_Icc.closure_subset (closure_mono inter_subset_right hr)
      refine ⟨fun t ht => ?_, hrI⟩
      rcases ht.2.lt_or_eq with hlt | rfl
      · obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 hr (Ioi t) isOpen_Ioi hlt
        exact hx'.1 t ⟨ht.1, le_of_lt hx⟩
      · have hsub : {r | ∀ t ∈ Icc 0 r, 0 ≤ J t} ∩ Icc 0 π ⊆ {r | 0 ≤ J r} :=
          fun x hx => hx.1 x ⟨hx.2.1, le_rfl⟩
        exact (isClosed_le continuous_const hcont).closure_subset (closure_mono hsub hr)
    refine hclosed.Icc_subset_of_forall_exists_gt ?_ ?_
    · intro t ht
      have : t = 0 := le_antisymm ht.2 ht.1
      rw [this, h.init]
    · rintro x ⟨hx, hx0, hxπ⟩ y hy
      have hy' : x < y := hy
      -- `J > 0` on a right neighbourhood of `x`
      have hev : ∀ᶠ t in nhdsWithin x (Ioi x), 0 ≤ J t := by
        rcases hx0.eq_or_lt with rfl | hpos
        · have hd := h.deriv_J 0
          have := ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
            (nhdsWithin_mono 0 fun _ hx => (mem_Ioi.1 hx).ne')).eventually
              (lt_mem_nhds (by rw [h.init']; exact one_pos))
          filter_upwards [this, self_mem_nhdsWithin] with t ht ht0
          rw [slope_def_field, h.init, sub_zero, sub_zero] at ht
          exact ((div_pos_iff_of_pos_right ht0).1 ht).le
        · have h1 := h.sin_le_of_nonneg hxπ.le hx ⟨hpos, hxπ⟩ le_rfl
          have h2 : 0 < J x := (sin_pos_of_pos_of_lt_pi hpos hxπ).trans_le h1
          exact ((hcont.tendsto x).mono_left nhdsWithin_le_nhds).eventually
            (lt_mem_nhds h2) |>.mono fun _ => le_of_lt
      obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 hev
      refine ⟨min u y, ?_, lt_min hu hy', min_le_right _ _⟩
      intro t ht
      rcases le_or_gt t x with htx | htx
      · exact hx t ⟨ht.1, htx⟩
      · exact hsub ⟨htx, ht.2.trans (min_le_left _ _)⟩
  intro r hr
  exact key hr r ⟨hr.1, le_rfl⟩

/-- **Sturm comparison.** With curvature at most `1`, geodesics spread at least as fast as on the
unit sphere, up to distance `π`. -/
theorem IsJacobi.sin_le (h : IsJacobi J J' K) {r : ℝ} (hr : r ∈ Icc 0 π) : sin r ≤ J r := by
  rcases hr.1.eq_or_lt with rfl | h0
  · simp [h.init]
  rcases hr.2.eq_or_lt with rfl | h1
  · simpa using h.nonneg π hr
  · exact h.sin_le_of_nonneg le_rfl h.nonneg ⟨h0, h1⟩ h1.le

/-- **The half disc.** Geodesics leave a rim point `p` in the directions `θ ∈ [0, π]`. If they
sweep a region injectively up to distance `π` (hypothesis `harea`, polar coordinates) and the
curvature is at most `1`, the area is at least `2 π`. -/
theorem two_pi_le_of_half_disc {A : ℝ} (J J' K : ℝ → ℝ → ℝ)
    (hJ : ∀ θ, IsJacobi (J θ) (J' θ) (K θ))
    (hcont : Continuous fun q : ℝ × ℝ => J q.1 q.2)
    (harea : ∫ θ in (0 : ℝ)..π, ∫ r in (0 : ℝ)..π, J θ r ≤ A) : 2 * π ≤ A := by
  have hin : ∀ θ, 2 ≤ ∫ r in (0 : ℝ)..π, J θ r := by
    intro θ
    have h1 : ∫ r in (0 : ℝ)..π, sin r = 2 := by
      rw [integral_sin]; simp; norm_num
    rw [← h1]
    refine integral_mono_on pi_pos.le (continuous_sin.intervalIntegrable _ _)
      ((hcont.comp (Continuous.prodMk_right θ)).intervalIntegrable _ _) ?_
    exact fun r hr => (hJ θ).sin_le hr
  have hc : Continuous fun θ => ∫ r in (0 : ℝ)..π, J θ r :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 π
  have h2 : ∫ _ in (0 : ℝ)..π, (2 : ℝ) ≤ ∫ θ in (0 : ℝ)..π, ∫ r in (0 : ℝ)..π, J θ r :=
    integral_mono_on pi_pos.le (by simp) (hc.intervalIntegrable _ _) fun θ _ => hin θ
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
  linarith

/-! ### The curvature-systole threshold -/

/-- Area of a half disc of radius `s / 2` in curvature `κ > 0`. -/
noncomputable def capArea (κ s : ℝ) : ℝ := π * (1 - cos (√κ * (s / 2))) / κ

/-- **Threshold curve.** If `0 < κ ≤ 1` and `4 arcsin √κ ≤ √κ s ≤ 2 π`, the half-disc bound is
already `2 π`. The upper limit on `s` is the conjugate radius. -/
theorem two_pi_le_capArea {κ s : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hs : 4 * arcsin (√κ) ≤ √κ * s) (hs' : √κ * s ≤ 2 * π) : 2 * π ≤ capArea κ s := by
  have hq0 : 0 ≤ √κ := sqrt_nonneg κ
  have hq1 : √κ ≤ 1 := sqrt_le_one.2 hκ1
  have ha : 0 ≤ arcsin (√κ) := arcsin_nonneg.2 hq0
  have h1 : cos (√κ * (s / 2)) ≤ cos (2 * arcsin (√κ)) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have h2 : cos (2 * arcsin (√κ)) = 1 - 2 * κ := by
    rw [cos_two_mul, cos_sq', sin_arcsin (by linarith) hq1, sq_sqrt hκ.le]; ring
  rw [capArea, le_div_iff₀ hκ]
  nlinarith [pi_pos]

/-- At the threshold itself the bound equals `2 π`, so the curve is exact for this argument. -/
theorem capArea_threshold {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    capArea κ (4 * arcsin (√κ) / √κ) = 2 * π := by
  have hq : 0 < √κ := sqrt_pos.2 hκ
  have hq1 : √κ ≤ 1 := sqrt_le_one.2 hκ1
  have h1 : √κ * (4 * arcsin (√κ) / √κ / 2) = 2 * arcsin (√κ) := by field_simp; ring
  rw [capArea, h1, cos_two_mul, cos_sq', sin_arcsin (by linarith) hq1, sq_sqrt hκ.le]
  field_simp
  ring

/-! ### Gauss-Bonnet -/

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Genus `g ≥ 1`, geodesic rim (total curvature `2 π (1 - 2 g)`), curvature at least
`-(2 g - 1)`: the area is at least `2 π`. -/
theorem two_pi_le_of_gaussBonnet_handles {K : X → ℝ} {g : ℕ} (hg : 1 ≤ g)
    (hK : Integrable K μ) (hGB : ∫ x, K x ∂μ = 2 * π * (1 - 2 * g))
    (hlow : ∀ᵐ x ∂μ, -(2 * (g : ℝ) - 1) ≤ K x) : 2 * π ≤ μ.real univ := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have h := integral_mono_ae (integrable_const (-(2 * (g : ℝ) - 1))) hK hlow
  rw [MeasureTheory.integral_const, smul_eq_mul, hGB] at h
  by_contra hlt
  push Not at hlt
  nlinarith

/-- A disk whose rim is nowhere convex has total curvature at least `2 π`. With curvature at most
`1` its area is at least `2 π`. -/
theorem two_pi_le_of_gaussBonnet_disk {K : X → ℝ} (hK : Integrable K μ)
    (hGB : 2 * π ≤ ∫ x, K x ∂μ) (hup : ∀ᵐ x ∂μ, K x ≤ 1) : 2 * π ≤ μ.real univ := by
  have h := integral_mono_ae hK (integrable_const (1 : ℝ)) hup
  rw [MeasureTheory.integral_const, smul_eq_mul, mul_one] at h
  linarith

/-! ### Spin structures: the handles defeat the Dirac bound -/

/-- A spin structure on a genus `g` surface, as the values of its quadratic form on a symplectic
basis: `true` means the periodic (non-bounding) structure on that curve. -/
abbrev Spin (g : ℕ) := Fin g → Bool × Bool

/-- Arf sign `(-1)^{Arf}` of a spin structure: one factor `-1` for each doubly periodic handle. -/
def arfSign {g : ℕ} (σ : Spin g) : ℤ := ∏ i, if (σ i).1 && (σ i).2 then -1 else 1

/-- Even minus odd spin structures is `2 ^ g`. -/
theorem sum_arfSign (g : ℕ) : ∑ σ : Spin g, arfSign σ = 2 ^ g := by
  have h := (Finset.prod_univ_sum (fun _ : Fin g => (Finset.univ : Finset (Bool × Bool)))
    (fun _ b => if b.1 && b.2 then (-1 : ℤ) else 1)).symm
  rw [Fintype.piFinset_univ] at h
  have h1 : ∑ b : Bool × Bool, (if b.1 && b.2 then (-1 : ℤ) else 1) = 2 := by decide
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- The Arf sign is `1` or `-1`. -/
theorem arfSign_eq (g : ℕ) (σ : Spin g) : arfSign σ = 1 ∨ arfSign σ = -1 := by
  unfold arfSign
  induction (Finset.univ : Finset (Fin g)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases ih with h | h <;> rw [h] <;> split_ifs <;> decide

/-- Twice the number of odd spin structures is `4 ^ g - 2 ^ g`. -/
theorem card_odd_spin (g : ℕ) :
    2 * ((Finset.univ.filter fun σ : Spin g => arfSign σ = -1).card : ℤ) = 4 ^ g - 2 ^ g := by
  have h1 : ∀ σ : Spin g, arfSign σ = 1 - 2 * (if arfSign σ = -1 then 1 else 0) := by
    intro σ
    rcases arfSign_eq g σ with h | h <;> simp [h]
  have h2 := sum_arfSign g
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole] at h2
  have h3 : ((Finset.univ : Finset (Spin g)).card : ℤ) = 4 ^ g := by
    simp [Finset.card_univ]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, h3] at h2
  linarith

/-- Every genus `g ≥ 1` has an odd spin structure. By the index theorem it has a harmonic spinor
for every metric, so its first Dirac eigenvalue is `0`. -/
theorem exists_odd_spin {g : ℕ} (hg : 1 ≤ g) : ∃ σ : Spin g, arfSign σ = -1 := by
  refine ⟨fun i => if i = ⟨0, hg⟩ then (true, true) else (false, false), ?_⟩
  unfold arfSign
  rw [Finset.prod_eq_single (⟨0, hg⟩ : Fin g)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- Squared Dirac eigenvalue of a flat torus with sides `a, b` at frequency `(m, n)`; a shift by
`1/2` marks a side with the bounding (antiperiodic) structure. -/
noncomputable def torusDiracSq (a b α β : ℝ) (m n : ℤ) : ℝ :=
  4 * π ^ 2 * (((m + α) / a) ^ 2 + ((n + β) / b) ^ 2)

/-- **Collapse.** On the torus with sides `a, 1`, antiperiodic along `a` and periodic along the
other side, no eigenvalue is `0`, yet the smallest one times the area is `π² / a`. -/
theorem torus_first {a : ℝ} (ha : 0 < a) :
    torusDiracSq a 1 (1 / 2) 0 0 0 * (a * 1) = π ^ 2 / a ∧
      ∀ m n : ℤ, torusDiracSq a 1 (1 / 2) 0 0 0 ≤ torusDiracSq a 1 (1 / 2) 0 m n := by
  constructor
  · unfold torusDiracSq; field_simp; norm_num
  · intro m n
    unfold torusDiracSq
    have hm : (1 / 4 : ℝ) ≤ ((m : ℝ) + 1 / 2) ^ 2 := by
      have h : (0 : ℤ) ≤ m * (m + 1) := by
        rcases le_or_gt 0 m with h | h
        · positivity
        · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
      have h' : (0 : ℝ) ≤ m * (m + 1) := by exact_mod_cast h
      nlinarith
    have h1 : (((0 : ℤ) : ℝ) + 1 / 2) ^ 2 / a ^ 2 ≤ ((m : ℝ) + 1 / 2) ^ 2 / a ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num at hm ⊢; linarith) (sq_nonneg a)
    have h2 : 0 ≤ (((n : ℝ) + 0) / 1) ^ 2 := sq_nonneg _
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_pow, div_pow ((m : ℝ) + 1 / 2)]
    norm_num at h1 h2 ⊢
    linarith

/-- No positive constant bounds `λ₁² · Area` from below on tori, even without harmonic spinors.
On the sphere the sharp constant is `4 π` (Bär). -/
theorem spin_product_collapses {c : ℝ} (hc : 0 < c) :
    ∃ a : ℝ, 0 < a ∧ 0 < torusDiracSq a 1 (1 / 2) 0 0 0 ∧
      torusDiracSq a 1 (1 / 2) 0 0 0 * (a * 1) < c := by
  have hp : 0 < π ^ 2 := by positivity
  have ha : 0 < 2 * π ^ 2 / c := by positivity
  refine ⟨2 * π ^ 2 / c, ha, ?_, ?_⟩
  · unfold torusDiracSq; positivity
  · rw [(torus_first ha).1]
    have : π ^ 2 / (2 * π ^ 2 / c) = c / 2 := by field_simp
    rw [this]; linarith

end GromovFillingArea.SpinScalarCurvature
