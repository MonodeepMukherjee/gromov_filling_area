/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FinslerPLFilling
public import GromovFillingArea.ZonotopeMinkowski

/-!
# Fillings that map to `ℓ¹ⁿ` do not beat the hemisphere

The proposal tested here: bend a flat slice of the cross-polytope (the unit ball of `ℓ¹ⁿ`) into a
dome and push the filling area of the circle of length `2π` down to `π³/8`, or even to `π`.

* `ht_ge_shadows`: if a norm on a face dominates the `ℓ¹` norm of the covectors `aᵢ`, its
  Holmes–Thompson density is at least `(2/π) ∑ᵢⱼ |aᵢ ∧ aⱼ|`: the polar contains a zonogon.
* `htArea_ge_flux`: so the area of an oriented PL filling is at least `(2/π) ∑ᵢⱼ |flux ᵢⱼ|`, the
  shadows of its rim, whatever the genus.
* `boundaryFlux_cube`: the cube curve, the best copy of the circle in `ℓ¹ⁿ` with `2n` corners,
  has shadows `(π/n)²`.
* `htArea_ge_floor`: hence `2π(1 - 1/n) ≤ htArea`, and `floor_tendsto`: this tends to `2π`.

The two target values themselves are treated in `CrossPolytopeTargets`.
-/

open MeasureTheory PlanarPolar Set Filter Topology

@[expose] public section

noncomputable section

namespace CrossPolytope

/-! ### The Holmes–Thompson density of a slice -/

/-- The unit ball of `v ↦ ∑ᵢ |⟨aᵢ, v⟩|`: a planar slice of the cross-polytope. -/
def slice {n : ℕ} (a : Fin n → Fin 2 → ℝ) : Set (Fin 2 → ℝ) := {v | ∑ i, |dot v (a i)| ≤ 1}

theorem mem_zono {n : ℕ} (a : Fin n → Fin 2 → ℝ) {z : Fin 2 → ℝ}
    (hz : z ∈ Zonotope.zono a Finset.univ) :
    ∃ t : Fin n → ℝ, (∀ i, |t i| ≤ 1) ∧ z = ∑ i, t i • a i := by
  obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetSum _ _ _).1 hz
  choose t ht using fun i => hg (Finset.mem_univ i)
  exact ⟨t, fun i => abs_le.2 (ht i).1, Finset.sum_congr rfl fun i _ => (ht i).2.symm⟩

/-- The zonogon `∑ [-aᵢ, aᵢ]` lies in the polar of the slice. -/
theorem zono_subset_polar {n : ℕ} (a : Fin n → Fin 2 → ℝ) :
    Zonotope.zono a Finset.univ ⊆ polar (slice a) := by
  intro z hz u hu
  obtain ⟨t, ht, rfl⟩ := mem_zono a hz
  have e : dot u (∑ i, t i • a i) = ∑ i, t i * dot u (a i) := by
    simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) hu)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (ht i)

/-- **Area is at least the sum of the shadows.** -/
theorem ht_ge_shadows {n : ℕ} (a : Fin n → Fin 2 → ℝ) {B : Set (Fin 2 → ℝ)}
    (hB : B ⊆ slice a) (hfin : volume (polar B) ≠ ⊤) :
    2 / Real.pi * ∑ i, ∑ j, |det2 (a i) (a j)| ≤ FinslerArea.holmesThompsonDensity B := by
  have h1 : volume (Zonotope.zono a Finset.univ) ≤ volume (polar B) :=
    measure_mono ((zono_subset_polar a).trans (polar_anti hB))
  have h2 := ENNReal.toReal_mono hfin h1
  have e : volume (Zonotope.zono a Finset.univ) =
      ENNReal.ofReal (2 * ∑ i, ∑ j, |det2 (a i) (a j)|) := by
    rw [Zonotope.volume_zono, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Zonotope.detAbs, Zonotope.omega_apply, det2]
  rw [e, ENNReal.toReal_ofReal (by positivity)] at h2
  unfold FinslerArea.holmesThompsonDensity
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h2 Real.pi_pos.le

/-! ### Every genus: the area is at least the shadows of the rim -/

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {F : OrientedPLFilling M}

/-- The map `(x₀, …, xₙ₋₁) : M → ℓ¹ⁿ`, affine on faces, does not increase lengths. -/
def OneLipschitzL1 (m : FinslerPL.PLFinsler F) {n : ℕ} (x : Fin n → M → ℝ) : Prop :=
  ∀ f, m.ball f ⊆ slice fun i => FinslerPL.cov F (x i) f

theorem abs_flux_le (F : OrientedPLFilling M) (x y : M → ℝ) :
    |F.boundaryFlux x y| ≤ ∑ f, |F.faceArea x y f| := by
  rw [← F.discrete_stokes x y]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  have h : |F.sign f| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg (F.sign f)) zero_le_one, sq_abs, F.sign_sq, one_pow]
  rw [abs_mul, h, one_mul]

/-- **Shadow bound, every genus.** -/
theorem htArea_ge_flux (m : FinslerPL.PLFinsler F) {n : ℕ} (x : Fin n → M → ℝ)
    (hx : OneLipschitzL1 m x) :
    2 / Real.pi * ∑ i, ∑ j, |F.boundaryFlux (x i) (x j)| ≤ m.htArea := by
  have hface : ∀ f, 2 / Real.pi * ∑ i, ∑ j, |F.faceArea (x i) (x j) f| ≤
      FinslerArea.holmesThompsonDensity (m.ball f) / 2 := by
    intro f
    have h := ht_ge_shadows _ (hx f) (m.finite f)
    simp only [FinslerPL.det2_cov, abs_mul, abs_two, ← Finset.mul_sum] at h
    linarith
  refine le_trans ?_ (Finset.sum_le_sum fun f _ => hface f)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ i, ∑ j, |F.boundaryFlux (x i) (x j)|
      ≤ ∑ i, ∑ j, ∑ f, |F.faceArea (x i) (x j) f| :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => abs_flux_le F _ _
    _ = ∑ f, ∑ i, ∑ j, |F.faceArea (x i) (x j) f| := by
        rw [Finset.sum_comm (s := (Finset.univ : Finset F.Face))]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-! ### The cube curve -/

/-- Corner `k` of the cube curve: coordinate `i` is switched on at step `i` and off at step
`i + n`; the side is `s`. -/
def corner (n : ℕ) (s : ℝ) (i k : ℕ) : ℝ := if i < k ∧ k ≤ i + n then s else 0

/-- The shadow of the cube curve on the coordinate plane `(i, j)` is a square of side `s`. -/
theorem corner_flux {n i j : ℕ} (hij : i < j) (hj : j < n) (s : ℝ) :
    ∑ k ∈ Finset.range (2 * n), (corner n s i k + corner n s i (k + 1)) / 2 *
      (corner n s j (k + 1) - corner n s j k) = s ^ 2 := by
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 (by omega))]
  · have h1 : corner n s i j = s := ite_eq_left (by omega)
    have h2 : corner n s i (j + 1) = s := ite_eq_left (by omega)
    have h3 : corner n s j (j + 1) = s := ite_eq_left (by omega)
    have h4 : corner n s j j = 0 := ite_eq_right (by omega)
    rw [h1, h2, h3, h4]; ring
  · intro k _ hk
    by_cases h : k = j + n
    · have h1 : corner n s i k = 0 := ite_eq_right (by omega)
      have h2 : corner n s i (k + 1) = 0 := ite_eq_right (by omega)
      rw [h1, h2]; ring
    · have : corner n s j (k + 1) = corner n s j k := by
        unfold corner
        congr 1
        exact propext (by omega)
      rw [this]; ring

/-- The rim of `F` is a `2n`-gon and `x` maps its corners to the corners of the cube curve. -/
def CubeRim (F : OrientedPLFilling M) {n : ℕ} (x : Fin n → M → ℝ) : Prop :=
  F.N = 2 * n ∧ ∀ i : Fin n, ∀ k ≤ F.N,
    x i (F.ι (F.bdry (k : ZMod F.N))) = corner n (Real.pi / n) i k

theorem boundaryFlux_cube {n : ℕ} (x : Fin n → M → ℝ) (h : CubeRim F x) {i j : Fin n}
    (hij : i < j) : F.boundaryFlux (x i) (x j) = (Real.pi / n) ^ 2 := by
  rw [OrientedPLFilling.boundaryFlux, zmod_sum_eq_sum_range,
    ← corner_flux (n := n) (Fin.lt_def.1 hij) j.2, ← h.1]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [← Nat.cast_succ (R := ZMod F.N) k, edgeFlux, h.2 i k hk'.le, h.2 i (k + 1) hk',
    h.2 j k hk'.le, h.2 j (k + 1) hk']

theorem boundaryFlux_symm (F : OrientedPLFilling M) (x y : M → ℝ) :
    F.boundaryFlux y x = -F.boundaryFlux x y := by
  rw [← F.discrete_stokes, ← F.discrete_stokes, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold OrientedPLFilling.faceArea triArea
  ring

/-- **The floor, in every genus.** An oriented PL Finsler filling that maps to `ℓ¹ⁿ` without
increasing lengths, with rim the cube curve, has Holmes–Thompson area at least `2π(1 - 1/n)`. -/
theorem htArea_ge_floor (m : FinslerPL.PLFinsler F) {n : ℕ} (hn : 0 < n) (x : Fin n → M → ℝ)
    (hx : OneLipschitzL1 m x) (h : CubeRim F x) :
    2 * Real.pi * (1 - 1 / n) ≤ m.htArea := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hrow : ∀ i : Fin n, ((n : ℝ) - 1) * (Real.pi / n) ^ 2 ≤
      ∑ j, |F.boundaryFlux (x i) (x j)| := by
    intro i
    have hc : ∑ j ∈ Finset.univ.erase i, |F.boundaryFlux (x i) (x j)| =
        ((n : ℝ) - 1) * (Real.pi / n) ^ 2 := by
      rw [Finset.sum_congr rfl fun j hj => ?_, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub hn, Nat.cast_one]
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hl | hl
      · rw [boundaryFlux_symm, boundaryFlux_cube x h hl, abs_neg, abs_of_nonneg (sq_nonneg _)]
      · rw [boundaryFlux_cube x h hl, abs_of_nonneg (sq_nonneg _)]
    rw [← hc]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun j _ _ => abs_nonneg _
  refine le_trans ?_ (htArea_ge_flux m x hx)
  have hs := Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ Finset.univ) => hrow i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  calc 2 * Real.pi * (1 - 1 / n) = 2 / Real.pi * (n * (((n : ℝ) - 1) * (Real.pi / n) ^ 2)) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

/-- The floors increase to the area of the hemisphere. -/
theorem floor_tendsto :
    Tendsto (fun n : ℕ => 2 * Real.pi * (1 - 1 / (n : ℝ))) atTop (𝓝 (2 * Real.pi)) := by
  simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1 |>.const_mul
    (2 * Real.pi)

/-- The cube curve has antipodal points at distance only `π(1 - 1/n)`. Enlarging the surface by
`1/(1 - 1/n)` removes the shortcut, and then the floor lies strictly above `2π`. -/
theorem floor_repaired {n : ℕ} (hn : 2 ≤ n) :
    2 * Real.pi < 2 * Real.pi * (1 - 1 / (n : ℝ)) / (1 - 1 / (n : ℝ)) ^ 2 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < 1 / (n : ℝ) := by positivity
  have h1 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  rw [lt_div_iff₀ (by nlinarith)]
  have : (1 - 1 / (n : ℝ)) ^ 2 < 1 - 1 / (n : ℝ) := by nlinarith
  exact mul_lt_mul_of_pos_left this (by positivity)

end CrossPolytope

end

end
