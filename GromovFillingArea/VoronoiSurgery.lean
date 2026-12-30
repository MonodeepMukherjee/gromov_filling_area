module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Voronoi cells and ribbon-graph surgery: what holds and what fails

The strategy: cut a filling of genus `g ≥ 2` into Voronoi cells of `N` rim points and remove
handles by surgery on the dual ribbon graph. This file checks the quantitative steps. The geometry
(Voronoi cells, capping, coarea) enters as hypotheses, see `results/voronoi_ribbon/README.md`.

* `edges_faces`: a triangulation with all `N` vertices on the rim has `2N + 6g - 3` edges and
  `N + 4g - 2` triangles (not `3N + 6g - 3` and `2N + 4g - 2`).
* `exists_shortcut`: gluing two geodesics that leave a rim point at different angles always
  makes a shortcut between rim points on either side (Operation A fails).
* `collar_area_ge`: a capping inequality at every depth forces collar area `2π(r - r²/4)`.
* `threshold_lt_perimeter`: in a counterexample every level set in front of the handles is
  longer than the surgery threshold (the pigeonhole step of Operation B fails).
* `core_cycle_iff`: the core-cycle lemma is equivalent to the conjecture.
-/

@[expose] public section

namespace GromovFillingArea.VoronoiSurgery

open Real Set

/-! ### Counting -/

/-- Edge and triangle counts from Euler's formula, with `N` rim edges in one triangle each. -/
theorem edges_faces {N E F g : ℤ} (euler : N - E + F = 1 - 2 * g)
    (inc : 3 * F = 2 * E - N) : E = 2 * N + 6 * g - 3 ∧ F = N + 4 * g - 2 := by
  constructor <;> linarith

/-- The dual ribbon graph (`N` leaves, `F` trivalent vertices, `E` edges) has `b₁ = 2g`. -/
theorem betti_ribbon {N E F g : ℤ} (euler : N - E + F = 1 - 2 * g) :
    1 - (N + F) + E = 2 * g := by linarith

/-- The counts `3N + 6g - 3`, `2N + 4g - 2` break the incidence relation unless `N = 0`. -/
theorem claimed_counts_fail {N g : ℤ}
    (inc : 3 * (2 * N + 4 * g - 2) = 2 * (3 * N + 6 * g - 3) - N) : N = 0 := by linarith

/-- If no two cells touch twice, the dual graph is simple, so genus `2` needs `N ≥ 8` sites. -/
theorem eight_le_of_simple {N E : ℤ} (hN : 1 ≤ N) (hE : E = 2 * N + 6 * 2 - 3)
    (simple : 2 * E ≤ N * (N - 1)) : 8 ≤ N := by
  by_contra h
  have h7 : N ≤ 7 := by omega
  subst hE
  nlinarith

/-! ### Operation A -/

/-- Law of cosines at a rim point: `√(1 + k² - 2k cos φ₁)` is the distance from the rim point at
distance `1` on one side to the point at distance `k` on the first geodesic; likewise the other
root for the second geodesic and the other side. Once the two geodesics are glued, the sum is
the length of a path between rim points at distance `2`. It is less than `2`. -/
theorem shortcut {φ₁ φ₂ k : ℝ} (hk : 0 < k) (hk' : k < cos φ₁ - cos φ₂) :
    √(1 + k ^ 2 - 2 * k * cos φ₁) + √(1 + k ^ 2 + 2 * k * cos φ₂) < 2 := by
  have key : ∀ c : ℝ, |c| ≤ 1 → √(1 + k ^ 2 + 2 * k * c) ≤ 1 + (k ^ 2 + 2 * k * c) / 2 := by
    intro c hc
    have h1 := (abs_le.1 hc).1
    apply Real.sqrt_le_iff.2
    constructor
    · nlinarith [sq_nonneg (k - 1)]
    · nlinarith [sq_nonneg (k ^ 2 + 2 * k * c)]
  have h1 := key (-cos φ₁) (by rw [abs_neg]; exact abs_cos_le_one _)
  have h2 := key (cos φ₂) (abs_cos_le_one _)
  have e : 1 + k ^ 2 - 2 * k * cos φ₁ = 1 + k ^ 2 + 2 * k * (-cos φ₁) := by ring
  rw [e]
  nlinarith

/-- **Operation A always makes a shortcut**, whatever the two directions are. -/
theorem exists_shortcut {φ₁ φ₂ : ℝ} (h0 : 0 ≤ φ₁) (h : φ₁ < φ₂) (hπ : φ₂ ≤ π) :
    ∃ k₀ > 0, ∀ k, 0 < k → k < k₀ →
      √(1 + k ^ 2 - 2 * k * cos φ₁) + √(1 + k ^ 2 + 2 * k * cos φ₂) < 2 :=
  ⟨cos φ₁ - cos φ₂, sub_pos.2 (cos_lt_cos_of_nonneg_of_le_pi h0 hπ h),
    fun _ hk hk' => shortcut hk hk'⟩

/-! ### Collar area -/

/-- **Collar bound.** `A t` is the area within depth `t` of the rim and `L t = A' t` the length
of the level set. Capping the level set with hemispheres gives a filling of genus at most one,
hence `hcap`. Then the collar area is at least `2π(r - r²/4)`. -/
theorem collar_area_ge {A L : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) (h0 : A 0 = 0)
    (hA : ContinuousOn A (Icc 0 r)) (hd : ∀ t ∈ Ioo 0 r, HasDerivAt A (L t) t)
    (hL : ∀ t ∈ Ioo 0 r, 0 ≤ L t)
    (hcap : ∀ t ∈ Ioo 0 r, 2 * π ≤ A t + L t ^ 2 / (2 * π)) :
    2 * π * (r - r ^ 2 / 4) ≤ A r := by
  have hπ := Real.pi_pos
  by_cases hbig : 2 * π ≤ A r
  · nlinarith [sq_nonneg (r - 2)]
  push Not at hbig
  have hmono : MonotoneOn A (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r) hA
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t ht).deriv]
      exact hL t ht
  have hu : ∀ t ∈ Icc 0 r, 0 < 2 * π - A t := fun t ht => by
    have := hmono ht (right_mem_Icc.2 hr) ht.2
    linarith
  have hs : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have hanti : AntitoneOn (fun t => √(2 * π - A t) + √(2 * π) / 2 * t) (Icc 0 r) := by
    have hder : ∀ t ∈ Ioo 0 r, HasDerivAt (fun t => √(2 * π - A t) + √(2 * π) / 2 * t)
        (-L t / (2 * √(2 * π - A t)) + √(2 * π) / 2) t := fun t ht => by
      have h1 := ((hd t ht).const_sub (2 * π)).sqrt (hu t (Ioo_subset_Icc_self ht)).ne'
      have h2 := (hasDerivAt_id t).const_mul (√(2 * π) / 2)
      exact (h1.fun_add h2).congr_deriv (by simp)
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
    · exact ((continuousOn_const.sub hA).sqrt).add (by fun_prop)
    · intro t ht
      rw [interior_Icc] at ht
      exact (hder t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hder t ht).deriv]
      have hut := hu t (Ioo_subset_Icc_self ht)
      have hsu := Real.sqrt_pos.2 hut
      have hle : √(2 * π) * √(2 * π - A t) ≤ L t := by
        rw [← Real.sqrt_mul (by positivity)]
        apply Real.sqrt_le_iff.2 ⟨hL t ht, ?_⟩
        have := hcap t ht
        have h3 : 2 * π - A t ≤ L t ^ 2 / (2 * π) := by linarith
        rw [le_div_iff₀ (by positivity)] at h3
        linarith
      have : √(2 * π) / 2 ≤ L t / (2 * √(2 * π - A t)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      rw [neg_div]
      linarith
  have hfin := hanti (left_mem_Icc.2 hr) (right_mem_Icc.2 hr) hr
  simp only [h0, sub_zero, mul_zero, add_zero] at hfin
  have h1 : √(2 * π - A r) ≤ √(2 * π) * (1 - r / 2) := by linarith
  have h2 : (√(2 * π - A r)) ^ 2 ≤ (√(2 * π) * (1 - r / 2)) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [Real.sq_sqrt (hu r (right_mem_Icc.2 hr)).le, mul_pow,
    Real.sq_sqrt (by positivity)] at h2
  nlinarith

/-- Last step of the sharp bound `2π sin r` for rotationally symmetric collars: the bound
obtained from the profile minimum `cos a` is weakest when `a = r`. -/
theorem sin_le_tangent {a r : ℝ} (ha : a ∈ Icc 0 π) (hr : r ∈ Icc 0 π) :
    sin r ≤ sin a + (r - a) * cos a := by
  have hcont : ∀ x : ℝ, HasDerivAt (fun t => sin a + (t - a) * cos a - sin t)
      (cos a - cos x) x := fun x => by
    have h1 := (((hasDerivAt_id x).sub_const a).mul_const (cos a)).const_add (sin a)
    exact (h1.fun_sub (Real.hasDerivAt_sin x)).congr_deriv (by simp)
  have hc : Continuous (fun t => sin a + (t - a) * cos a - sin t) := by fun_prop
  rcases le_total a r with h | h
  · have hm : MonotoneOn (fun t => sin a + (t - a) * cos a - sin t) (Icc a r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a r) hc.continuousOn
      · exact fun x _ => (hcont x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hcont x).deriv, sub_nonneg]
        exact cos_le_cos_of_nonneg_of_le_pi ha.1 (hx.2.le.trans hr.2) hx.1.le
    have := hm (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
    simp only [sub_self, zero_mul, add_zero] at this
    linarith
  · have hm : AntitoneOn (fun t => sin a + (t - a) * cos a - sin t) (Icc r a) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc r a) hc.continuousOn
      · exact fun x _ => (hcont x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hcont x).deriv, sub_nonpos]
        exact cos_le_cos_of_nonneg_of_le_pi (hr.1.trans hx.1.le) ha.2 hx.2.le
    have := hm (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
    simp only [sub_self, zero_mul, add_zero] at this
    linarith

/-! ### Operation B -/

/-- **No cheap level set in front of the handles.** If the total area `T` is below `2π`, the
capping inequality puts the level length above `√(2π(2π - T))`, so above the surgery threshold
`√(π(2π - T))`. -/
theorem threshold_lt_perimeter {A L T : ℝ} (hL : 0 ≤ L) (hAT : A ≤ T) (hT : T < 2 * π)
    (hcap : 2 * π ≤ A + L ^ 2 / (2 * π)) :
    √(2 * π * (2 * π - T)) ≤ L ∧ √(π * (2 * π - T)) < L := by
  have hπ := Real.pi_pos
  have h1 : 2 * π - T ≤ L ^ 2 / (2 * π) := by linarith
  rw [le_div_iff₀ (by positivity)] at h1
  have h2 : √(2 * π * (2 * π - T)) ≤ L := Real.sqrt_le_iff.2 ⟨hL, by linarith⟩
  refine ⟨h2, lt_of_lt_of_le (Real.sqrt_lt_sqrt ?_ ?_) h2⟩
  · exact mul_nonneg hπ.le (by linarith)
  · nlinarith

/-- **The core-cycle lemma is the conjecture.** `X` is a class of fillings, `Short M l` says that
`M` has a non-separating closed curve of length `l`. Given cut-and-cap (`surgery`) and the
theorem in genus at most one (`base`), the statement "every filling of genus at least two with
area below `2π` has a curve below the threshold" is equivalent to "every area is at least `2π`". -/
theorem core_cycle_iff {X : Type*} (genus : X → ℕ) (area : X → ℝ) (Short : X → ℝ → Prop)
    (surgery : ∀ M l, 0 ≤ l → 2 ≤ genus M → Short M l →
      ∃ M', genus M' < genus M ∧ area M' ≤ area M + l ^ 2 / π)
    (base : ∀ M, genus M ≤ 1 → 2 * π ≤ area M) :
    (∀ M, 2 ≤ genus M → area M < 2 * π →
      ∃ l, 0 ≤ l ∧ Short M l ∧ l < √(π * (2 * π - area M))) ↔ ∀ M, 2 * π ≤ area M := by
  have hπ := Real.pi_pos
  constructor
  · intro H
    suffices ∀ n M, genus M = n → 2 * π ≤ area M from fun M => this _ M rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro M hM
      by_contra hlt
      push Not at hlt
      have h2 : 2 ≤ genus M := by
        by_contra h
        exact absurd (base M (by omega)) (not_le.2 hlt)
      obtain ⟨l, hl0, hs, hl⟩ := H M h2 hlt
      obtain ⟨M', hg, ha⟩ := surgery M l hl0 h2 hs
      have h3 := ih _ (hM ▸ hg) M' rfl
      have h4 : l ^ 2 < π * (2 * π - area M) := (Real.lt_sqrt hl0).1 hl
      have h5 : l ^ 2 / π < 2 * π - area M := by
        rw [div_lt_iff₀ hπ]
        linarith
      linarith
  · intro H M _ hlt
    exact absurd (H M) (not_le.2 hlt)

end GromovFillingArea.VoronoiSurgery
