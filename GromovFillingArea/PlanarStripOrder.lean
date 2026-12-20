/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PlanarCrossing
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Order of disjoint curves in a half-strip (Ivanov route M4b, log coordinates)

In log-polar coordinates `w = log z` around an interior point `x` of a disk, a path from `x`
to the boundary circle becomes a curve `Γ : (0,1] → {Re ≤ 0}` with `Re Γ → -∞` at the start
(the point `x`), asymptotic height `Im Γ → ψ` (the initial direction), and endpoint on the
line `Re = 0` (the boundary point, at height its angle).

* `truncate`: such a curve has, for every large `R`, a last time `t₀` with `Re Γ t₀ = -R`,
  at which `Im Γ t₀` is near `ψ`.
* `strip_order`: two disjoint such curves keep their order, `ψ₁ < ψ₂ → Im Γ₁ 1 < Im Γ₂ 1`.
  Otherwise the truncated curves, rescaled to `[-1,1]²`, contradict
  `PlanarCrossing.meet_of_swap`.
-/

open Set Filter Topology Complex PlanarCrossing

@[expose] public section

noncomputable section

namespace PlanarStripOrder

/-- `clamp` is the identity on `[-1, 1]`. -/
theorem clamp_of_mem {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : clamp s = s := by
  unfold clamp; rw [min_eq_right hs.2, max_eq_right hs.1]

/-- **Truncation.** The last time a curve with `Re Γ → -∞` crosses `Re = -R`. -/
theorem truncate {ψ ε : ℝ} (Γ : ℝ → ℂ) (hc : ContinuousOn Γ (Ioc 0 1))
    (hre : Tendsto (fun t => (Γ t).re) (𝓝[>] 0) atBot)
    (him : Tendsto (fun t => (Γ t).im) (𝓝[>] 0) (𝓝 ψ)) (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ t₀ ∈ Ioo (0 : ℝ) 1, (Γ t₀).re = -R ∧
      (∀ t ∈ Ioc t₀ 1, -R < (Γ t).re) ∧ |(Γ t₀).im - ψ| < ε := by
  obtain ⟨u, hu0, hu⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1
    (him.eventually (Metric.ball_mem_nhds ψ hε))
  set δ := min u (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min hu0 (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := δ) (b := 1)).exists_bound_of_continuousOn
    ((continuous_re.comp_continuousOn hc).mono fun t ht => ⟨hδ0.trans_le ht.1, ht.2⟩)
  refine ⟨C + 1, fun R hR => ?_⟩
  -- a first time with `Re ≤ -R`
  obtain ⟨t₁, ht₁⟩ := ((hre.eventually (eventually_le_atBot (-R))).and
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t < δ ∧ 0 < t from
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hδ0)).and
        self_mem_nhdsWithin)).exists
  have hsmall : ∀ t ∈ Icc (0 : ℝ) 1, 0 < t → (Γ t).re ≤ -R → t < δ := by
    intro t ht ht0 hle
    by_contra hge
    push Not at hge
    have := hC t ⟨hge, ht.2⟩
    rw [Real.norm_eq_abs, abs_le] at this
    have h' : -C ≤ (Γ t).re := this.1
    linarith
  set T := {t ∈ Icc t₁ 1 | (Γ t).re ≤ -R} with hT
  have ht₁0 : 0 < t₁ := ht₁.2.2
  have hTsub : T ⊆ Ioc 0 1 := fun t ht => ⟨ht₁0.trans_le ht.1.1, ht.1.2⟩
  have hTcl : IsClosed T := by
    have hsub : Icc t₁ 1 ⊆ Ioc 0 1 := fun t ht => ⟨ht₁0.trans_le ht.1, ht.2⟩
    exact ((continuous_re.comp_continuousOn hc).mono hsub).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hT1 : t₁ ∈ T := ⟨⟨le_rfl, (ht₁.2.1.trans hδ1).le⟩, ht₁.1⟩
  have hTbdd : BddAbove T := ⟨1, fun t ht => ht.1.2⟩
  set t₀ := sSup T with ht₀
  have ht₀T : t₀ ∈ T := hTcl.csSup_mem ⟨t₁, hT1⟩ hTbdd
  have ht₀pos : 0 < t₀ := (hTsub ht₀T).1
  have ht₀δ : t₀ < δ :=
    hsmall t₀ ⟨ht₀pos.le, ht₀T.1.2⟩ ht₀pos ht₀T.2
  have ht₀1 : t₀ < 1 := ht₀δ.trans hδ1
  have hafter : ∀ t ∈ Ioc t₀ 1, -R < (Γ t).re := by
    intro t ht
    by_contra hle
    push Not at hle
    have : t ∈ T := ⟨⟨ht₀T.1.1.trans ht.1.le, ht.2⟩, hle⟩
    exact absurd (le_csSup hTbdd this) (not_le.2 ht.1)
  refine ⟨t₀, ⟨ht₀pos, ht₀1⟩, ?_, hafter, ?_⟩
  · refine le_antisymm ht₀T.2 ?_
    by_contra hlt
    push Not at hlt
    have hca : ContinuousAt (fun t => (Γ t).re) t₀ :=
      continuous_re.continuousAt.comp (hc.continuousAt (Ioc_mem_nhds ht₀pos ht₀1))
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1
      (hca.eventually (gt_mem_nhds hlt))
    set t := t₀ + min (η / 2) ((1 - t₀) / 2)
    have hm : 0 < min (η / 2) ((1 - t₀) / 2) := lt_min (by linarith) (by linarith)
    have hm1 : min (η / 2) ((1 - t₀) / 2) ≤ η / 2 := min_le_left _ _
    have hm2 : min (η / 2) ((1 - t₀) / 2) ≤ (1 - t₀) / 2 := min_le_right _ _
    have h1 := hball (y := t) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> simp only [t] <;> linarith)
    have h2 := hafter t ⟨by simp only [t]; linarith, by simp only [t]; linarith⟩
    linarith
  · have := hu ⟨ht₀pos, ht₀δ.trans_le (min_le_left _ _)⟩
    simpa [Metric.mem_ball, Real.dist_eq] using this

/-- Reparametrize `[t₀, 1]` by `[-1, 1]`. -/
def reparam (t₀ s : ℝ) : ℝ := t₀ + (clamp s + 1) / 2 * (1 - t₀)

theorem continuous_reparam (t₀ : ℝ) : Continuous (reparam t₀) := by
  unfold reparam; exact continuous_const.add
    (((continuous_clamp.add continuous_const).div_const _).mul continuous_const)

theorem reparam_mem {t₀ : ℝ} (h : t₀ < 1) (s : ℝ) : reparam t₀ s ∈ Icc t₀ 1 := by
  have := clamp_mem s
  unfold reparam; constructor <;> nlinarith [this.1, this.2]

theorem reparam_neg_one (t₀ : ℝ) : reparam t₀ (-1) = t₀ := by
  unfold reparam; rw [clamp_of_mem (by norm_num)]; ring

theorem reparam_one (t₀ : ℝ) : reparam t₀ 1 = 1 := by
  unfold reparam; rw [clamp_of_mem (by norm_num)]; ring

theorem reparam_mem_Ioo {t₀ : ℝ} (h : t₀ < 1) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    reparam t₀ s ∈ Ioo t₀ 1 := by
  unfold reparam; rw [clamp_of_mem ⟨hs.1.le, hs.2.le⟩]
  constructor <;> nlinarith [hs.1, hs.2]

/-- Affine rescaling of `[-R, 0] × [-M, M]` to `[-1, 1]²`. -/
def rescale (R M : ℝ) (z : ℂ) : ℂ :=
  ((2 / R * (z.re + R) - 1 : ℝ) : ℂ) + ((z.im / M : ℝ) : ℂ) * I

theorem continuous_rescale (R M : ℝ) : Continuous (rescale R M) := by
  unfold rescale; fun_prop

@[simp] theorem rescale_re (R M : ℝ) (z : ℂ) : (rescale R M z).re = 2 / R * (z.re + R) - 1 := by
  simp [rescale]

@[simp] theorem rescale_im (R M : ℝ) (z : ℂ) : (rescale R M z).im = z.im / M := by
  simp [rescale]

theorem rescale_injective {R M : ℝ} (hR : 0 < R) (hM : 0 < M) :
    Function.Injective (rescale R M) := by
  intro z w h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [rescale_re, rescale_im] at h1 h2
  apply Complex.ext
  · field_simp at h1; linarith
  · field_simp at h2; linarith

/-- A truncated, rescaled curve: the data `meet_of_swap` needs. -/
theorem square_data {R M t₀ : ℝ} (Γ : ℝ → ℂ) (hR : 0 < R) (hM : 0 < M) (ht₀ : t₀ < 1)
    (hneg : ∀ t ∈ Ioo t₀ 1, (Γ t).re < 0) (hend : (Γ 1).re = 0) (hstart : (Γ t₀).re = -R)
    (hafter : ∀ t ∈ Ioc t₀ 1, -R < (Γ t).re) (hbd : ∀ t ∈ Icc t₀ 1, |(Γ t).im| ≤ M) :
    (∀ s ∈ Icc (-1 : ℝ) 1, |(rescale R M (Γ (reparam t₀ s))).re| ≤ 1 ∧
      |(rescale R M (Γ (reparam t₀ s))).im| ≤ 1) ∧
    (rescale R M (Γ (reparam t₀ (-1)))).re = -1 ∧
    (rescale R M (Γ (reparam t₀ 1))).re = 1 ∧
    ∀ s ∈ Ioo (-1 : ℝ) 1, |(rescale R M (Γ (reparam t₀ s))).re| < 1 := by
  have hre_le : ∀ t ∈ Icc t₀ 1, -R ≤ (Γ t).re ∧ (Γ t).re ≤ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hstart]; constructor <;> linarith
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · rw [h', hend]; constructor <;> linarith
    exact ⟨(hafter t ⟨h, ht.2⟩).le, (hneg t ⟨h, h'⟩).le⟩
  refine ⟨fun s _ => ?_, ?_, ?_, fun s hs => ?_⟩
  · have hm := reparam_mem ht₀ s
    obtain ⟨h1, h2⟩ := hre_le _ hm
    simp only [rescale_re, rescale_im]
    constructor
    · rw [abs_le]; constructor
      · have : 0 ≤ 2 / R * ((Γ (reparam t₀ s)).re + R) :=
          mul_nonneg (div_nonneg (by norm_num) hR.le) (by linarith)
        linarith
      · have : 2 / R * ((Γ (reparam t₀ s)).re + R) ≤ 2 / R * R :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by norm_num) hR.le)
        rw [div_mul_cancel₀ _ hR.ne'] at this; linarith
    · rw [abs_div, abs_of_pos hM, div_le_one hM]; exact hbd _ hm
  · rw [rescale_re, reparam_neg_one, hstart]; simp
  · rw [rescale_re, reparam_one, hend]; field_simp; ring
  · have hm := reparam_mem_Ioo ht₀ hs
    have h1 := hafter _ ⟨hm.1, hm.2.le⟩
    have h2 := hneg _ hm
    rw [rescale_re, abs_lt]
    constructor
    · have : 0 < 2 / R * ((Γ (reparam t₀ s)).re + R) :=
        mul_pos (div_pos (by norm_num) hR) (by linarith)
      linarith
    · have : 2 / R * ((Γ (reparam t₀ s)).re + R) < 2 / R * R :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos (by norm_num) hR)
      rw [div_mul_cancel₀ _ hR.ne'] at this; linarith

/-- **Order in the half-strip.** Two disjoint curves from `Re = -∞` (asymptotic heights
`ψ₁ < ψ₂`) to the line `Re = 0` end in the same vertical order. -/
theorem strip_order {ψ₁ ψ₂ : ℝ} (Γ₁ Γ₂ : ℝ → ℂ)
    (hc₁ : ContinuousOn Γ₁ (Ioc 0 1)) (hc₂ : ContinuousOn Γ₂ (Ioc 0 1))
    (hre₁ : Tendsto (fun t => (Γ₁ t).re) (𝓝[>] 0) atBot)
    (hre₂ : Tendsto (fun t => (Γ₂ t).re) (𝓝[>] 0) atBot)
    (him₁ : Tendsto (fun t => (Γ₁ t).im) (𝓝[>] 0) (𝓝 ψ₁))
    (him₂ : Tendsto (fun t => (Γ₂ t).im) (𝓝[>] 0) (𝓝 ψ₂))
    (hneg₁ : ∀ t ∈ Ioo (0 : ℝ) 1, (Γ₁ t).re < 0) (hneg₂ : ∀ t ∈ Ioo (0 : ℝ) 1, (Γ₂ t).re < 0)
    (hend₁ : (Γ₁ 1).re = 0) (hend₂ : (Γ₂ 1).re = 0)
    (hdisj : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, Γ₁ s ≠ Γ₂ t) (hψ : ψ₁ < ψ₂) :
    (Γ₁ 1).im < (Γ₂ 1).im := by
  by_contra hge
  push Not at hge
  have hlt : (Γ₂ 1).im < (Γ₁ 1).im := lt_of_le_of_ne hge fun h =>
    hdisj 1 ⟨one_pos, le_rfl⟩ 1 ⟨one_pos, le_rfl⟩ (Complex.ext (by rw [hend₁, hend₂]) h.symm)
  set ε := (ψ₂ - ψ₁) / 2 with hε
  have hε0 : 0 < ε := by linarith
  obtain ⟨R₁, hR₁⟩ := truncate Γ₁ hc₁ hre₁ him₁ hε0
  obtain ⟨R₂, hR₂⟩ := truncate Γ₂ hc₂ hre₂ him₂ hε0
  set R := max (max R₁ R₂) 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨t₁, ht₁, hs₁, ha₁, hi₁⟩ :=
    hR₁ R ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨t₂, ht₂, hs₂, ha₂, hi₂⟩ :=
    hR₂ R ((le_max_right _ _).trans (le_max_left _ _))
  have hsub : ∀ {t₀ : ℝ}, t₀ ∈ Ioo (0 : ℝ) 1 → Icc t₀ 1 ⊆ Ioc 0 1 :=
    fun h t ht => ⟨h.1.trans_le ht.1, ht.2⟩
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := t₁) (b := 1)).exists_bound_of_continuousOn
    ((continuous_im.comp_continuousOn hc₁).mono (hsub ht₁))
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := t₂) (b := 1)).exists_bound_of_continuousOn
    ((continuous_im.comp_continuousOn hc₂).mono (hsub ht₂))
  set M := max (max M₁ M₂) 1
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hb₁ : ∀ t ∈ Icc t₁ 1, |(Γ₁ t).im| ≤ M := fun t ht =>
    (hM₁ t ht).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hb₂ : ∀ t ∈ Icc t₂ 1, |(Γ₂ t).im| ≤ M := fun t ht =>
    (hM₂ t ht).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hn₁ : ∀ t ∈ Ioo t₁ 1, (Γ₁ t).re < 0 := fun t ht => hneg₁ t ⟨ht₁.1.trans ht.1, ht.2⟩
  have hn₂ : ∀ t ∈ Ioo t₂ 1, (Γ₂ t).re < 0 := fun t ht => hneg₂ t ⟨ht₂.1.trans ht.1, ht.2⟩
  obtain ⟨hA, hAl, hAr, -⟩ := square_data Γ₁ hR hM ht₁.2 hn₁ hend₁ hs₁ ha₁ hb₁
  obtain ⟨hB, hBl, hBr, hBin⟩ := square_data Γ₂ hR hM ht₂.2 hn₂ hend₂ hs₂ ha₂ hb₂
  set A := fun s => rescale R M (Γ₁ (reparam t₁ s))
  set B := fun s => rescale R M (Γ₂ (reparam t₂ s))
  have hAc : Continuous A := (continuous_rescale R M).comp
    (hc₁.comp_continuous (continuous_reparam t₁) fun s => hsub ht₁ (reparam_mem ht₁.2 s))
  have hBc : Continuous B := (continuous_rescale R M).comp
    (hc₂.comp_continuous (continuous_reparam t₂) fun s => hsub ht₂ (reparam_mem ht₂.2 s))
  have hlo : (A (-1)).im < (B (-1)).im := by
    simp only [A, B, rescale_im, reparam_neg_one]
    rw [div_lt_div_iff_of_pos_right hM]
    rw [abs_lt] at hi₁ hi₂
    linarith [hi₁.2, hi₂.1]
  have hhi : (B 1).im < (A 1).im := by
    simp only [A, B, rescale_im, reparam_one]
    rw [div_lt_div_iff_of_pos_right hM]; exact hlt
  obtain ⟨s, -, t, -, hst⟩ := meet_of_swap A B hAc hBc hA hB hAl hAr hBl hBr hBin hlo hhi
  exact hdisj _ (hsub ht₁ (reparam_mem ht₁.2 t)) _ (hsub ht₂ (reparam_mem ht₂.2 s))
    (rescale_injective hR hM hst).symm

end PlanarStripOrder
