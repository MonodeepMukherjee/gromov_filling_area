/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.FinslerAreaComparison
public import GromovFillingArea.SquareHemisphere
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rhombus disks: reversible Finsler disks with Gromov mass below `2π`

Take the square-celled hemisphere `SquareHemisphere.hemisphere n` (the tiling of a regular `2n`-gon
by `n (n - 1) / 2` rhombi) and give each cell the `ℓ¹` metric of a unit square. Points are then
points of the cube `[0, 1]ⁿ`, and a path is at least as long as the `ℓ¹` distance of its ends.
Glue a collar to the rim: a rectangle `1 × 1/2`, with the `ℓ¹` metric, on each of the `2n` edges.
The rim of the collar is a circle of length `2n`.

* `rim n t` is the point of the cube at arc length `t` on the boundary of the tiled polygon;
  `rim_natCast` identifies its corners with those of `SquareHemisphere.rim`.
* `arc_le_l1_rim`: inside the polygon, two rim points can be closer than their arc distance, but
  by at most `1`.
* `arc_le_of_path`: **the collared disk has no shortcuts.** A path is modelled by a finite chain
  of moves in the collar and moves through the cube, which is more than the disk allows. Its
  length is at least the arc distance of its ends.
* `massArea_lt_two_pi`, `tendsto_massArea`: scaled to a rim of length `2π`, the Gromov mass is
  `(π²/2)(1 + 1/n)`. This is less than `2π` for every `n ≥ 4` and tends to `π²/2`, which is
  `78.5 %` of `2π`. The Holmes–Thompson area of the same disks is `2π (1 + 1/n)`
  (`htArea_eq`), and the Busemann area is `(π³/4)(1 + 1/n)` (`busemannArea_eq`); neither is
  below `2π`.
-/

open Finset

@[expose] public section

noncomputable section

namespace RhombusDisk

/-! ### The clamp function -/

/-- `c u` is `u` clamped to `[0, 1]`. -/
def c (u : ℝ) : ℝ := max 0 (min 1 u)

theorem c_nonneg (u : ℝ) : 0 ≤ c u := le_max_left _ _

theorem c_le_one (u : ℝ) : c u ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem c_of_nonpos {u : ℝ} (h : u ≤ 0) : c u = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

theorem c_of_one_le {u : ℝ} (h : 1 ≤ u) : c u = 1 := by
  rw [c, min_eq_left h, max_eq_right zero_le_one]

theorem c_of_mem {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : c u = u := by
  rw [c, min_eq_right h1, max_eq_right h0]

theorem c_mono {u v : ℝ} (h : u ≤ v) : c u ≤ c v :=
  max_le_max le_rfl (min_le_min le_rfl h)

/-- `∑_{k < n} c (s - k) = min s n` for `s ≥ 0`. -/
theorem sum_c {s : ℝ} (hs : 0 ≤ s) (n : ℕ) : ∑ k ∈ range n, c (s - k) = min s n := by
  induction n with
  | zero => simp [hs]
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    rcases le_total s n with h | h
    · rw [c_of_nonpos (by linarith), min_eq_left h, min_eq_left (by linarith), add_zero]
    · rcases le_total s (n + 1) with h' | h'
      · rw [c_of_mem (by linarith) (by linarith), min_eq_right h, min_eq_left h']; ring
      · rw [c_of_one_le (by linarith), min_eq_right h, min_eq_right h']

/-- At most one of the numbers `c (s - k)` is strictly between `0` and `1`. -/
theorem sum_defect_le (s : ℝ) (n : ℕ) :
    ∑ k ∈ range n, min (c (s - k)) (1 - c (s - k)) ≤ 1 / 2 := by
  have h0 : ∀ k ∈ range n, k ≠ ⌊s⌋₊ → min (c (s - k)) (1 - c (s - k)) = 0 := by
    intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · have h1 : ((k + 1 : ℕ) : ℝ) ≤ s := (Nat.le_floor_iff' (by omega)).1 h
      push_cast at h1
      rw [c_of_one_le (by linarith)]
      simp
    · have h1 : s < k := Nat.lt_of_floor_lt h
      rw [c_of_nonpos (by linarith)]
      simp
  have h1 : ∀ x : ℝ, min x (1 - x) ≤ 1 / 2 := fun x => by
    rcases le_total x (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  by_cases hm : ⌊s⌋₊ ∈ range n
  · rw [sum_eq_single_of_mem _ hm fun k hk hne => h0 k hk hne]
    exact h1 _
  · rw [sum_eq_zero fun k hk => h0 k hk fun h => hm (h ▸ hk)]
    norm_num

/-! ### The rim of the tiled polygon in the cube -/

/-- The point at arc length `t ∈ [0, 2n]` on the boundary of the tiled `2n`-gon: coordinate `k`
rises on `[k, k + 1]` and falls on `[n + k, n + k + 1]`. -/
def rim (n : ℕ) (t : ℝ) (k : ℕ) : ℝ := c (t - k) - c (t - n - k)

/-- `ℓ¹` distance in the cube, over the first `n` coordinates. -/
def l1 (n : ℕ) (x y : ℕ → ℝ) : ℝ := ∑ k ∈ range n, |x k - y k|

theorem l1_nonneg (n : ℕ) (x y : ℕ → ℝ) : 0 ≤ l1 n x y := sum_nonneg fun _ _ => abs_nonneg _

theorem l1_comm (n : ℕ) (x y : ℕ → ℝ) : l1 n x y = l1 n y x :=
  sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem l1_triangle (n : ℕ) (x y z : ℕ → ℝ) : l1 n x z ≤ l1 n x y + l1 n y z := by
  rw [l1, l1, l1, ← sum_add_distrib]
  exact sum_le_sum fun k _ => abs_sub_le _ _ _

/-- Distance on a circle of length `2n`, for parameters in `[0, 2n]`. -/
def arc (n : ℕ) (s t : ℝ) : ℝ := min |s - t| (2 * n - |s - t|)

theorem arc_comm (n : ℕ) (s t : ℝ) : arc n s t = arc n t s := by
  rw [arc, arc, abs_sub_comm]

theorem arc_self (n : ℕ) (s : ℝ) : arc n s s = 0 := by simp [arc]

/-- On the first half of the rim every coordinate rises. -/
theorem rim_of_le {n : ℕ} {t : ℝ} (h : t ≤ n) (k : ℕ) : rim n t k = c (t - k) := by
  rw [rim, c_of_nonpos (show t - n - k ≤ 0 by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]),
    sub_zero]

/-- On the second half every coordinate falls. -/
theorem rim_of_ge {n : ℕ} {t : ℝ} (h : (n : ℝ) ≤ t) {k : ℕ} (hk : k < n) :
    rim n t k = 1 - c (t - n - k) := by
  have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  rw [rim, c_of_one_le (by linarith)]

theorem l1_c_eq {s t : ℝ} {n : ℕ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ n) :
    ∑ k ∈ range n, |c (s - k) - c (t - k)| = t - s := by
  have h : ∀ k ∈ range n, |c (s - k) - c (t - k)| = c (t - k) - c (s - k) := fun k _ => by
    rw [abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.2 (c_mono (by linarith)))
  rw [sum_congr rfl h, sum_sub_distrib, sum_c (hs.trans hst), sum_c hs, min_eq_left ht,
    min_eq_left (hst.trans ht)]

theorem l1_rim_low {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ n) :
    l1 n (rim n s) (rim n t) = t - s := by
  rw [← l1_c_eq hs hst ht, l1]
  exact sum_congr rfl fun k _ => by rw [rim_of_le (hst.trans ht), rim_of_le ht]

theorem l1_rim_high {n : ℕ} {s t : ℝ} (hs : (n : ℝ) ≤ s) (hst : s ≤ t) (ht : t ≤ 2 * n) :
    l1 n (rim n s) (rim n t) = t - s := by
  have h := l1_c_eq (s := s - n) (t := t - n) (n := n) (by linarith) (by linarith) (by linarith)
  rw [show t - s = t - n - (s - n) by ring, ← h, l1]
  refine sum_congr rfl fun k hk => ?_
  rw [rim_of_ge hs (mem_range.1 hk), rim_of_ge (hs.trans hst) (mem_range.1 hk), abs_sub_comm]
  congr 1
  ring

/-- The defect of one coordinate for two points on opposite halves of the rim. -/
theorem defect_le {a b : ℝ} (hab : a ≤ b) :
    1 - (b - a) - 2 * min a (1 - a) ≤ |1 - a - b| := by
  rcases le_total a (1 - a) with h | h
  · rw [min_eq_left h]
    exact le_trans (by linarith) (le_abs_self _)
  · rw [min_eq_right h]
    exact le_trans (by linarith) (neg_le_abs _)

/-- Two points on opposite halves of the rim: the `ℓ¹` distance is at least the arc distance
minus `1`. -/
theorem l1_rim_opposite {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hsn : s ≤ n) (ht : (n : ℝ) ≤ t)
    (ht2 : t ≤ 2 * n) : n - |t - n - s| - 1 ≤ l1 n (rim n s) (rim n t) := by
  set u := t - n with hu
  have hu0 : 0 ≤ u := by linarith
  have hun : u ≤ n := by linarith
  have e : l1 n (rim n s) (rim n t) = ∑ k ∈ range n, |1 - c (s - k) - c (u - k)| := by
    refine sum_congr rfl fun k hk => ?_
    rw [rim_of_le hsn, rim_of_ge ht (mem_range.1 hk), abs_sub_comm]
    congr 1
    ring
  rw [e]
  rcases le_total s u with h | h
  · have h1 : ∑ k ∈ range n, (1 - (c (u - k) - c (s - k)) -
        2 * min (c (s - k)) (1 - c (s - k))) ≤ ∑ k ∈ range n, |1 - c (s - k) - c (u - k)| :=
      sum_le_sum fun k _ => defect_le (c_mono (by linarith))
    rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_c hu0, sum_c hs,
      min_eq_left hun, min_eq_left hsn, sum_const, card_range, nsmul_eq_mul, mul_one] at h1
    have h2 := sum_defect_le s n
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have h1 : ∑ k ∈ range n, (1 - (c (s - k) - c (u - k)) -
        2 * min (c (u - k)) (1 - c (u - k))) ≤ ∑ k ∈ range n, |1 - c (s - k) - c (u - k)| :=
      sum_le_sum fun k _ => by
        rw [show 1 - c (s - k) - c (u - k) = 1 - c (u - k) - c (s - k) by ring]
        exact defect_le (c_mono (by linarith))
    rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_c hu0, sum_c hs,
      min_eq_left hun, min_eq_left hsn, sum_const, card_range, nsmul_eq_mul, mul_one] at h1
    have h2 := sum_defect_le u n
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem arc_le_l1_rim_of_le {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 2 * n) :
    arc n s t - 1 ≤ l1 n (rim n s) (rim n t) := by
  have h1 : arc n s t ≤ t - s := (min_le_left _ _).trans_eq (by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)])
  rcases le_total t n with h | h
  · rw [l1_rim_low hs hst h]; linarith
  rcases le_total (n : ℝ) s with h' | h'
  · rw [l1_rim_high h' hst ht]; linarith
  refine le_trans ?_ (l1_rim_opposite hs h' h ht)
  have h2 : arc n s t ≤ 2 * n - (t - s) := (min_le_right _ _).trans_eq (by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)])
  rcases abs_cases (t - n - s) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith

/-- **The defect of the tiled polygon.** Its rim points can be closer in the cube than along the
rim, but by at most `1`. -/
theorem arc_le_l1_rim {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2 * n) (ht : 0 ≤ t)
    (ht2 : t ≤ 2 * n) : arc n s t ≤ l1 n (rim n s) (rim n t) + 1 := by
  rcases le_total s t with h | h
  · linarith [arc_le_l1_rim_of_le hs h ht2]
  · rw [arc_comm, l1_comm]
    linarith [arc_le_l1_rim_of_le ht h hs2]

/-- The rim is parametrised by arc length: it is `1`-Lipschitz into the cube. -/
theorem l1_rim_le {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2 * n) (ht : 0 ≤ t)
    (ht2 : t ≤ 2 * n) : l1 n (rim n s) (rim n t) ≤ |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [l1_comm, abs_sub_comm]
    exact this ht ht2 hs hs2 (le_of_not_ge hst)
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  rcases le_total t n with h | h
  · exact (l1_rim_low hs hst h).le
  rcases le_total (n : ℝ) s with h' | h'
  · exact (l1_rim_high h' hst ht2).le
  · refine (l1_triangle n _ (rim n n) _).trans ?_
    rw [l1_rim_low hs h' le_rfl, l1_rim_high le_rfl h ht2]
    linarith

/-- The two ends of the parameter interval are the same rim point. -/
theorem rim_two_mul {n k : ℕ} (hk : k < n) : rim n (2 * n) k = rim n 0 k := by
  have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [rim, rim, c_of_one_le (by linarith), c_of_one_le (by linarith), c_of_nonpos (by linarith),
    c_of_nonpos (by linarith)]
  ring

theorem c_natCast_sub (m k : ℕ) : c ((m : ℝ) - k) = if k < m then 1 else 0 := by
  split_ifs with h
  · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
    exact c_of_one_le (by linarith)
  · have : (m : ℝ) ≤ k := by exact_mod_cast not_lt.1 h
    exact c_of_nonpos (by linarith)

/-- The corners of the polygon are the boundary vertices of `SquareHemisphere.hemisphere`. -/
theorem rim_natCast {n m k : ℕ} (hm : m < 2 * n) (hk : k < n) :
    rim n m k = if k ∈ SquareHemisphere.rim n m then 1 else 0 := by
  rw [SquareHemisphere.rim, Nat.mod_eq_of_lt hm]
  rcases le_or_gt m n with h | h
  · rw [rim_of_le (by exact_mod_cast h), c_natCast_sub]
    simp [h]
  · rw [rim_of_ge (by exact_mod_cast h.le) hk, ← Nat.cast_sub h.le, c_natCast_sub]
    simp only [not_le.2 h, ite_false, mem_Ico]
    split_ifs <;> first | omega | norm_num

/-! ### The collar, and paths in the collared disk -/

theorem abs_arc_sub_le (n : ℕ) (r s t : ℝ) : arc n r t ≤ arc n r s + |s - t| := by
  have h1 := abs_sub_le r s t
  have h2 := abs_sub_le r t s
  rw [abs_sub_comm t s] at h2
  unfold arc
  rcases min_choice |r - s| (2 * n - |r - s|) with h | h <;> rw [h]
  · exact (min_le_left _ _).trans h1
  · exact (min_le_right _ _).trans (by linarith)

theorem arc_triangle {n : ℕ} {r s t : ℝ} (hr : 0 ≤ r) (hr2 : r ≤ 2 * n) (hs : 0 ≤ s)
    (hs2 : s ≤ 2 * n) (ht : 0 ≤ t) (ht2 : t ≤ 2 * n) : arc n r t ≤ arc n r s + arc n s t := by
  have h1 := min_le_left |r - t| (2 * n - |r - t|)
  have h2 := min_le_right |r - t| (2 * n - |r - t|)
  unfold arc
  rcases min_choice |r - s| (2 * n - |r - s|) with h | h <;>
  rcases min_choice |s - t| (2 * n - |s - t|) with h' | h' <;> rw [h, h'] <;>
  rcases abs_cases (r - s) with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
  rcases abs_cases (s - t) with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
  rcases abs_cases (r - t) with ⟨d, d'⟩ | ⟨d, d'⟩ <;>
  rw [a, b] <;> rw [d] at h1 h2 ⊢ <;> linarith

theorem arc_two_mul {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2 * n) :
    arc n s (2 * n) = arc n s 0 := by
  rw [arc, arc, sub_zero, abs_of_nonneg hs, abs_of_nonpos (by linarith), min_comm]
  congr 1 <;> ring

/-- A point of the collared disk: `inl (t, h)` is the point of the collar over the rim parameter
`t ∈ [0, 2n]` at height `h ∈ [0, 1/2]`; `inr x` is a point of the polygon, seen in the cube. -/
abbrev Pt := (ℝ × ℝ) ⊕ (ℕ → ℝ)

/-- Elementary moves with their lengths. The moves `cube` go straight through the cube, so they
are at least as good as any path in the tiled polygon. -/
inductive Move (n : ℕ) : Pt → Pt → ℝ → Prop
  /-- a straight move in the collar, measured in `ℓ¹` -/
  | collar {t h t' h' : ℝ} (ht : 0 ≤ t) (ht2 : t ≤ 2 * n) (ht' : 0 ≤ t') (ht2' : t' ≤ 2 * n) :
      Move n (.inl (t, h)) (.inl (t', h')) (|t - t'| + |h - h'|)
  /-- the parameters `0` and `2n` are the same point -/
  | wrap (h : ℝ) : Move n (.inl (0, h)) (.inl (2 * n, h)) 0
  /-- the same in the other direction -/
  | unwrap (h : ℝ) : Move n (.inl (2 * n, h)) (.inl (0, h)) 0
  /-- from the bottom of the collar into the polygon -/
  | enter {t : ℝ} (ht : 0 ≤ t) (ht2 : t ≤ 2 * n) : Move n (.inl (t, 0)) (.inr (rim n t)) 0
  /-- from the polygon to the bottom of the collar -/
  | leave {t : ℝ} (ht : 0 ≤ t) (ht2 : t ≤ 2 * n) : Move n (.inr (rim n t)) (.inl (t, 0)) 0
  /-- through the cube, measured in `ℓ¹` -/
  | cube (x y : ℕ → ℝ) : Move n (.inr x) (.inr y) (l1 n x y)

/-- A path is a finite chain of moves; its length is the sum of their lengths. -/
inductive Path (n : ℕ) : Pt → Pt → ℝ → Prop
  | nil (p : Pt) : Path n p p 0
  | snoc {p q r : Pt} {L l : ℝ} : Path n p q L → Move n q r l → Path n p r (L + l)

/-- Cheapest way from the outer rim point `s` to the point `x` of the cube, entering at the best
rim parameter. -/
def entry (n : ℕ) (s : ℝ) (x : ℕ → ℝ) : ℝ :=
  ⨅ u : Set.Icc (0 : ℝ) (2 * n), 1 / 2 + arc n s u + l1 n (rim n u) x

theorem arc_nonneg {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2 * n) (ht : 0 ≤ t)
    (ht2 : t ≤ 2 * n) : 0 ≤ arc n s t :=
  le_min (abs_nonneg _) (sub_nonneg.2 (abs_le.2 ⟨by linarith, by linarith⟩))

theorem bddBelow_entry {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2 * n) (x : ℕ → ℝ) :
    BddBelow (Set.range fun u : Set.Icc (0 : ℝ) (2 * n) =>
      1 / 2 + arc n s u + l1 n (rim n u) x) :=
  ⟨0, by
    rintro _ ⟨u, rfl⟩
    have := arc_nonneg hs hs2 u.2.1 u.2.2
    have := l1_nonneg n (rim n u) x
    positivity⟩

theorem entry_le {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2 * n) (x y : ℕ → ℝ) :
    entry n s y ≤ entry n s x + l1 n x y := by
  have : Nonempty (Set.Icc (0 : ℝ) (2 * n)) := ⟨⟨s, hs, hs2⟩⟩
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun u => ?_
  have h1 : entry n s y ≤ 1 / 2 + arc n s u + l1 n (rim n u) y :=
    ciInf_le (bddBelow_entry hs hs2 y) u
  linarith [l1_triangle n (rim n u) x y]

theorem entry_rim_le {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2 * n) (ht : 0 ≤ t)
    (ht2 : t ≤ 2 * n) : entry n s (rim n t) ≤ 1 / 2 + arc n s t := by
  refine (ciInf_le (bddBelow_entry hs hs2 _) ⟨t, ht, ht2⟩).trans_eq ?_
  simp [l1]

/-- Two crossings of the collar pay for the defect of the polygon. -/
theorem arc_le_entry {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2 * n) (ht : 0 ≤ t)
    (ht2 : t ≤ 2 * n) : arc n s t ≤ entry n s (rim n t) + 1 / 2 := by
  have : Nonempty (Set.Icc (0 : ℝ) (2 * n)) := ⟨⟨s, hs, hs2⟩⟩
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun u => ?_
  linarith [arc_triangle hs hs2 u.2.1 u.2.2 ht ht2, arc_le_l1_rim u.2.1 u.2.2 ht ht2]

/-- The potential: a lower bound for the distance from the outer rim point `s`. -/
def pot (n : ℕ) (s : ℝ) : Pt → ℝ
  | .inl (t, h) => min (arc n s t + (1 / 2 - h)) (h + entry n s (rim n t))
  | .inr x => entry n s x

theorem entry_congr {n : ℕ} {s : ℝ} {x y : ℕ → ℝ} (h : ∀ k < n, x k = y k) :
    entry n s x = entry n s y := by
  have : ∀ z, l1 n z x = l1 n z y := fun z =>
    sum_congr rfl fun k hk => by rw [h k (mem_range.1 hk)]
  simp only [entry, this]

/-- The potential grows by at most the length of a move. -/
theorem pot_le_of_move {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2 * n) {p q : Pt} {l : ℝ}
    (h : Move n p q l) : pot n s q ≤ pot n s p + l := by
  have wrap : entry n s (rim n (2 * n)) = entry n s (rim n 0) :=
    entry_congr fun k hk => rim_two_mul hk
  cases h with
  | @collar t h t' h' ht ht2 ht' ht2' =>
    have h1 := abs_arc_sub_le n s t t'
    have h2 := entry_le hs hs2 (rim n t) (rim n t')
    have h3 := l1_rim_le ht ht2 ht' ht2'
    have h4 := le_abs_self (h - h')
    have h5 := neg_le_abs (h - h')
    simp only [pot]
    rcases min_choice (arc n s t + (1 / 2 - h)) (h + entry n s (rim n t)) with e | e <;> rw [e]
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  | wrap h => simp only [pot]; rw [arc_two_mul hs hs2, wrap, add_zero]
  | unwrap h => simp only [pot]; rw [arc_two_mul hs hs2, wrap, add_zero]
  | @enter t ht ht2 =>
    simp only [pot]
    rw [add_zero, sub_zero, zero_add]
    exact le_min (by linarith [entry_rim_le hs hs2 ht ht2]) le_rfl
  | @leave t ht ht2 =>
    simp only [pot]
    rw [add_zero, sub_zero, zero_add]
    exact min_le_right _ _
  | cube x y => exact entry_le hs hs2 x y

/-- **The collared rhombus disk has no shortcuts.** Every path between the points `s` and `t` of
its outer rim, a circle of length `2n`, is at least as long as the arc between them. -/
theorem arc_le_of_path {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2 * n) (ht : 0 ≤ t)
    (ht2 : t ≤ 2 * n) {L : ℝ} (h : Path n (.inl (s, 1 / 2)) (.inl (t, 1 / 2)) L) :
    arc n s t ≤ L := by
  have key : ∀ {p q : Pt} {L : ℝ}, Path n p q L → pot n s q ≤ pot n s p + L := by
    intro p q L h
    induction h with
    | nil => simp
    | snoc _ m ih => linarith [pot_le_of_move hs hs2 m]
  have h1 := key h
  have h2 : pot n s (.inl (s, 1 / 2)) ≤ 0 := by
    simp only [pot]
    refine (min_le_left _ _).trans_eq ?_
    rw [arc_self]
    ring
  have h3 : arc n s t ≤ pot n s (.inl (t, 1 / 2)) := by
    simp only [pot]
    refine le_min (by linarith) ?_
    linarith [arc_le_entry hs hs2 ht ht2]
  linarith

/-! ### The areas -/

/-- Number of unit `ℓ¹` cells: the squares of the hemisphere and `2n` collar pieces of area `1/2`.
-/
def cells (n : ℕ) (hn : 1 ≤ n) : ℝ :=
  Fintype.card (SquareHemisphere.hemisphere n hn).Cell + 2 * n * (1 / 2)

theorem cells_eq (n : ℕ) (hn : 1 ≤ n) : cells n hn = n * (n + 1) / 2 := by
  have h2 : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  rw [cells, SquareHemisphere.card_hemisphere, Nat.cast_div h2 (by norm_num), Nat.cast_mul,
    Nat.cast_sub hn]
  push_cast
  ring

/-- Area of the disk for a density `d` of the `ℓ¹` plane, after scaling the rim from length `2n`
to length `2π`. -/
def scaledArea (d : ℝ) (n : ℕ) (hn : 1 ≤ n) : ℝ := d * cells n hn * (Real.pi / n) ^ 2

theorem scaledArea_eq (d : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    scaledArea d n hn = d * (Real.pi ^ 2 / 2 * (1 + 1 / n)) := by
  have : (n : ℝ) ≠ 0 := by positivity
  rw [scaledArea, cells_eq]
  field_simp

/-- Gromov mass of the rhombus disk with rim length `2π`. -/
def massArea (n : ℕ) (hn : 1 ≤ n) : ℝ :=
  scaledArea (FinslerAreaComparison.gromovMassDensity FinslerAreaComparison.l1Ball) n hn

theorem massArea_eq (n : ℕ) (hn : 1 ≤ n) :
    massArea n hn = Real.pi ^ 2 / 2 * (1 + 1 / n) := by
  rw [massArea, scaledArea_eq, FinslerAreaComparison.gromovMassDensity_l1Ball, one_mul]

/-- **Gromov's conjecture fails for Gromov's mass.** For `n ≥ 4` the collared rhombus disk, a
reversible Finsler disk without shortcuts, has mass less than the `2π` of the hemisphere. -/
theorem massArea_lt_two_pi {n : ℕ} (hn : 4 ≤ n) :
    massArea n (by omega) < 2 * Real.pi := by
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (1 : ℝ) / n ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
  have h1 := Real.pi_lt_d2
  have h0 := Real.pi_pos
  rw [massArea_eq]
  nlinarith

/-- For `n ≤ 3` the disk is too coarse. -/
theorem two_pi_lt_massArea {n : ℕ} (h1 : 1 ≤ n) (h3 : n ≤ 3) :
    2 * Real.pi < massArea n h1 := by
  have h3' : (n : ℝ) ≤ 3 := by exact_mod_cast h3
  have h1' : (0 : ℝ) < n := by exact_mod_cast h1
  have h : (1 : ℝ) / 3 ≤ 1 / n := one_div_le_one_div_of_le h1' h3'
  have h2 := Real.pi_gt_three
  rw [massArea_eq]
  nlinarith [Real.pi_pos]

/-- The masses decrease to `π²/2`, which is `π/4 ≈ 78.5 %` of `2π`. -/
theorem tendsto_massArea :
    Filter.Tendsto (fun n : ℕ => massArea (n + 1) (by omega)) Filter.atTop
      (nhds (Real.pi ^ 2 / 2)) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have h' := h.const_mul (Real.pi ^ 2 / 2)
  rw [add_zero, mul_one] at h'
  refine h'.congr fun n => ?_
  rw [massArea_eq]
  push_cast
  rfl

/-- The Holmes–Thompson area of the same disk is `2π (1 + 1/n)`. -/
theorem htArea_eq (n : ℕ) (hn : 1 ≤ n) :
    scaledArea (FinslerArea.holmesThompsonDensity FinslerAreaComparison.l1Ball) n hn =
      2 * Real.pi * (1 + 1 / n) := by
  rw [scaledArea_eq, FinslerAreaComparison.holmesThompsonDensity_l1Ball]
  field_simp
  norm_num

/-- The Busemann–Hausdorff area of the same disk is `(π³/4) (1 + 1/n)`. -/
theorem busemannArea_eq (n : ℕ) (hn : 1 ≤ n) :
    scaledArea (FinslerArea.busemannDensity FinslerAreaComparison.l1Ball) n hn =
      Real.pi ^ 3 / 4 * (1 + 1 / n) := by
  rw [scaledArea_eq, FinslerAreaComparison.busemannDensity_l1Ball]
  ring

end RhombusDisk

end

end
