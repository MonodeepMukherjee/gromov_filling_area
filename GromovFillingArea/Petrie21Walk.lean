/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.Petrie21Word
public import Mathlib.Data.List.Chain

/-!
# Enumeration of the words of the Petrie-cube calibration

The twenty-one boundary functions have values in twenty-two unit cells `0, …, 21`. A list
`F = [F_0, …, F_20]` of cells is admissible (`Adm`) if `|F_i - F_{i+1}| ≤ 1` and
`|F_0 + F_20 - 21| ≤ 1`. The six middle cells `8, …, 13` have the same weights, so the calibration
only sees the merged word `F.map mrg` with letters `0, …, 16`.

The inequality `Bound` is invariant under the shift and the reversal, so it is enough to check
words whose code (base `32`, last letter most significant) is maximal among the 84 images
(`Canonical`).

* `ivl l`: the interval of cells in which the first cell of an admissible list with merged word
  `l …` can lie; it prunes words that no admissible list has;
* `walk`: a depth-first enumeration of the canonical words, from the last letter to the first; at
  each one it takes the next certificate from a list and runs `leaf`;
* `walk_sound`, `bound_of_canonical`: the enumeration is complete, and canonical words suffice.
-/

@[expose] public section

namespace Petrie21Calibration

/-! ### Words -/

/-- Consecutive cells differ by at most one. -/
def Near (a b : ℕ) : Prop := a ≤ b + 1 ∧ b ≤ a + 1

theorem near_symm {a b : ℕ} (h : Near a b) : Near b a := ⟨h.2, h.1⟩

/-- Merging of the six middle cells `8, …, 13`. -/
def mrg (a : ℕ) : ℕ := if a ≤ 7 then a else if a ≤ 13 then 8 else a - 5

theorem mrg_refl {a : ℕ} (h : a ≤ 21) : mrg (21 - a) = 16 - mrg a := by
  unfold mrg
  split_ifs <;> omega

theorem mrg_le {a : ℕ} (h : a ≤ 21) : mrg a ≤ 16 := by
  unfold mrg
  split_ifs <;> omega

/-- Admissible lists of twenty-one cells. -/
def Adm (l : List ℕ) : Prop :=
  l.length = 21 ∧ (∀ a ∈ l, a ≤ 21) ∧ (l ++ [21 - l.headD 0]).IsChain Near

/-- The shift of a list of cells. -/
def rotF : List ℕ → List ℕ
  | [] => []
  | a :: t => t ++ [21 - a]

theorem map_rotF {F : List ℕ} (h : ∀ a ∈ F, a ≤ 21) :
    (rotF F).map mrg = rotL (F.map mrg) := by
  cases F with
  | nil => rfl
  | cons a t => simp [rotF, rotL, mrg_refl (h a List.mem_cons_self)]

theorem adm_rotF {l : List ℕ} (h : Adm l) : Adm (rotF l) := by
  obtain ⟨hl, hd, hc⟩ := h
  match l, hl with
  | a :: b :: t, hl =>
    have ha := hd a (by simp)
    have hb := hd b (by simp)
    refine ⟨by simpa [rotF] using hl, ?_, ?_⟩
    · intro c hc'
      simp only [rotF, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hc' | rfl
      · exact hd c (List.mem_cons_of_mem _ hc')
      · omega
    · simp only [rotF, List.headD_cons, List.cons_append] at hc ⊢
      have hc' := List.isChain_cons_cons.1 hc
      rw [← List.cons_append, List.isChain_append]
      refine ⟨by simpa using hc'.2, by simp, ?_⟩
      intro x hx y hy
      simp only [Option.mem_def] at hx hy
      have hx' : x = 21 - a := by
        have : (b :: (t ++ [21 - a])).getLast? = some (21 - a) := by
          rw [← List.cons_append, List.getLast?_append]
          simp
        rw [this] at hx
        exact (Option.some.inj hx).symm
      have hy' : y = 21 - b := by simpa using hy.symm
      have := hc'.1
      unfold Near at this ⊢
      omega

theorem adm_iterate {l : List ℕ} (h : Adm l) (i : ℕ) : Adm (rotF^[i] l) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact adm_rotF ih

theorem adm_reverse {l : List ℕ} (h : Adm l) : Adm l.reverse := by
  obtain ⟨hl, hd, hc⟩ := h
  refine ⟨by simpa using hl, fun a ha => hd a (List.mem_reverse.1 ha), ?_⟩
  rcases List.eq_nil_or_concat l with rfl | ⟨t, b, rfl⟩
  · simp at hl
  · rw [List.concat_eq_append] at *
    match t, hl with
    | a :: t, hl =>
      have ha := hd a (by simp)
      have hb := hd b (by simp)
      rw [List.isChain_append] at hc ⊢
      refine ⟨List.isChain_reverse.2 (hc.1.imp fun _ _ h => near_symm h), by simp, ?_⟩
      have h1 := hc.2.2 b (Option.mem_def.2 List.getLast?_concat) (21 - a) (by simp)
      intro x hx y hy
      have hx' : x = a := by
        rw [List.getLast?_reverse] at hx
        simpa using hx.symm
      have hy' : y = 21 - b := by simpa using hy.symm
      unfold Near at h1 ⊢
      omega

theorem map_iterate {F : List ℕ} (h : Adm F) (i : ℕ) :
    (rotF^[i] F).map mrg = rotL^[i] (F.map mrg) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      map_rotF (adm_iterate h i).2.1, ih]

/-- Words: twenty-one letters in `{0, …, 16}`. -/
def Good (l : List ℕ) : Prop := l.length = 21 ∧ ∀ a ∈ l, a ≤ 16

theorem good_map {F : List ℕ} (h : Adm F) : Good (F.map mrg) := by
  refine ⟨by simpa using h.1, fun a ha => ?_⟩
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  exact mrg_le (h.2.1 b hb)

theorem good_rotL {l : List ℕ} (h : Good l) : Good (rotL l) := by
  obtain ⟨hl, hd⟩ := h
  match l, hl with
  | a :: t, hl =>
    refine ⟨by simpa [rotL] using hl, fun c hc => ?_⟩
    simp only [rotL, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact hd c (List.mem_cons_of_mem _ hc)
    · omega

theorem good_iterate {l : List ℕ} (h : Good l) (i : ℕ) : Good (rotL^[i] l) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact good_rotL ih

theorem good_reverse {l : List ℕ} (h : Good l) : Good l.reverse :=
  ⟨by simpa using h.1, fun a ha => h.2 a (List.mem_reverse.1 ha)⟩

theorem bound_of_iterate {l : List ℕ} (h : Good l) : ∀ i : ℕ, Bound (rotL^[i] l) → Bound l
  | 0, h' => h'
  | i + 1, h' => by
    rw [Function.iterate_succ_apply'] at h'
    have hi := good_iterate h i
    exact bound_of_iterate h i (bound_of_rotL hi.1 hi.2 h')

/-! ### Codes and canonical words -/

/-- The code of a word: base `32`, the last entry is the most significant digit. -/
def code : List ℕ → ℕ
  | [] => 0
  | a :: t => a + 32 * code t

/-- The shift on codes. -/
def rotc (y : ℕ) : ℕ :=
  Nat.add (Nat.div y 32) (Nat.mul 1267650600228229401496703205376 (Nat.sub 16 (Nat.mod y 32)))

theorem code_append (b : ℕ) : ∀ t : List ℕ, code (t ++ [b]) = code t + 32 ^ t.length * b
  | [] => by simp [code]
  | a :: t => by
    simp only [List.cons_append, code, code_append b t, List.length_cons]
    ring

theorem code_lt : ∀ t : List ℕ, (∀ a ∈ t, a ≤ 16) → code t < 32 ^ t.length
  | [], _ => by simp [code]
  | a :: t, h => by
    have h1 := h a List.mem_cons_self
    have h2 := code_lt t fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [code, List.length_cons, pow_succ]
    omega

theorem code_rotL {l : List ℕ} (hl : l.length = 21) (hd : ∀ a ∈ l, a ≤ 16) :
    code (rotL l) = rotc (code l) := by
  match l, hl with
  | a :: t, hl =>
    have ha := hd a List.mem_cons_self
    have ht : t.length = 20 := by simpa using hl
    change code (t ++ [16 - a]) =
      (code (a :: t)) / 32 + 1267650600228229401496703205376 * (16 - code (a :: t) % 32)
    rw [code_append, ht]
    simp only [code]
    have h1 : (a + 32 * code t) / 32 = code t := by omega
    have h2 : (a + 32 * code t) % 32 = a := by omega
    rw [h1, h2]
    norm_num

theorem code_iterate {l : List ℕ} (h : Good l) (i : ℕ) :
    rotc^[i] (code l) = code (rotL^[i] l) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi := good_iterate h i
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, code_rotL hi.1 hi.2]

/-- `rotc^[i] y ≤ x` for all `i < r`. -/
noncomputable def below (x r : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih y => cond (Nat.ble y x) (ih (rotc y)) false) r

theorem below_of_forall (x : ℕ) : ∀ (r y : ℕ), (∀ i < r, rotc^[i] y ≤ x) → below x r y = true
  | 0, _, _ => rfl
  | r + 1, y, h => by
    change cond (Nat.ble y x) (below x r (rotc y)) false = true
    rw [show Nat.ble y x = true from Nat.ble_eq_true_of_le (h 0 (by omega))]
    refine below_of_forall x r (rotc y) fun i hi => ?_
    rw [← Function.iterate_succ_apply]
    exact h (i + 1) (by omega)

/-- A word whose code is maximal among its 84 images. -/
def Canonical (l : List ℕ) : Prop :=
  (∀ i < 42, code (rotL^[i] l) ≤ code l) ∧ ∀ i < 42, code (rotL^[i] l.reverse) ≤ code l

/-- **Canonical words suffice**: induction on the code, from the top. -/
theorem bound_of_canonical (H : ∀ F, Adm F → Canonical (F.map mrg) → Bound (F.map mrg))
    (F : List ℕ) (h : Adm F) : Bound (F.map mrg) := by
  obtain ⟨n, hn⟩ : ∃ n, n = 32 ^ 21 - code (F.map mrg) := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    have lt21 : ∀ l', Good l' → code l' < 32 ^ 21 := fun l' h' => by
      have := code_lt l' h'.2
      rwa [h'.1] at this
    have hG := good_map h
    by_cases hc : Canonical (F.map mrg)
    · exact H F h hc
    · unfold Canonical at hc
      rw [not_and_or] at hc
      push Not at hc
      rcases hc with ⟨i, -, hi⟩ | ⟨i, -, hi⟩
      · have h' := adm_iterate h i
        have := lt21 _ (good_iterate hG i)
        have e := map_iterate h i
        refine bound_of_iterate hG i ?_
        rw [← e] at hi this ⊢
        exact ih _ (by omega) _ h' rfl
      · have h' := adm_iterate (adm_reverse h) i
        have := lt21 _ (good_iterate (good_reverse hG) i)
        have e := map_iterate (adm_reverse h) i
        rw [List.map_reverse] at e
        refine bound_of_reverse hG.1 hG.2 (bound_of_iterate (good_reverse hG) i ?_)
        rw [← e] at hi this ⊢
        exact ih _ (by omega) _ h' rfl

/-! ### Pruning -/

theorem rotL_iterate_append (t : List ℕ) : ∀ s : List ℕ,
    rotL^[s.length] (s ++ t) = t ++ s.map (16 - ·)
  | [] => by simp
  | a :: s => by
    rw [List.length_cons, Function.iterate_succ_apply]
    change rotL^[s.length] (s ++ t ++ [16 - a]) = _
    rw [List.append_assoc, rotL_iterate_append (t ++ [16 - a]) s]
    simp

/-- The last entry of an image is at most the last entry of a canonical word. -/
theorem last_le {M N : List ℕ} {b h : ℕ} (hM : M.length = N.length) (hN : ∀ a ∈ N, a ≤ 16)
    (hc : code (M ++ [b]) ≤ code (N ++ [h])) : b ≤ h := by
  rw [code_append, code_append, hM] at hc
  have h1 := code_lt N hN
  by_contra hb
  have h2 : 32 ^ N.length * (h + 1) ≤ 32 ^ N.length * b := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add, Nat.mul_one] at h2
  omega

/-- In a canonical word with last entry `h` all entries lie in `[16 - h, h]`. -/
theorem canonical_range {N : List ℕ} {h : ℕ} (hA : Good (N ++ [h])) (hC : Canonical (N ++ [h]))
    {a : ℕ} (ha : a ∈ N ++ [h]) : 16 - h ≤ a ∧ a ≤ h := by
  obtain ⟨s, t, hst⟩ := List.append_of_mem ha
  have hN : ∀ a ∈ N, a ≤ 16 := fun b hb => hA.2 b (by simp [hb])
  have hlen : N.length = 20 := by simpa using hA.1
  have ha14 := hA.2 a ha
  have hs : s.length + t.length = 20 := by
    have := congrArg List.length hst
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  have e1 : rotL^[s.length + 1] (N ++ [h]) = (t ++ s.map (16 - ·)) ++ [16 - a] := by
    have := rotL_iterate_append t (s ++ [a])
    simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
      List.map_append, List.map_cons, List.map_nil] at this
    rw [hst, List.append_assoc]
    simpa using this
  have h1 := hC.1 (s.length + 1) (by omega)
  rw [e1] at h1
  have h2 := last_le (by simp; omega) hN h1
  refine ⟨by omega, ?_⟩
  rcases t.eq_nil_or_concat with rfl | ⟨t', b, rfl⟩
  · have := (List.append_inj' hst rfl).2
    simp only [List.cons.injEq, and_true] at this
    exact this.symm.le
  · have hlt : s.length + 1 ≤ 20 := by simp at hs; omega
    have e2 : rotL^[21] (N ++ [h]) = (N ++ [h]).map (16 - ·) := by
      have := rotL_iterate_append [] (N ++ [h])
      rwa [hA.1, List.append_nil, List.nil_append] at this
    have e3 : rotL^[s.length + 1 + 21] (N ++ [h]) =
        ((t' ++ [b]).map (16 - ·) ++ (s.map (16 - ·)).map (16 - ·)) ++ [16 - (16 - a)] := by
      rw [Function.iterate_add_apply, e2, hst]
      have := rotL_iterate_append ((t' ++ [b]).map (16 - ·)) ((s ++ [a]).map (16 - ·))
      simp only [List.length_map, List.length_append, List.length_cons, List.length_nil,
        List.map_append, List.map_cons, List.map_nil, List.append_assoc] at this ⊢
      simpa using this
    have h3 := hC.1 (s.length + 1 + 21) (by omega)
    rw [e3] at h3
    have h4 := last_le (by simp at hs ⊢; omega) hN h3
    omega

/-- Along a chain the entries change by at most one per step. -/
theorem chain_reach (x : ℕ) (l : List ℕ) : ∀ pre : List ℕ, (pre ++ x :: l).IsChain Near →
    x ≤ (pre ++ x :: l).headD 0 + pre.length
  | [], _ => by simp
  | a :: pre, h => by
    have h1 := chain_reach x l pre (by simpa using h.tail)
    have h2 : Near a ((pre ++ x :: l).headD 0) := by
      cases pre with
      | nil => simpa using (List.isChain_cons_cons.1 h).1
      | cons b pre => simpa using (List.isChain_cons_cons.1 h).1
    unfold Near at h2
    simp only [List.cons_append, List.headD_cons, List.length_cons]
    omega

/-- The least cell with merged letter `y`. -/
noncomputable def loc (y : ℕ) : ℕ := cond (Nat.ble y 8) y (Nat.add y 5)

/-- The greatest cell with merged letter `y`. -/
noncomputable def hic (y : ℕ) : ℕ := cond (Nat.ble y 7) y (Nat.add y 5)

/-- The least possible cell of the letter `y` before a cell `≥ lo`. -/
noncomputable def loN (lo y : ℕ) : ℕ :=
  cond (Nat.ble (Nat.sub lo 1) (loc y)) (loc y) (Nat.sub lo 1)

/-- The greatest possible cell of the letter `y` before a cell `≤ hi`. -/
noncomputable def hiN (hi y : ℕ) : ℕ :=
  cond (Nat.ble (Nat.add hi 1) (hic y)) (Nat.add hi 1) (hic y)

theorem cond_ble (a b x y : ℕ) : cond (Nat.ble a b) x y = if a ≤ b then x else y := by
  split_ifs with h
  · rw [Nat.ble_eq_true_of_le h]; rfl
  · cases h1 : Nat.ble a b
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true h1) h

theorem loc_eq (y : ℕ) : loc y = if y ≤ 8 then y else y + 5 := cond_ble _ _ _ _

theorem hic_eq (y : ℕ) : hic y = if y ≤ 7 then y else y + 5 := cond_ble _ _ _ _

theorem loN_eq (lo y : ℕ) : loN lo y = if lo - 1 ≤ loc y then loc y else lo - 1 :=
  cond_ble _ _ _ _

theorem hiN_eq (hi y : ℕ) : hiN hi y = if hi + 1 ≤ hic y then hi + 1 else hic y :=
  cond_ble _ _ _ _

theorem loc_le_le_hic (a : ℕ) : loc (mrg a) ≤ a ∧ a ≤ hic (mrg a) := by
  rw [loc_eq, hic_eq]
  unfold mrg
  split_ifs <;> omega

/-- The interval of possible first cells of a merged word. -/
noncomputable def ivl : List ℕ → ℕ × ℕ
  | [] => (0, 21)
  | [y] => (loc y, hic y)
  | y :: x :: l => (loN (ivl (x :: l)).1 y, hiN (ivl (x :: l)).2 y)

theorem ivl_spec : ∀ (a : ℕ) (L : List ℕ), (a :: L).IsChain Near →
    (ivl ((a :: L).map mrg)).1 ≤ a ∧ a ≤ (ivl ((a :: L).map mrg)).2
  | a, [], _ => loc_le_le_hic a
  | a, b :: L, h => by
    have h1 := ivl_spec b L h.tail
    have h2 : Near a b := (List.isChain_cons_cons.1 h).1
    have h3 := loc_le_le_hic a
    have e : ivl ((a :: b :: L).map mrg) = (loN (ivl ((b :: L).map mrg)).1 (mrg a),
      hiN (ivl ((b :: L).map mrg)).2 (mrg a)) := rfl
    unfold Near at h2
    rw [e]
    simp only [loN_eq, hiN_eq]
    split_ifs <;> omega

/-- All admissible lists whose merged word is canonical and ends in `l` satisfy the bound. -/
def Cov (m : ℕ) (l : List ℕ) : Prop :=
  ∀ pre L : List ℕ, pre.length = m → L.map mrg = l → Adm (pre ++ L) →
    Canonical ((pre ++ L).map mrg) → Bound ((pre ++ L).map mrg)

theorem closure_bound {F : List ℕ} {f : ℕ} (hA : Adm F) (hL : F.getLast? = some f) :
    F.headD 0 + f ≤ 22 := by
  have h1 := (List.isChain_append.1 hA.2.2).2.2 f (by simp [hL]) (21 - F.headD 0) (by simp)
  have h2 : F.headD 0 ≤ 21 := by
    match F, hA.1 with
    | a :: t, _ => exact hA.2.1 a List.mem_cons_self
  unfold Near at h1
  omega

/-- The test of a new first letter `y` with `m` letters still to come, top letter `h`. -/
noncomputable def guard (h m lo hi y : ℕ) : Bool :=
  cond (Nat.ble (Nat.sub 16 h) y) (cond (Nat.ble y h) (cond (Nat.ble lo hi)
    (Nat.ble (Nat.add lo (loc h)) (Nat.add 22 m)) false) false) false

theorem guard_of {h m lo hi y : ℕ} (h1 : 16 - h ≤ y) (h2 : y ≤ h) (h3 : lo ≤ hi)
    (h4 : lo + loc h ≤ 22 + m) : guard h m lo hi y = true := by
  have e1 : Nat.ble (Nat.sub 16 h) y = true := Nat.ble_eq_true_of_le h1
  have e2 : Nat.ble y h = true := Nat.ble_eq_true_of_le h2
  have e3 : Nat.ble lo hi = true := Nat.ble_eq_true_of_le h3
  have e4 : Nat.ble (Nat.add lo (loc h)) (Nat.add 22 m) = true := Nat.ble_eq_true_of_le h4
  unfold guard
  rw [e1, e2, e3, e4]
  rfl

/-- One step of the enumeration. -/
theorem cov_step {h m x : ℕ} {l : List ℕ} (hl : (x :: l).getLast? = some h)
    (H : ∀ y, y + 1 = x ∨ y = x ∨ y = x + 1 →
      guard h m (ivl (y :: x :: l)).1 (ivl (y :: x :: l)).2 y = true → Cov m (y :: x :: l)) :
    Cov (m + 1) (x :: l) := by
  intro pre L hpre hL hA hC
  rcases pre.eq_nil_or_concat with rfl | ⟨pre, x', rfl⟩
  · simp at hpre
  have hpre' : pre.length = m := by simpa using hpre
  match L, hL with
  | a :: L, hL =>
  rw [List.concat_eq_append, List.append_assoc, List.singleton_append] at hA hC ⊢
  have hmap : (x' :: a :: L).map mrg = mrg x' :: x :: l := by rw [List.map_cons, hL]
  have hax : mrg a = x := (List.cons.inj hL).1
  refine H (mrg x') ?_ ?_ pre (x' :: a :: L) hpre' hmap hA hC
  all_goals
    have hchain := (List.isChain_append.1 hA.2.2).1
    have hch2 := (List.isChain_append.1 hchain).2.1
    have hn : Near x' a := (List.isChain_cons_cons.1 hch2).1
  · rw [← hax]
    unfold Near at hn
    unfold mrg
    split_ifs <;> omega
  · obtain ⟨f, hf⟩ : ∃ f, (a :: L).getLast? = some f := by
      cases hg : (a :: L).getLast? with
      | none => simp [List.getLast?_eq_none_iff] at hg
      | some f => exact ⟨f, rfl⟩
    have hfh : mrg f = h := by
      have := List.getLast?_map (f := mrg) (l := a :: L)
      rw [hL, hl, hf] at this
      exact (Option.some.inj this).symm
    have hlast : (pre ++ x' :: a :: L).getLast? = some f := by
      rw [List.getLast?_append, List.getLast?_cons_cons, hf]
      rfl
    have hlast' : ((pre ++ x' :: a :: L).map mrg).getLast? = some h := by
      rw [List.getLast?_map, hlast, ← hfh]
      rfl
    obtain ⟨N, hN⟩ : ∃ N, (pre ++ x' :: a :: L).map mrg = N ++ [h] :=
      List.getLast?_eq_some_iff.1 hlast'
    have hG := good_map hA
    have hr := canonical_range (hN ▸ hG) (hN ▸ hC) (a := mrg x') (by
      rw [← hN]
      exact List.mem_map_of_mem (by simp))
    have hi := ivl_spec x' (a :: L) hch2
    have hreach := chain_reach x' (a :: L) pre hchain
    have hcl := closure_bound hA hlast
    have hff := (loc_le_le_hic f).1
    rw [hmap] at hi
    rw [hfh] at hff
    exact guard_of hr.1 hr.2 (hi.1.trans hi.2) (by omega)

/-! ### The walk -/

/-- The type of the walk below a node. -/
abbrev WalkT : Type :=
  ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → (List ℕ → Bool) → Bool

/-- Prepend the letter `y` with the interval `[lo, hi]` and continue with `f`, or skip it. -/
noncomputable def visit (h m : ℕ) (f : WalkT) (y : ℕ) (l : List ℕ) (c d p lo hi : ℕ)
    (cs : List ℕ) (k : List ℕ → Bool) : Bool :=
  cond (guard h m lo hi y) (f y (y :: l) (Nat.add y (Nat.mul 32 c)) (Nat.add d (Nat.mul p y))
    (Nat.mul 32 p) lo hi cs k) (k cs)

/-- Depth-first enumeration of the canonical words with last letter `h`. The arguments are the
number `m` of letters still to be chosen, the first letter `x` of the current list `l`, the codes
`c` of `l` and `d` of its reverse, `p = 32 ^ length l`, the interval `[lo, hi]` of `l`, the
remaining certificates `cs` and a continuation `k`. -/
noncomputable def walk (h m : ℕ) : WalkT :=
  Nat.rec (motive := fun _ => WalkT)
    (fun _ l c d _ _ _ cs k =>
      cond (cond (below c 42 c) (below c 42 d) false)
        (List.rec (motive := fun _ => Bool) false
          (fun D cs' _ => cond (leaf l D) (k cs') false) cs)
        (k cs))
    (fun m ih x l c d p lo hi cs k =>
      (fun k2 => cond (Nat.ble 1 x)
        (visit h m ih (Nat.sub x 1) l c d p (loN lo (Nat.sub x 1)) (hiN hi (Nat.sub x 1)) cs k2)
        (k2 cs))
      (fun cs2 => visit h m ih x l c d p (loN lo x) (hiN hi x) cs2
        (fun cs3 => visit h m ih (Nat.succ x) l c d p (loN lo (Nat.succ x)) (hiN hi (Nat.succ x))
          cs3 k))) m

/-- The walk below the node `l`, started with its codes and its interval. -/
noncomputable def run (h m x : ℕ) (l cs : List ℕ) (k : List ℕ → Bool) : Bool :=
  walk h m x l (code l) (code l.reverse) (32 ^ l.length) (ivl l).1 (ivl l).2 cs k

theorem run_zero (h x : ℕ) (l cs : List ℕ) (k : List ℕ → Bool) : run h 0 x l cs k =
    cond (cond (below (code l) 42 (code l)) (below (code l) 42 (code l.reverse)) false)
      (List.rec (motive := fun _ => Bool) false
        (fun D cs' _ => cond (leaf l D) (k cs') false) cs) (k cs) := rfl

theorem visit_eq (h m x y : ℕ) (l cs : List ℕ) (k : List ℕ → Bool) :
    visit h m (walk h m) y (x :: l) (code (x :: l)) (code (x :: l).reverse)
      (32 ^ (x :: l).length) (loN (ivl (x :: l)).1 y) (hiN (ivl (x :: l)).2 y) cs k =
    cond (guard h m (ivl (y :: x :: l)).1 (ivl (y :: x :: l)).2 y)
      (run h m y (y :: x :: l) cs k) (k cs) := by
  have e2 : code (y :: x :: l).reverse =
      Nat.add (code (x :: l).reverse) (Nat.mul (32 ^ (x :: l).length) y) := by
    rw [List.reverse_cons, code_append, List.length_reverse]
    rfl
  have e3 : 32 ^ (y :: x :: l).length = Nat.mul 32 (32 ^ (x :: l).length) := by
    rw [List.length_cons, pow_succ, Nat.mul_comm]
    rfl
  unfold run
  rw [e2, e3]
  rfl

theorem run_succ (h m x : ℕ) (l cs : List ℕ) (k : List ℕ → Bool) :
    run h (m + 1) x (x :: l) cs k =
      (fun k2 => cond (Nat.ble 1 x) (cond (guard h m (ivl ((x - 1) :: x :: l)).1
          (ivl ((x - 1) :: x :: l)).2 (x - 1)) (run h m (x - 1) ((x - 1) :: x :: l) cs k2) (k2 cs))
        (k2 cs))
      (fun cs2 => cond (guard h m (ivl (x :: x :: l)).1 (ivl (x :: x :: l)).2 x)
        (run h m x (x :: x :: l) cs2 (fun cs3 => cond (guard h m (ivl ((x + 1) :: x :: l)).1
          (ivl ((x + 1) :: x :: l)).2 (x + 1)) (run h m (x + 1) ((x + 1) :: x :: l) cs3 k)
            (k cs3)))
        (cond (guard h m (ivl ((x + 1) :: x :: l)).1 (ivl ((x + 1) :: x :: l)).2 (x + 1))
          (run h m (x + 1) ((x + 1) :: x :: l) cs2 k) (k cs2))) := by
  simp only [← visit_eq]
  rfl

theorem cond_true_imp {b : Bool} {x y : Bool} (h : cond b x y = true) :
    (b = true ∧ x = true) ∨ (b = false ∧ y = true) := by
  cases b
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, h⟩

/-- The soundness statement for one node. -/
def WalkSound (h m : ℕ) : Prop :=
  ∀ (x : ℕ) (l : List ℕ) (cs : List ℕ) (k : List ℕ → Bool), (x :: l).length + m = 21 →
    (x :: l).getLast? = some h → run h m x (x :: l) cs k = true →
    Cov m (x :: l) ∧ ∃ cs', k cs' = true

/-- One guarded visit. -/
theorem visit_sound {h m y x : ℕ} (ih : WalkSound h m) {l cs : List ℕ} {k : List ℕ → Bool}
    (hlen : (x :: l).length + (m + 1) = 21) (hl : (x :: l).getLast? = some h)
    (hw : cond (guard h m (ivl (y :: x :: l)).1 (ivl (y :: x :: l)).2 y)
      (run h m y (y :: x :: l) cs k) (k cs) = true) :
    (guard h m (ivl (y :: x :: l)).1 (ivl (y :: x :: l)).2 y = true → Cov m (y :: x :: l)) ∧
      ∃ cs', k cs' = true := by
  rcases cond_true_imp hw with ⟨-, h2⟩ | ⟨h1, h2⟩
  · have := ih y (x :: l) cs k (by simp only [List.length_cons] at hlen ⊢; omega)
      (by rwa [List.getLast?_cons_cons]) h2
    exact ⟨fun _ => this.1, this.2⟩
  · exact ⟨fun h3 => absurd (h1.symm.trans h3) (by simp), cs, h2⟩

/-- **Soundness of the walk.** -/
theorem walk_sound (h : ℕ) : ∀ m : ℕ, WalkSound h m
  | 0 => by
    intro x l cs k hlen hl hw
    have hlen' : (x :: l).length = 21 := by simpa using hlen
    rw [run_zero] at hw
    rcases cond_true_imp hw with ⟨-, h2⟩ | ⟨h1, h2⟩
    · match cs, h2 with
      | D :: cs', h2 =>
        rcases cond_true_imp h2 with ⟨h3, h4⟩ | ⟨-, h4⟩
        · refine ⟨fun pre L hpre hL _ _ => ?_, cs', h4⟩
          rw [List.eq_nil_of_length_eq_zero hpre, List.nil_append, hL]
          exact bound_of_leaf hlen' h3
        · exact absurd h4 (by simp)
    · refine ⟨fun pre L hpre hL hA hC => ?_, cs, h2⟩
      have hG := good_map hA
      rw [List.eq_nil_of_length_eq_zero hpre, List.nil_append, hL] at hG hC ⊢
      exfalso
      have b3 : below (code (x :: l)) 42 (code (x :: l)) = true :=
        below_of_forall _ _ _ fun i hi => by rw [code_iterate hG]; exact hC.1 i hi
      have b4 : below (code (x :: l)) 42 (code (x :: l).reverse) = true :=
        below_of_forall _ _ _ fun i hi => by
          rw [code_iterate (good_reverse hG)]; exact hC.2 i hi
      rw [b3, b4] at h1
      exact absurd h1 (by simp)
  | m + 1 => by
    intro x l cs k hlen hl hw
    have ih := walk_sound h m
    rw [run_succ] at hw
    have H1 : (1 ≤ x → guard h m (ivl ((x - 1) :: x :: l)).1 (ivl ((x - 1) :: x :: l)).2 (x - 1) =
        true → Cov m ((x - 1) :: x :: l)) ∧ ∃ cs2, cond (guard h m (ivl (x :: x :: l)).1
          (ivl (x :: x :: l)).2 x) (run h m x (x :: x :: l) cs2 (fun cs3 =>
          cond (guard h m (ivl ((x + 1) :: x :: l)).1 (ivl ((x + 1) :: x :: l)).2 (x + 1))
            (run h m (x + 1) ((x + 1) :: x :: l) cs3 k) (k cs3)))
        (cond (guard h m (ivl ((x + 1) :: x :: l)).1 (ivl ((x + 1) :: x :: l)).2 (x + 1))
          (run h m (x + 1) ((x + 1) :: x :: l) cs2 k) (k cs2)) = true := by
      rcases cond_true_imp hw with ⟨-, h2⟩ | ⟨h1, h2⟩
      · have := visit_sound ih hlen hl h2
        exact ⟨fun _ => this.1, this.2⟩
      · exact ⟨fun h3 => absurd (h1.symm.trans (Nat.ble_eq_true_of_le h3)) (by simp), cs, h2⟩
    obtain ⟨c1, cs2, h2⟩ := H1
    obtain ⟨c2, cs3, h3⟩ := visit_sound (k := fun cs3 =>
      cond (guard h m (ivl ((x + 1) :: x :: l)).1 (ivl ((x + 1) :: x :: l)).2 (x + 1))
        (run h m (x + 1) ((x + 1) :: x :: l) cs3 k) (k cs3)) ih hlen hl h2
    obtain ⟨c3, h4⟩ := visit_sound ih hlen hl h3
    refine ⟨cov_step hl fun y hy hg => ?_, h4⟩
    rcases hy with rfl | rfl | rfl
    · exact c1 (by omega) hg
    · exact c2 hg
    · exact c3 hg

/-! ### Checking the nodes -/

/-- The check of one node `x :: l` with its certificates `cs`: the walk below the node, whose last
letter is taken from the node itself. -/
noncomputable def checkNode : List ℕ × List ℕ → Bool
  | ([], _) => false
  | (x :: l, cs) => cond (Nat.ble (x :: l).length 21)
      (run ((x :: l).getLast?.getD 0) (21 - (x :: l).length) x (x :: l) cs (fun _ => true)) false

theorem getLast_some_getD (x : ℕ) (l : List ℕ) :
    (x :: l).getLast? = some ((x :: l).getLast?.getD 0) := by
  cases hg : (x :: l).getLast? with
  | none => simp [List.getLast?_eq_none_iff] at hg
  | some a => simp

theorem checkNode_sound {l : List ℕ} {cs : List ℕ} (h : checkNode (l, cs) = true) :
    Cov (21 - l.length) l := by
  cases l with
  | nil => exact absurd h (by simp [checkNode])
  | cons x t =>
    rcases cond_true_imp h with ⟨h1, h2⟩ | ⟨-, h2⟩
    · have hl : (x :: t).length ≤ 21 := Nat.le_of_ble_eq_true h1
      exact (walk_sound _ (21 - (x :: t).length) x t cs (fun _ => true) (by omega)
        (getLast_some_getD x t) h2).1
    · exact absurd h2 (by simp)

/-! ### The top of the search tree -/

/-- Checks that the canonical words below the node `x :: l` (with last letter `h`) pass through the
listed nodes, which are given in depth-first order. Returns the nodes that are left. -/
noncomputable def front (h : ℕ) : ℕ → ℕ → List ℕ → List (List ℕ) → Option (List (List ℕ))
  | _, _, _, [] => none
  | 0, x, l, nd :: nds => if nd = x :: l then some nds else none
  | m + 1, x, l, nd :: nds => if nd = x :: l then some nds else
    (if Nat.ble 1 x && guard h m (ivl ((x - 1) :: x :: l)).1 (ivl ((x - 1) :: x :: l)).2 (x - 1)
      then front h m (x - 1) (x :: l) (nd :: nds) else some (nd :: nds)).bind fun r1 =>
    (if guard h m (ivl (x :: x :: l)).1 (ivl (x :: x :: l)).2 x
      then front h m x (x :: l) r1 else some r1).bind fun r2 =>
    if guard h m (ivl ((x + 1) :: x :: l)).1 (ivl ((x + 1) :: x :: l)).2 (x + 1)
      then front h m (x + 1) (x :: l) r2 else some r2

/-- Every listed node is covered. -/
def AllCov (nds : List (List ℕ)) : Prop := ∀ l ∈ nds, Cov (21 - l.length) l

theorem front_sound {h : ℕ} : ∀ (m x : ℕ) (l : List ℕ) (nds r : List (List ℕ)), AllCov nds →
    (x :: l).length + m = 21 → (x :: l).getLast? = some h → front h m x l nds = some r →
    Cov m (x :: l) ∧ AllCov r
  | 0, _, _, [], _, _, _, _, hf => by simp [front] at hf
  | _ + 1, _, _, [], _, _, _, _, hf => by simp [front] at hf
  | 0, x, l, nd :: nds, r, H, hlen, hl, hf => by
    simp only [front] at hf
    split_ifs at hf with h1
    subst h1
    obtain rfl := Option.some.inj hf
    have := H _ List.mem_cons_self
    rw [show 21 - (x :: l).length = 0 by omega] at this
    exact ⟨this, fun l' hl' => H l' (List.mem_cons_of_mem _ hl')⟩
  | m + 1, x, l, nd :: nds, r, H, hlen, hl, hf => by
    simp only [front] at hf
    have hl' : ∀ y, (y :: x :: l).getLast? = some h := fun y => by
      rwa [List.getLast?_cons_cons]
    have hlen' : ∀ y, (y :: x :: l).length + m = 21 := fun y => by
      simp only [List.length_cons] at hlen ⊢
      omega
    by_cases h1 : nd = x :: l
    · rw [ite_eq_left h1] at hf
      subst h1
      obtain rfl := Option.some.inj hf
      have := H _ List.mem_cons_self
      rw [show 21 - (x :: l).length = m + 1 by omega] at this
      exact ⟨this, fun l' hl' => H l' (List.mem_cons_of_mem _ hl')⟩
    · rw [ite_eq_right h1] at hf
      have branch : ∀ (b : Bool) (y : ℕ) (s t : List (List ℕ)), AllCov s →
          (if b then front h m y (x :: l) s else some s) = some t →
          (b = true → Cov m (y :: x :: l)) ∧ AllCov t := by
        intro b y s t hs ht
        cases b with
        | false =>
          obtain rfl := Option.some.inj ht
          exact ⟨fun h0 => absurd h0 (by simp), hs⟩
        | true =>
          have := front_sound m y (x :: l) s t hs (hlen' y) (hl' y) ht
          exact ⟨fun _ => this.1, this.2⟩
      obtain ⟨r1, e1, hf⟩ := Option.bind_eq_some_iff.1 hf
      obtain ⟨r2, e2, e3⟩ := Option.bind_eq_some_iff.1 hf
      obtain ⟨c1, H1⟩ := branch _ _ _ _ H e1
      obtain ⟨c2, H2⟩ := branch _ _ _ _ H1 e2
      obtain ⟨c3, H3⟩ := branch _ _ _ _ H2 e3
      refine ⟨cov_step hl fun y hy hg => ?_, H3⟩
      rcases hy with rfl | rfl | rfl
      · refine c1 ?_
        rw [Nat.add_sub_cancel, hg, Nat.ble_eq_true_of_le (Nat.le_add_left 1 y)]
        rfl
      · exact c2 hg
      · exact c3 hg

/-- The search trees from the listed last letters are covered by the nodes. -/
noncomputable def forest : List ℕ → List (List ℕ) → Bool
  | [], _ => true
  | h :: hs, nds => match front h 20 h [] nds with
    | none => false
    | some r => forest hs r

theorem forest_sound : ∀ (hs : List ℕ) (nds : List (List ℕ)), AllCov nds →
    forest hs nds = true → ∀ h ∈ hs, Cov 20 [h]
  | [], _, _, _ => by simp
  | h :: hs, nds, H, hf => by
    unfold forest at hf
    cases hr : front h 20 h [] nds with
    | none => rw [hr] at hf; exact absurd hf (by simp)
    | some r =>
      rw [hr] at hf
      obtain ⟨c, H'⟩ := front_sound 20 h [] nds r H (by simp) (by simp) hr
      intro h' hh'
      rcases List.mem_cons.1 hh' with rfl | hh'
      · exact c
      · exact forest_sound hs r H' hf h' hh'

/-- All admissible lists satisfy the bound, once the nine search trees are covered. -/
theorem bound_of_forest {nds : List (List ℕ)} (H : AllCov nds)
    (hf : forest [8, 9, 10, 11, 12, 13, 14, 15, 16] nds = true) {F : List ℕ} (hA : Adm F) :
    Bound (F.map mrg) := by
  refine bound_of_canonical (fun F hA hC => ?_) F hA
  rcases F.eq_nil_or_concat with rfl | ⟨N, f, rfl⟩
  · simp [Adm] at hA
  · rw [List.concat_eq_append] at hA hC ⊢
    have hG := good_map hA
    have hlen : N.length = 20 := by simpa using hA.1
    have hf19 := mrg_le (hA.2.1 f (by simp))
    have e : (N ++ [f]).map mrg = N.map mrg ++ [mrg f] := by simp
    have h1 := canonical_range (e ▸ hG) (e ▸ hC) (a := mrg f) (by simp)
    refine forest_sound _ _ H hf (mrg f) ?_ N [f] hlen rfl hA hC
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

end Petrie21Calibration
