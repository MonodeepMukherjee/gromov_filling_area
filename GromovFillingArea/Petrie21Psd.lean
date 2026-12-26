/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.PetrieDigits
public import GromovFillingArea.Petrie21Schur
public import Mathlib.Data.Nat.Cast.Order.Field

/-!
# A kernel test for `21 × 21` matrices packed into one number

A `21 × 21` integer array is stored as one natural number: the entry `(i, j)` plus an offset is
the digit at place `21 i + j` in base `2¹²⁸`. Rows and columns are cut out by `mod` and `land`,
their outer product is one multiplication, and a shift followed by a mask divides all entries by
`2⁶²`. So an elimination step costs about ten GMP operations instead of several hundred.

* `gram M D`: from the packed antisymmetric matrix `A + 2¹⁹` and the diagonal `d`, the packed
  matrix `1024 (diag d - A diag(1/d) Aᵀ)`, rounded;
* `step m`: one elimination step, rounded; `psd k m`: all steps with their range checks;
* `psd_sound`, `test_sound`: a successful test proves `xᵀ A y ≤ ½ ∑ d_i (x_i² + y_i²)`.
-/

@[expose] public section

namespace Petrie21Psd

open Finset PetrieDigits

/-! ### Constants -/

/-- `2¹²⁸`. -/
def cX : ℕ := Nat.pow 2 128
/-- `2^(128·21)`. -/
def cXN : ℕ := Nat.pow 2 2688
/-- `2^(128·441) - 1`. -/
def cA : ℕ := Nat.sub (Nat.pow 2 56448) 1
/-- All digits `1`. -/
def cZ : ℕ := Nat.div cA (Nat.sub cX 1)
/-- Ones in the first row. -/
def cJ : ℕ := Nat.div (Nat.sub cXN 1) (Nat.sub cX 1)
/-- Ones in the first column. -/
def cC : ℕ := Nat.div cA (Nat.sub cXN 1)
/-- The identity matrix. -/
def cI : ℕ := Nat.div (Nat.sub (Nat.pow 2 59136) 1) (Nat.sub (Nat.pow 2 2816) 1)
/-- The mask of the first column. -/
def cCM : ℕ := Nat.mul (Nat.sub cX 1) cC
/-- The mask `2⁶⁶ - 1` in every digit. -/
def cLM : ℕ := Nat.mul 73786976294838206463 cZ
/-- The mask of the range test. -/
def cHM : ℕ := Nat.mul (Nat.sub cX 4294967296) cZ
/-- `2⁵²` in every digit. -/
def cOZ : ℕ := Nat.mul 4503599627370496 cZ
/-- `2³¹` in every digit. -/
def cRZ : ℕ := Nat.mul 2147483648 cZ
/-- `2⁵²` in the last twenty-two digits, minus `42` on the diagonal. -/
def cFD : ℕ := Nat.sub (Nat.mul 4503599627370496
  (Nat.add (Nat.mul cJ (Nat.pow 2 53760)) (Nat.pow 2 53632))) (Nat.mul 42 cI)
/-- `42` on the diagonal. -/
def cEI : ℕ := Nat.mul 42 cI
/-- `2⁸⁸` in every digit. -/
def cKZ : ℕ := Nat.mul (Nat.pow 2 88) cZ
/-- `2¹¹⁴ - 21·1024·2⁸⁸` in every digit. -/
def cBZ : ℕ := Nat.mul (Nat.sub (Nat.pow 2 114) (Nat.mul 21504 (Nat.pow 2 88))) cZ

theorem cKZ_eq : cKZ = 2 ^ 88 * cZ := by decide +kernel
theorem cBZ_eq : cBZ = (2 ^ 114 - 21504 * 2 ^ 88) * cZ := by decide +kernel
theorem cXN_eq : cXN = 2 ^ (128 * 21) := by decide +kernel
theorem cZ_eq : cZ = enc 128 (fun _ => 1) 441 := by decide +kernel
theorem cJ_eq : cJ = enc 128 (fun _ => 1) 21 := by decide +kernel
theorem cC_eq : cC = enc 2688 (fun _ => 1) 21 := by decide +kernel
theorem cI_eq : cI = enc 128 (fun P => if P % 22 = 0 then 1 else 0) 441 := by decide +kernel
theorem cCM_eq : cCM = enc 128 (fun P => if P % 21 = 0 then 2 ^ 128 - 1 else 0) 441 := by
  decide +kernel
theorem cLM_eq : cLM = enc 128 (fun _ => 2 ^ (128 - 62) - 1) 441 := by decide +kernel
theorem cHM_eq : cHM = enc 128 (fun _ => 2 ^ 128 - 2 ^ 32) 441 := by decide +kernel
theorem cOZ_eq : cOZ = enc 128 (fun _ => 2 ^ 52) 441 := by decide +kernel
theorem cRZ_eq : cRZ = enc 128 (fun _ => 2 ^ 31) 441 := by decide +kernel
theorem cFD_eq : cFD + cEI = enc 128 (fun P => if 419 ≤ P then 2 ^ 52 else 0) 441 := by
  decide +kernel

/-! ### The test -/

/-- The outer product of a column and a row, plus `o²` in every digit. -/
noncomputable def cross (c r o : ℕ) : ℕ := Nat.add (Nat.mul c r) (Nat.mul (Nat.mul o o) cZ)

/-- `o` times the sum of a column and a row, in every digit. -/
noncomputable def lin (c r o : ℕ) : ℕ := Nat.mul o (Nat.add (Nat.mul c cJ) (Nat.mul cC r))

/-- Column `k`. -/
noncomputable def col (m k : ℕ) : ℕ := Nat.land (Nat.shiftRight m (Nat.mul 128 k)) cCM

/-- Row `k`. -/
noncomputable def row (m k : ℕ) : ℕ := Nat.mod (Nat.shiftRight m (Nat.mul 2688 k)) cXN

/-- The rounded reciprocal, `⌊2⁶² / d⌋ + 1`. -/
noncomputable def rcp (d : ℕ) : ℕ := Nat.add (Nat.div 4611686018427387904 d) 1

/-- Diagonal entry `k`. The lowest bit of `D` tells the format of the digits: `0` for `11` bits in
units of `512`, `1` for `17` bits in units of `8`. -/
noncomputable def diag (D k : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod D 2) 0)
    (Nat.mul (Nat.add (Nat.mod (Nat.shiftRight D (Nat.add (Nat.mul 11 k) 1)) 2048) 16) 512)
    (Nat.mul (Nat.add (Nat.mod (Nat.shiftRight D (Nat.add (Nat.mul 17 k) 1)) 131072) 1024) 8)

/-- The contribution of column and row `k` to the Schur complement. -/
noncomputable def term (M D k : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add cKZ
      (Nat.mul (diag D k) (Nat.pow 2 (Nat.add 62 (Nat.mul 2816 k)))))
    (Nat.mul (rcp (diag D k)) (cross (col M k) (row M k) 524288)))
    (Nat.mul (rcp (diag D k)) (lin (col M k) (row M k) 524288))

/-- Sum of the first `n` values of a function. -/
noncomputable def total (F : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k ih => Nat.add ih (F k)) n

/-- The packed, rounded matrix `1024 (diag d - A diag(1/d) Aᵀ)`. -/
noncomputable def gram (M D : ℕ) : ℕ :=
  Nat.sub (Nat.land (Nat.shiftRight (Nat.add (Nat.mul 1024 (total (term M D) 21)) cBZ) 62) cLM) cEI

/-- One elimination step. -/
noncomputable def step (m : ℕ) : ℕ :=
  (fun rho => Nat.add (Nat.land (Nat.shiftRight (Nat.sub
      (Nat.add (Nat.mul m 4611686018427387904)
        (Nat.mul rho (lin (col m 0) (row m 0) 4503599627370496)))
      (Nat.mul rho (cross (col m 0) (row m 0) 4503599627370496))) 2878) cLM) cFD)
    (rcp (Nat.sub (Nat.mod m cX) 4503599627370496))

/-- All digits lie within `2³¹` of the offset. -/
noncomputable def inRange (m : ℕ) : Bool := Nat.beq (Nat.land (Nat.add m cRZ) cHM) cOZ

/-- The pivot is at least `4096`. -/
noncomputable def pivot (m : ℕ) : Bool := Nat.ble 4503599627374592 (Nat.mod m cX)

/-- Elimination of `k` variables of a `(k + 1) × (k + 1)` matrix. -/
noncomputable def psd (k : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun m => pivot m)
    (fun _ ih m => cond (pivot m)
      ((fun m' => cond (inRange m') (ih m') false) (step m)) false) k

/-- The whole test for the packed matrix `M` and the packed diagonal `D`. -/
noncomputable def test (M D : ℕ) : Bool :=
  cond (Nat.ble (total (diag D) 21) 2097462)
    ((fun m => cond (inRange m) (psd 20 m) false) (gram M D)) false

/-! ### Defining equations -/

theorem term_def (M D k : ℕ) : term M D k = cKZ + diag D k * 2 ^ (62 + 2816 * k) +
    (2 ^ 62 / diag D k + 1) * cross (col M k) (row M k) 524288 -
      (2 ^ 62 / diag D k + 1) * lin (col M k) (row M k) 524288 := rfl

theorem gram_def (M D : ℕ) : gram M D =
    ((1024 * total (term M D) 21 + cBZ) >>> (62 + 128 * 0) &&& cLM) - cEI := rfl

theorem step_def (m : ℕ) : step m = ((m * 4611686018427387904 +
    (2 ^ 62 / (m % cX - 2 ^ 52) + 1) * lin (col m 0) (row m 0) 4503599627370496 -
    (2 ^ 62 / (m % cX - 2 ^ 52) + 1) * cross (col m 0) (row m 0) 4503599627370496) >>>
      (62 + 128 * 22) &&& cLM) + cFD := rfl

theorem psd_zero (m : ℕ) : psd 0 m = pivot m := rfl

theorem psd_succ {k m : ℕ} (h : psd (k + 1) m = true) :
    pivot m = true ∧ inRange (step m) = true ∧ psd k (step m) = true := by
  have h0 : cond (pivot m) (cond (inRange (step m)) (psd k (step m)) false) false = true := h
  cases h1 : pivot m <;> cases h2 : inRange (step m) <;> simp_all

theorem test_def {M D : ℕ} (h : test M D = true) : total (diag D) 21 ≤ 2097462 ∧
    inRange (gram M D) = true ∧ psd 20 (gram M D) = true := by
  have h0 : cond (Nat.ble (total (diag D) 21) 2097462)
    (cond (inRange (gram M D)) (psd 20 (gram M D)) false) false = true := h
  cases h1 : Nat.ble (total (diag D) 21) 2097462 <;> cases h2 : inRange (gram M D) <;> simp_all

/-! ### Packed arrays as integer sums -/

/-- The integer with the (possibly negative) entries `F i j` at the places `21 i + j`. -/
def ez (F : ℕ → ℕ → ℤ) : ℤ :=
  ∑ i ∈ range 21, ∑ j ∈ range 21, F i j * 2 ^ (128 * (21 * i + j))

theorem sum_square {M : Type*} [AddCommMonoid M] (n : ℕ) (G : ℕ → M) : ∀ k : ℕ,
    ∑ P ∈ range (n * k), G P = ∑ i ∈ range k, ∑ j ∈ range n, G (n * i + j)
  | 0 => by simp
  | k + 1 => by rw [sum_range_succ, ← sum_square n G k, Nat.mul_succ, sum_range_add]

theorem ez_congr {F G : ℕ → ℕ → ℤ} (h : ∀ i < 21, ∀ j < 21, F i j = G i j) : ez F = ez G :=
  sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
    rw [h i (mem_range.1 hi) j (mem_range.1 hj)]

theorem ez_add (F G : ℕ → ℕ → ℤ) : ez F + ez G = ez fun i j => F i j + G i j := by
  simp only [ez, add_mul, sum_add_distrib]

theorem ez_sub (F G : ℕ → ℕ → ℤ) : ez F - ez G = ez fun i j => F i j - G i j := by
  simp only [ez, sub_mul, sum_sub_distrib]

theorem ez_mul (c : ℤ) (F : ℕ → ℕ → ℤ) : c * ez F = ez fun i j => c * F i j := by
  simp only [ez, mul_sum, mul_assoc]

theorem ez_nonneg {F : ℕ → ℕ → ℤ} (h : ∀ i < 21, ∀ j < 21, 0 ≤ F i j) : 0 ≤ ez F :=
  sum_nonneg fun i hi => sum_nonneg fun j hj =>
    mul_nonneg (h i (mem_range.1 hi) j (mem_range.1 hj)) (by positivity)

theorem enc_eq_ez (f : ℕ → ℕ) : ((enc 128 f 441 : ℕ) : ℤ) = ez fun i j => 
    (f (21 * i + j) : ℤ) := by
  rw [enc_cast, show 441 = 21 * 21 by norm_num, sum_square]
  rfl

/-- A natural number equal to an integer combination with nonnegative digits. -/
theorem eq_enc_of_ez {F : ℕ → ℕ → ℤ} (hF : ∀ i < 21, ∀ j < 21, 0 ≤ F i j) {x : ℕ}
    (hx : (x : ℤ) = ez F) : x = enc 128 (fun P => (F (P / 21) (P % 21)).toNat) 441 := by
  have h : (x : ℤ) = ((enc 128 (fun P => (F (P / 21) (P % 21)).toNat) 441 : ℕ) : ℤ) := by
    rw [hx, enc_eq_ez]
    refine ez_congr fun i hi j hj => ?_
    rw [show (21 * i + j) / 21 = i by omega, show (21 * i + j) % 21 = j by omega,
      Int.toNat_of_nonneg (hF i hi j hj)]
  exact_mod_cast h

/-! ### Rows, columns and outer products -/

theorem row_eq {f : ℕ → ℕ} (hf : ∀ P < 441, f P < 2 ^ 128) {k : ℕ} (hk : k < 21) :
    ((row (enc 128 f 441) k : ℕ) : ℤ) = ∑ j ∈ range 21, (f (21 * k + j) : ℤ) * 2 ^ (128 * j) := by
  have h1 : row (enc 128 f 441) k = (enc 128 f 441) >>> (2688 * k) % cXN := rfl
  obtain ⟨b, hb⟩ : ∃ b, 441 = 21 * k + (21 + b) := ⟨441 - 21 * k - 21, by omega⟩
  rw [h1, cXN_eq, Nat.shiftRight_eq_div_pow, show 2688 * k = 128 * (21 * k) by ring, hb,
    enc_div fun P hP => hf P (by omega), enc_mod fun P hP => hf _ (by omega), enc_cast]
  exact sum_congr rfl fun j _ => by rw [add_comm]

theorem enc_extend {f : ℕ → ℕ} {a b : ℕ} :
    enc 128 (fun P => if P < a then f P else 0) (a + b) = enc 128 f a := by
  rw [enc, sum_range_add]
  simp only [enc]
  rw [sum_congr rfl fun P hP => by rw [ite_eq_left (mem_range.1 hP)],
    sum_eq_zero (s := range b) fun P _ => by simp, add_zero]

theorem col_eq {f : ℕ → ℕ} (hf : ∀ P < 441, f P < 2 ^ 128) {k : ℕ} (hk : k < 21) :
    ((col (enc 128 f 441) k : ℕ) : ℤ) =
      ∑ i ∈ range 21, (f (21 * i + k) : ℤ) * 2 ^ (128 * (21 * i)) := by
  have h1 : col (enc 128 f 441) k = (enc 128 f 441) >>> (128 * k) &&& cCM := rfl
  obtain ⟨b, hb⟩ : ∃ b, 441 = k + b := ⟨441 - k, by omega⟩
  have h2 : (enc 128 f 441) >>> (128 * k) =
      enc 128 (fun P => if P < b then f (P + k) else 0) 441 := by
    rw [Nat.shiftRight_eq_div_pow, hb, enc_div fun P hP => hf P (by omega), add_comm k b,
      enc_extend]
  have hlt : ∀ P < 441, (if P < b then f (P + k) else 0) < 2 ^ 128 := fun P _ => by
    split_ifs with h
    · exact hf _ (by omega)
    · positivity
  rw [h1, h2, cCM_eq, land_enc (by norm_num) hlt fun P _ => by split_ifs <;> norm_num,
    enc_eq_ez]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  rw [sum_eq_single_of_mem 0 (by simp) fun j hj hj0 => ?_]
  · have h3 := hf (21 * i + k) (by omega)
    simp only [add_zero]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt h3]
  · have := mem_range.1 hj
    simp only
    rw [ite_eq_right (by omega : ¬(21 * i + j) % 21 = 0)]
    simp

theorem outer_eq {c r : ℕ} {a b : ℕ → ℤ}
    (hc : (c : ℤ) = ∑ i ∈ range 21, a i * 2 ^ (128 * (21 * i)))
    (hr : (r : ℤ) = ∑ j ∈ range 21, b j * 2 ^ (128 * j)) (o : ℕ) :
    ((cross c r o : ℕ) : ℤ) - (lin c r o : ℕ) = ez fun i j => (a i - o) * (b j - o) := by
  have h1 : cross c r o = c * r + o * o * cZ := rfl
  have h2 : lin c r o = o * (c * cJ + cC * r) := rfl
  have h3 : (cJ : ℤ) = ∑ j ∈ range 21, 1 * 2 ^ (128 * j) := by rw [cJ_eq, enc_cast]; simp
  have h4 : (cC : ℤ) = ∑ i ∈ range 21, 1 * 2 ^ (128 * (21 * i)) := by
    rw [cC_eq, enc_cast]
    exact sum_congr rfl fun i _ => by rw [← mul_assoc]; simp
  have h5 : (cZ : ℤ) = ez fun _ _ => 1 := by rw [cZ_eq, enc_eq_ez]; simp
  rw [h1, h2]
  push_cast
  rw [h3, h4, h5, hc, hr, sum_mul_sum, sum_mul_sum, sum_mul_sum]
  simp only [ez, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Nat.mul_add, pow_add]
  ring

/-! ### Rounding -/

theorem enc_add (f g : ℕ → ℕ) (N : ℕ) :
    enc 128 f N + enc 128 g N = enc 128 (fun P => f P + g P) N := by
  simp only [enc, add_mul, sum_add_distrib]

theorem cEI_eq : cEI = enc 128 (fun P => if P % 22 = 0 then 42 else 0) 441 := by decide +kernel

theorem round_ez {t : ℕ} {F : ℕ → ℕ → ℤ} (h0 : ∀ i < 21, ∀ j < 21, 0 ≤ F i j)
    (h1 : ∀ i < 21, ∀ j < 21, F i j < 2 ^ 128) (ht : (t : ℤ) = ez F) (a : ℕ) :
    t >>> (62 + 128 * a) &&& cLM = enc 128 (fun P => if P + a < 441 then
      (F ((P + a) / 21) ((P + a) % 21)).toNat / 2 ^ 62 else 0) 441 := by
  rw [eq_enc_of_ez h0 ht, cLM_eq, round_enc (by norm_num) (by norm_num) fun P hP => ?_]
  have h2 := h1 (P / 21) (by omega) (P % 21) (by omega)
  have h3 := h0 (P / 21) (by omega) (P % 21) (by omega)
  omega

theorem cast_toNat_div {x : ℤ} (hx : 0 ≤ x) : ((x.toNat / 2 ^ 62 : ℕ) : ℤ) = x / 2 ^ 62 := by
  rw [Int.natCast_ediv, Int.toNat_of_nonneg hx]
  norm_num

/-- Digits after one elimination step, before rounding. -/
def stepF (f : ℕ → ℕ) (i j : ℕ) : ℤ :=
  2 ^ 62 * f (21 * i + j) -
    (2 ^ 62 / (f 0 - 2 ^ 52) + 1 : ℕ) * ((f (21 * i) - 2 ^ 52) * (f j - 2 ^ 52))

theorem abs_mul_le_of {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem stepF_bounds {f : ℕ → ℕ} (hf : ∀ P < 441, |(f P : ℤ) - 2 ^ 52| ≤ 2 ^ 31)
    (hd : 2 ^ 52 + 4096 ≤ f 0) {i j : ℕ} (hi : i < 21) (hj : j < 21) :
    2 ^ 62 * 42 ≤ stepF f i j ∧ stepF f i j < 2 ^ 127 := by
  have h1 := abs_mul_le_of (hf (21 * i) (by omega)) (hf j (by omega))
  have h2 : 2 ^ 62 / (f 0 - 2 ^ 52) + 1 ≤ 2 ^ 50 + 1 := by
    have : 2 ^ 62 / (f 0 - 2 ^ 52) ≤ 2 ^ 62 / 4096 := Nat.div_le_div_left (by omega) (by norm_num)
    omega
  have h3 : |((2 ^ 62 / (f 0 - 2 ^ 52) + 1 : ℕ) : ℤ)| ≤ 2 ^ 50 + 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast h2
  have h4 := abs_mul_le_of h3 h1
  have h5 := hf (21 * i + j) (by omega)
  unfold stepF
  rw [abs_le] at h4 h5
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

theorem mod_cX (f : ℕ → ℕ) (hf : ∀ P < 441, f P < 2 ^ 128) : enc 128 f 441 % cX = f 0 := by
  have h := enc_mod (w := 128) (f := f) (a := 1) (b := 440) fun P hP => hf P (by omega)
  rw [show cX = 2 ^ (128 * 1) from rfl, show 441 = 1 + 440 from rfl, h]
  simp [enc]

theorem step_eq {f : ℕ → ℕ} (hf : ∀ P < 441, |(f P : ℤ) - 2 ^ 52| ≤ 2 ^ 31)
    (hd : 2 ^ 52 + 4096 ≤ f 0) : ∃ g : ℕ → ℕ, step (enc 128 f 441) = enc 128 g 441 ∧
      (∀ P < 441, g P < 2 ^ 127) ∧ ∀ i < 20, ∀ j < 20,
        (g (21 * i + j) : ℤ) + (if i = j then 42 else 0) = stepF f (i + 1) (j + 1) / 2 ^ 62 := by
  have hf' : ∀ P < 441, f P < 2 ^ 128 := fun P hP => by
    have := abs_le.1 (hf P hP)
    omega
  obtain ⟨rho, hrho⟩ : ∃ rho, rho = 2 ^ 62 / (f 0 - 2 ^ 52) + 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = enc 128 f 441 * 4611686018427387904 +
      rho * lin (col (enc 128 f 441) 0) (row (enc 128 f 441) 0) 4503599627370496 -
      rho * cross (col (enc 128 f 441) 0) (row (enc 128 f 441) 0) 4503599627370496 := ⟨_, rfl⟩
  have h1 : step (enc 128 f 441) = (t >>> (62 + 128 * 22) &&& cLM) + cFD := by
    rw [ht, hrho, ← mod_cX f hf']
    exact step_def _
  have ho := outer_eq (a := fun i => (f (21 * i) : ℤ)) (b := fun j => (f j : ℤ))
    (by simpa using col_eq hf' (k := 0) (by norm_num))
    (by simpa using row_eq hf' (k := 0) (by norm_num)) 4503599627370496
  have hb := fun i (hi : i < 21) j (hj : j < 21) => stepF_bounds hf hd hi hj
  have hez : (2 ^ 62 : ℤ) * (enc 128 f 441 : ℕ) - rho *
      ((cross (col (enc 128 f 441) 0) (row (enc 128 f 441) 0) 4503599627370496 : ℕ) -
        (lin (col (enc 128 f 441) 0) (row (enc 128 f 441) 0) 4503599627370496 : ℕ) : ℤ) =
      ez (stepF f) := by
    rw [ho, enc_eq_ez, ez_mul, ez_mul, ez_sub]
    refine ez_congr fun i _ j _ => ?_
    rw [stepF, hrho]
    norm_num
  have hpos : 0 ≤ ez (stepF f) := ez_nonneg fun i hi j hj => by linarith [(hb i hi j hj).1]
  have ht' : (t : ℤ) = ez (stepF f) := by
    rw [← hez] at hpos ⊢
    rw [ht, Nat.cast_sub (by zify; linarith)]
    push_cast
    ring
  rw [round_ez (fun i hi j hj => by linarith [(hb i hi j hj).1])
    (fun i hi j hj => by linarith [(hb i hi j hj).2]) ht'] at h1
  have hq : ∀ P, P + 22 < 441 →
      42 ≤ (stepF f ((P + 22) / 21) ((P + 22) % 21)).toNat / 2 ^ 62 ∧
        (stepF f ((P + 22) / 21) ((P + 22) % 21)).toNat / 2 ^ 62 < 2 ^ 66 := fun P hP => by
    have := hb ((P + 22) / 21) (by omega) ((P + 22) % 21) (by omega)
    omega
  refine ⟨fun P => (if P + 22 < 441 then
    (stepF f ((P + 22) / 21) ((P + 22) % 21)).toNat / 2 ^ 62 else 2 ^ 52) -
      (if P % 22 = 0 then 42 else 0), ?_, fun P hP => ?_, fun i hi j hj => ?_⟩
  · refine Nat.add_right_cancel (m := cEI) ?_
    rw [h1, add_assoc, cFD_eq, cEI_eq, enc_add, enc_add]
    refine enc_congr fun P hP => ?_
    by_cases h : P + 22 < 441
    · have := hq P h
      simp only [h, ite_true, show ¬ 419 ≤ P by omega, ite_false]
      split_ifs <;> omega
    · simp only [h, ite_false, show 419 ≤ P by omega, ite_true]
      split_ifs <;> omega
  · have := hq P
    simp only
    split_ifs <;> omega
  · have hP : 21 * i + j + 22 < 441 := by omega
    have h2 := hq _ hP
    have e1 : (21 * i + j + 22) / 21 = i + 1 := by omega
    have e2 : (21 * i + j + 22) % 21 = j + 1 := by omega
    have h3 := (hb (i + 1) (by omega) (j + 1) (by omega)).1
    have h4 := cast_toNat_div (x := stepF f (i + 1) (j + 1)) (by linarith)
    rw [e1, e2] at h2
    simp only [hP, ite_true, e1, e2]
    rw [← h4]
    by_cases hij : i = j
    · rw [ite_eq_left (by omega), ite_eq_left hij, Nat.cast_sub h2.1]
      push_cast
      ring
    · rw [ite_eq_right (by omega), ite_eq_right hij]
      simp

/-! ### Soundness of the elimination -/

theorem land_high {x : ℕ} (hx : x < 2 ^ 128) (h : x &&& (2 ^ 128 - 2 ^ 32) = 2 ^ 52) :
    2 ^ 52 ≤ x ∧ x < 2 ^ 52 + 2 ^ 32 := by
  have h1 : x &&& ((2 ^ 96 - 1) <<< 32) = ((x >>> 32) &&& (2 ^ 96 - 1)) <<< 32 := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hj : 32 ≤ j
    · simp [hj]
    · simp [hj]
  rw [show (2 ^ 128 - 2 ^ 32 : ℕ) = (2 ^ 96 - 1) <<< 32 by norm_num, h1,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] at h
  omega

theorem inRange_sound {f : ℕ → ℕ} (hf : ∀ P < 441, f P < 2 ^ 127)
    (h : inRange (enc 128 f 441) = true) : ∀ P < 441, |(f P : ℤ) - 2 ^ 52| ≤ 2 ^ 31 := by
  have h1 : (enc 128 f 441 + cRZ) &&& cHM = cOZ := Nat.eq_of_beq_eq_true h
  rw [cRZ_eq, cHM_eq, cOZ_eq, enc_add, land_enc (by norm_num)
    (fun P hP => by have := hf P hP; omega) fun P _ => by norm_num] at h1
  intro P hP
  have h2 := enc_inj (by norm_num) (fun P hP => Nat.and_lt_two_pow _ (by norm_num))
    (fun P _ => by norm_num) h1 hP
  have h3 := land_high (by have := hf P hP; omega) h2
  rw [abs_le]
  omega

theorem pivot_sound {f : ℕ → ℕ} (hf : ∀ P < 441, f P < 2 ^ 127)
    (h : pivot (enc 128 f 441) = true) : 2 ^ 52 + 4096 ≤ f 0 := by
  have h1 : 4503599627374592 ≤ enc 128 f 441 % cX := Nat.le_of_ble_eq_true h
  rw [mod_cX f fun P hP => by have := hf P hP; omega] at h1
  omega

/-- The error of an integer quotient by `2⁶²`. -/
theorem floor_err (x : ℤ) : |((x / 2 ^ 62 : ℤ) : ℝ) - (x : ℝ) / 2 ^ 62| ≤ 1 := by
  have h1 : 2 ^ 62 * (x / 2 ^ 62) ≤ x ∧ x < 2 ^ 62 * (x / 2 ^ 62) + 2 ^ 62 := by omega
  have h2 : (2 : ℝ) ^ 62 * ((x / 2 ^ 62 : ℤ) : ℝ) ≤ x := by exact_mod_cast h1.1
  have h3 : (x : ℝ) < 2 ^ 62 * ((x / 2 ^ 62 : ℤ) : ℝ) + 2 ^ 62 := by exact_mod_cast h1.2
  have h4 : ((x / 2 ^ 62 : ℤ) : ℝ) - (x : ℝ) / 2 ^ 62 =
      (2 ^ 62 * ((x / 2 ^ 62 : ℤ) : ℝ) - x) / 2 ^ 62 := by field_simp
  rw [h4, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 62 by positivity),
    div_le_one (by positivity), abs_le]
  constructor <;> linarith

/-- The error of the rounded reciprocal. -/
theorem rcp_err {d : ℕ} (hd : 0 < d) :
    |((2 ^ 62 / d + 1 : ℕ) : ℝ) - 2 ^ 62 / (d : ℝ)| ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := Nat.div_add_mod (2 ^ 62) d
  have h2 := Nat.mod_lt (2 ^ 62) hd
  have h3 : (d : ℝ) * ((2 ^ 62 / d : ℕ) : ℝ) ≤ 2 ^ 62 := by
    have : d * (2 ^ 62 / d) ≤ 2 ^ 62 := by omega
    exact_mod_cast this
  have h4 : (2 : ℝ) ^ 62 ≤ d * ((2 ^ 62 / d : ℕ) : ℝ) + d := by
    have : 2 ^ 62 ≤ d * (2 ^ 62 / d) + d := by omega
    exact_mod_cast this
  have h5 : ((2 ^ 62 / d + 1 : ℕ) : ℝ) - 2 ^ 62 / (d : ℝ) =
      (d * ((2 ^ 62 / d : ℕ) : ℝ) + d - 2 ^ 62) / d := by
    rw [Nat.cast_add, Nat.cast_one]
    field_simp
  rw [h5, abs_div, abs_of_pos hd', div_le_one hd', abs_le]
  constructor <;> linarith

theorem rcp_mul_err {d : ℕ} (hd : 0 < d) {z B : ℝ} (hz : |z| ≤ B) :
    |((2 ^ 62 / d + 1 : ℕ) : ℝ) * z / 2 ^ 62 - z / d| ≤ B / 2 ^ 62 := by
  have h1 : ((2 ^ 62 / d + 1 : ℕ) : ℝ) * z / 2 ^ 62 - z / d =
      (((2 ^ 62 / d + 1 : ℕ) : ℝ) - 2 ^ 62 / (d : ℝ)) * z / 2 ^ 62 := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    field_simp
  rw [h1, abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 62 by positivity)]
  gcongr
  calc _ ≤ 1 * B := mul_le_mul (rcp_err hd) hz (abs_nonneg _) zero_le_one
    _ = B := one_mul B

/-- The array held by the digits `f`. -/
def arr (f : ℕ → ℕ) (i j : ℕ) : ℝ := (f (21 * i + j) : ℝ) - 2 ^ 52

theorem abs_arr_le {f : ℕ → ℕ} (hf : ∀ P < 441, |(f P : ℤ) - 2 ^ 52| ≤ 2 ^ 31) {i j : ℕ}
    (hi : i < 21) (hj : j < 21) : |arr f i j| ≤ 2 ^ 31 := by
  have := hf (21 * i + j) (by omega)
  unfold arr
  exact_mod_cast this

/-- **Soundness of the packed elimination.** -/
theorem psd_sound : ∀ (k : ℕ) (f : ℕ → ℕ), k ≤ 20 →
    (∀ P < 441, |(f P : ℤ) - 2 ^ 52| ≤ 2 ^ 31) →
    (∀ i ≤ k, ∀ j ≤ k, f (21 * i + j) = f (21 * j + i)) → psd k (enc 128 f 441) = true →
    ∀ x, 0 ≤ qf (k + 1) (arr f) x
  | 0, f, _, hf, _, h, x => by
    rw [psd_zero] at h
    have h1 := pivot_sound (fun P hP => by have := abs_le.1 (hf P hP); omega) h
    have h2 : (0 : ℝ) ≤ arr f 0 0 := by
      have : ((2 ^ 52 + 4096 : ℕ) : ℝ) ≤ f 0 := Nat.cast_le.2 h1
      push_cast at this
      simp only [arr, mul_zero, add_zero]
      linarith
    simp only [qf, zero_add, sum_range_one]
    rw [mul_assoc]
    exact mul_nonneg h2 (mul_self_nonneg _)
  | k + 1, f, hk, hf, hs, h, x => by
    obtain ⟨hp, hr, h⟩ := psd_succ h
    have hd := pivot_sound (fun P hP => by have := abs_le.1 (hf P hP); omega) hp
    obtain ⟨g, hg, hgb, hge⟩ := step_eq hf hd
    rw [hg] at hr h
    have hs0 : ∀ i ≤ k + 1, f (21 * i) = f i := fun i hi => by
      have := hs i hi 0 (by omega)
      simpa using this
    have hgs : ∀ i ≤ k, ∀ j ≤ k, g (21 * i + j) = g (21 * j + i) := fun i hi j hj => by
      have e1 := hge i (by omega) j (by omega)
      have e2 := hge j (by omega) i (by omega)
      have e3 : stepF f (i + 1) (j + 1) = stepF f (j + 1) (i + 1) := by
        unfold stepF
        rw [hs (i + 1) (by omega) (j + 1) (by omega), hs0 (i + 1) (by omega),
          hs0 (j + 1) (by omega)]
        ring
      rw [e3, ← e2] at e1
      by_cases hij : i = j
      · rw [hij]
      · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)] at e1
        omega
    have ih := psd_sound k g (by omega) (inRange_sound hgb hr) hgs h
    have ha0 : arr f 0 0 = ((f 0 - 2 ^ 52 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      simp only [arr, mul_zero, add_zero]
      push_cast
      ring
    refine qf_step (a' := arr g) hk (fun i hi => ?_) ?_ (fun i hi j hj => ?_) ih x
    · simp only [arr, add_zero, mul_zero, zero_add]
      rw [hs0 i hi]
    · rw [ha0]
      exact_mod_cast (show 0 < f 0 - 2 ^ 52 by omega)
    · have e1 := hge i (by omega) j (by omega)
      have e2 : ((g (21 * i + j) : ℤ) : ℝ) + ((if i = j then 42 else 0 : ℤ) : ℝ) =
          ((stepF f (i + 1) (j + 1) / 2 ^ 62 : ℤ) : ℝ) := by exact_mod_cast e1
      have e3 := floor_err (stepF f (i + 1) (j + 1))
      have hz : |arr f (i + 1) 0 * arr f 0 (j + 1)| ≤ 2 ^ 62 := by
        rw [abs_mul]
        calc _ ≤ (2 : ℝ) ^ 31 * 2 ^ 31 := mul_le_mul (abs_arr_le hf (by omega) (by omega))
              (abs_arr_le hf (by omega) (by omega)) (abs_nonneg _) (by positivity)
          _ = 2 ^ 62 := by norm_num
      have e4 := rcp_mul_err (d := f 0 - 2 ^ 52) (by omega) hz
      rw [← ha0, div_self (by positivity)] at e4
      have e5 : (stepF f (i + 1) (j + 1) : ℝ) / 2 ^ 62 = arr f (i + 1) (j + 1) + 2 ^ 52 -
          ((2 ^ 62 / (f 0 - 2 ^ 52) + 1 : ℕ) : ℝ) *
            (arr f (i + 1) 0 * arr f 0 (j + 1)) / 2 ^ 62 := by
        unfold stepF arr
        generalize 2 ^ 62 / (f 0 - 2 ^ 52) + 1 = rho
        simp only [mul_zero, zero_add, add_zero]
        push_cast
        ring
      have e6 : arr g i j + (if i = j then 42 else 0) =
          ((stepF f (i + 1) (j + 1) / 2 ^ 62 : ℤ) : ℝ) - 2 ^ 52 := by
        rw [← e2, arr]
        split_ifs <;> push_cast <;> ring
      rw [e6]
      rw [e5] at e3
      rw [abs_le] at e3 e4 ⊢
      constructor <;> linarith [e3.1, e3.2, e4.1, e4.2]

/-! ### The Schur complement of a word -/

theorem diag_bounds (D k : ℕ) : 2 ^ 13 ≤ diag D k ∧ diag D k ≤ 2 ^ 21 := by
  have h1 : diag D k = cond (Nat.beq (D % 2) 0) ((D >>> (11 * k + 1) % 2048 + 16) * 512)
    ((D >>> (17 * k + 1) % 131072 + 1024) * 8) := rfl
  rw [h1]
  cases Nat.beq (D % 2) 0
  · simp only [Bool.cond_false]
    omega
  · simp only [Bool.cond_true]
    omega

theorem total_eq (F : ℕ → ℕ) : ∀ n, total F n = ∑ k ∈ range n, F k
  | 0 => rfl
  | n + 1 => by
    rw [sum_range_succ, ← total_eq F n]
    rfl

/-- The digits of `term`, without the offset `2⁸⁸`. -/
noncomputable def termF (g : ℕ → ℕ) (D k i j : ℕ) : ℤ :=
  (if i = k ∧ j = k then 2 ^ 62 * (diag D k : ℤ) else 0) + (2 ^ 62 / diag D k + 1 : ℕ) *
    ((g (21 * i + k) - 2 ^ 19) * (g (21 * k + j) - 2 ^ 19))

theorem termF_bounds {g : ℕ → ℕ} (hg : ∀ P < 441, |(g P : ℤ) - 2 ^ 19| ≤ 2 ^ 19) (D : ℕ)
    {i j k : ℕ} (hi : i < 21) (hj : j < 21) (hk : k < 21) :
    -2 ^ 88 ≤ termF g D k i j ∧ termF g D k i j ≤ 2 ^ 88 := by
  have h1 := abs_mul_le_of (hg (21 * i + k) (by omega)) (hg (21 * k + j) (by omega))
  obtain ⟨hd1, hd2⟩ := diag_bounds D k
  have h2 : 2 ^ 62 / diag D k + 1 ≤ 2 ^ 49 + 1 := by
    have : 2 ^ 62 / diag D k ≤ 2 ^ 62 / 2 ^ 13 := Nat.div_le_div_left hd1 (by norm_num)
    omega
  have h3 : |((2 ^ 62 / diag D k + 1 : ℕ) : ℤ)| ≤ 2 ^ 49 + 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast h2
  have h4 := abs_mul_le_of h3 h1
  have h5 : (diag D k : ℤ) ≤ 2 ^ 21 := by exact_mod_cast hd2
  have h6 : (0 : ℤ) ≤ diag D k := Int.natCast_nonneg _
  unfold termF
  rw [abs_le] at h4
  split_ifs
  · constructor <;> linarith [h4.1, h4.2]
  · constructor <;> linarith [h4.1, h4.2]

theorem ez_single (c : ℤ) {k : ℕ} (hk : k < 21) :
    ez (fun i j => if i = k ∧ j = k then c else 0) = c * 2 ^ (2816 * k) := by
  unfold ez
  rw [sum_eq_single_of_mem k (mem_range.2 hk) fun i _ hi => sum_eq_zero fun j _ => by simp [hi],
    sum_eq_single_of_mem k (mem_range.2 hk) fun j _ hj => by simp [hj]]
  simp only [and_self, ite_true]
  congr 2
  ring

theorem ez_sum (F : ℕ → ℕ → ℕ → ℤ) (n : ℕ) :
    ∑ k ∈ range n, ez (F k) = ez fun i j => ∑ k ∈ range n, F k i j := by
  induction n with
  | zero => simp [ez]
  | succ n ih => simp only [sum_range_succ, ih, ez_add]

theorem cZ_cast : (cZ : ℤ) = ez fun _ _ => 1 := by rw [cZ_eq, enc_eq_ez]; simp

theorem term_eq {g : ℕ → ℕ} (hg : ∀ P < 441, |(g P : ℤ) - 2 ^ 19| ≤ 2 ^ 19) (D : ℕ) {k : ℕ}
    (hk : k < 21) :
    ((term (enc 128 g 441) D k : ℕ) : ℤ) = ez fun i j => 2 ^ 88 + termF g D k i j := by
  have hg' : ∀ P < 441, g P < 2 ^ 128 := fun P hP => by
    have := abs_le.1 (hg P hP)
    omega
  have ho := outer_eq (col_eq hg' hk) (row_eq hg' hk) 524288
  generalize hc : cross (col (enc 128 g 441) k) (row (enc 128 g 441) k) 524288 = c at ho
  generalize hl : lin (col (enc 128 g 441) k) (row (enc 128 g 441) k) 524288 = l at ho
  have h1 : term (enc 128 g 441) D k = 2 ^ 88 * cZ + diag D k * 2 ^ (62 + 2816 * k) +
      (2 ^ 62 / diag D k + 1) * c - (2 ^ 62 / diag D k + 1) * l := by
    rw [← hc, ← hl, ← cKZ_eq]
    exact term_def _ _ _
  have hez : (2 ^ 88 : ℤ) * cZ + diag D k * 2 ^ (62 + 2816 * k) +
      (2 ^ 62 / diag D k + 1 : ℕ) * ((c : ℤ) - l) = ez fun i j => 2 ^ 88 + termF g D k i j := by
    rw [ho, cZ_cast, ez_mul, ez_mul, pow_add, mul_left_comm, ← mul_assoc,
      ← mul_comm ((diag D k : ℤ)), mul_comm (diag D k : ℤ), ← ez_single _ hk, ez_add, ez_add]
    refine ez_congr fun i _ j _ => ?_
    unfold termF
    generalize 2 ^ 62 / diag D k + 1 = rho
    push_cast
    split_ifs <;> ring
  have hpos : 0 ≤ ez fun i j => 2 ^ 88 + termF g D k i j :=
    ez_nonneg fun i hi j hj => by linarith [(termF_bounds hg D hi hj hk).1]
  rw [← hez] at hpos ⊢
  rw [h1, Nat.cast_sub (by zify at hpos ⊢; linarith)]
  push_cast
  ring

/-- Digits of the Schur complement, before rounding. -/
noncomputable def gramF (g : ℕ → ℕ) (D i j : ℕ) : ℤ :=
  2 ^ 114 + 1024 * ∑ k ∈ range 21, termF g D k i j

theorem gramF_bounds {g : ℕ → ℕ} (hg : ∀ P < 441, |(g P : ℤ) - 2 ^ 19| ≤ 2 ^ 19) (D : ℕ)
    {i j : ℕ} (hi : i < 21) (hj : j < 21) :
    2 ^ 62 * 42 ≤ gramF g D i j ∧ gramF g D i j < 2 ^ 127 := by
  have h1 : ∑ k ∈ range 21, termF g D k i j ≤ ∑ _k ∈ range 21, (2 : ℤ) ^ 88 :=
    sum_le_sum fun k hk => (termF_bounds hg D hi hj (mem_range.1 hk)).2
  have h2 : ∑ _k ∈ range 21, -(2 : ℤ) ^ 88 ≤ ∑ k ∈ range 21, termF g D k i j :=
    sum_le_sum fun k hk => (termF_bounds hg D hi hj (mem_range.1 hk)).1
  simp only [sum_const, card_range, nsmul_eq_mul] at h1 h2
  unfold gramF
  constructor <;> push_cast at h1 h2 <;> linarith

theorem gram_eq {g : ℕ → ℕ} (hg : ∀ P < 441, |(g P : ℤ) - 2 ^ 19| ≤ 2 ^ 19) (D : ℕ) :
    ∃ h : ℕ → ℕ, gram (enc 128 g 441) D = enc 128 h 441 ∧ (∀ P < 441, h P < 2 ^ 127) ∧
      ∀ i < 21, ∀ j < 21,
        (h (21 * i + j) : ℤ) + (if i = j then 42 else 0) = gramF g D i j / 2 ^ 62 := by
  obtain ⟨t, ht⟩ : ∃ t, t = 1024 * total (term (enc 128 g 441) D) 21 + cBZ := ⟨_, rfl⟩
  have h1 : gram (enc 128 g 441) D = (t >>> (62 + 128 * 0) &&& cLM) - cEI := by
    rw [ht]
    exact gram_def _ _
  have ht' : (t : ℤ) = ez (gramF g D) := by
    rw [ht, total_eq, cBZ_eq]
    push_cast
    rw [sum_congr rfl fun k hk => term_eq hg D (mem_range.1 hk), ez_sum, cZ_cast, ez_mul,
      ez_mul, ez_add]
    refine ez_congr fun i _ j _ => ?_
    rw [gramF, sum_add_distrib, sum_const, card_range]
    norm_num
    ring
  have hb := fun i (hi : i < 21) j (hj : j < 21) => gramF_bounds hg D hi hj
  rw [round_ez (fun i hi j hj => by linarith [(hb i hi j hj).1])
    (fun i hi j hj => by linarith [(hb i hi j hj).2]) ht'] at h1
  simp only [add_zero] at h1
  have hq : ∀ P < 441, 42 ≤ (gramF g D (P / 21) (P % 21)).toNat / 2 ^ 62 ∧
      (gramF g D (P / 21) (P % 21)).toNat / 2 ^ 62 < 2 ^ 66 := fun P hP => by
    have := hb (P / 21) (by omega) (P % 21) (by omega)
    omega
  refine ⟨fun P => (gramF g D (P / 21) (P % 21)).toNat / 2 ^ 62 -
    (if P % 22 = 0 then 42 else 0), ?_, fun P hP => ?_, fun i hi j hj => ?_⟩
  · rw [h1]
    rw [cEI_eq]
    refine Nat.sub_eq_of_eq_add ?_
    rw [enc_add]
    refine enc_congr fun P hP => ?_
    have := hq P hP
    rw [ite_eq_left hP]
    split_ifs <;> omega
  · have := hq P hP
    simp only
    split_ifs <;> omega
  · have h2 := hq (21 * i + j) (by omega)
    have e1 : (21 * i + j) / 21 = i := by omega
    have e2 : (21 * i + j) % 21 = j := by omega
    have h4 := cast_toNat_div (x := gramF g D i j) (by linarith [(hb i hi j hj).1])
    rw [e1, e2] at h2
    simp only [e1, e2]
    rw [← h4]
    by_cases hij : i = j
    · rw [ite_eq_left (by omega), ite_eq_left hij, Nat.cast_sub h2.1]
      push_cast
      ring
    · rw [ite_eq_right (by omega), ite_eq_right hij]
      simp

/-- **Soundness of the test.** -/
theorem test_sound {g : ℕ → ℕ} {D : ℕ} (hg : ∀ P < 441, |(g P : ℤ) - 2 ^ 19| ≤ 2 ^ 19)
    (hA : ∀ i < 21, ∀ j < 21, (g (21 * i + j) : ℤ) - 2 ^ 19 = -(g (21 * j + i) - 2 ^ 19))
    (h : test (enc 128 g 441) D = true) {x y : ℕ → ℝ} (hxy : ∀ i < 21, x i ^ 2 + y i ^ 2 ≤ 1) :
    ∑ i ∈ range 21, ∑ j ∈ range 21, ((g (21 * i + j) : ℝ) - 2 ^ 19) * x i * y j ≤ 1048731 := by
  obtain ⟨hS, hr, h⟩ := test_def h
  obtain ⟨s, hs, hsb, hse⟩ := gram_eq hg D
  rw [hs] at hr h
  have hsym : ∀ i ≤ 20, ∀ j ≤ 20, s (21 * i + j) = s (21 * j + i) := fun i hi j hj => by
    have e1 := hse i (by omega) j (by omega)
    have e2 := hse j (by omega) i (by omega)
    have e3 : gramF g D i j = gramF g D j i := by
      unfold gramF
      refine congrArg (fun z : ℤ => 2 ^ 114 + 1024 * z) (sum_congr rfl fun k hk => ?_)
      have hk' := mem_range.1 hk
      unfold termF
      rw [hA i (by omega) k hk', hA k hk' j (by omega), neg_mul_neg]
      simp only [and_comm (a := i = k)]
      ring
    rw [e3, ← e2] at e1
    by_cases hij : i = j
    · rw [hij]
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)] at e1
      omega
  have hq := psd_sound 20 s le_rfl (inRange_sound hsb hr) hsym h
  set A : ℕ → ℕ → ℝ := fun i j => (g (21 * i + j) : ℝ) - 2 ^ 19 with hAdef
  have hAb : ∀ i < 21, ∀ j < 21, |A i j| ≤ 2 ^ 19 := fun i hi j hj => by
    have := hg (21 * i + j) (by omega)
    change |(g (21 * i + j) : ℝ) - 2 ^ 19| ≤ 2 ^ 19
    exact_mod_cast this
  have hd0 : ∀ i, 0 < diag D i := fun i => by have := (diag_bounds D i).1; omega
  have key := bilin_le (n := 21) le_rfl (A := A) (s := arr s) (d := fun k => (diag D k : ℝ))
    (fun i hi j hj => by
      have := hA i hi j hj
      change (g (21 * i + j) : ℝ) - 2 ^ 19 = -((g (21 * j + i) : ℝ) - 2 ^ 19)
      exact_mod_cast this)
    (fun i _ => by exact_mod_cast hd0 i) (fun i hi j hj => ?_) hq x y
  · refine key.trans ?_
    have h1 : ∑ i ∈ range 21, (diag D i : ℝ) * (x i ^ 2 + y i ^ 2) ≤
        ∑ i ∈ range 21, (diag D i : ℝ) :=
      sum_le_sum fun i hi => mul_le_of_le_one_right (by positivity) (hxy i (mem_range.1 hi))
    have h2 : ((∑ i ∈ range 21, diag D i : ℕ) : ℝ) ≤ (2097462 : ℕ) := by
      rw [← total_eq]
      exact Nat.cast_le.2 hS
    push_cast at h2
    linarith
  · have e1 := hse i hi j hj
    have e2 : ((s (21 * i + j) : ℤ) : ℝ) + ((if i = j then 42 else 0 : ℤ) : ℝ) =
        ((gramF g D i j / 2 ^ 62 : ℤ) : ℝ) := by exact_mod_cast e1
    have e3 := floor_err (gramF g D i j)
    have e4 : ∀ k ∈ range 21, |((2 ^ 62 / diag D k + 1 : ℕ) : ℝ) * (A i k * A k j) / 2 ^ 62 -
        A i k * A k j / diag D k| ≤ 2 ^ 38 / 2 ^ 62 := fun k hk => by
      refine rcp_mul_err (hd0 k) ?_
      rw [abs_mul]
      calc _ ≤ (2 : ℝ) ^ 19 * 2 ^ 19 := mul_le_mul (hAb i hi k (mem_range.1 hk))
            (hAb k (mem_range.1 hk) j hj) (abs_nonneg _) (by positivity)
        _ = 2 ^ 38 := by norm_num
    have e5 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum e4)
    rw [sum_sub_distrib] at e5
    simp only [sum_const, card_range, nsmul_eq_mul] at e5
    have e6 : (gramF g D i j : ℝ) / 2 ^ 62 = 2 ^ 52 +
        1024 * ((if i = j then (diag D i : ℝ) else 0) +
        ∑ k ∈ range 21, ((2 ^ 62 / diag D k + 1 : ℕ) : ℝ) * (A i k * A k j) / 2 ^ 62) := by
      have e7 : ∑ k ∈ range 21, (termF g D k i j : ℝ) =
          2 ^ 62 * (if i = j then (diag D i : ℝ) else 0) + ∑ k ∈ range 21,
            ((2 ^ 62 / diag D k + 1 : ℕ) : ℝ) * (A i k * A k j) := by
        have e8 : ∑ k ∈ range 21, (if i = k ∧ j = k then (2 : ℝ) ^ 62 * (diag D k : ℝ) else 0) =
            2 ^ 62 * (if i = j then (diag D i : ℝ) else 0) := by
          rw [sum_eq_single_of_mem i (mem_range.2 hi) fun k _ hk => by simp [hk.symm]]
          by_cases hij : i = j
          · simp [hij]
          · simp [hij, Ne.symm hij]
        rw [← e8, ← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        unfold termF
        generalize 2 ^ 62 / diag D k + 1 = rho
        rw [hAdef]
        split_ifs <;> push_cast <;> ring
      rw [gramF]
      push_cast
      rw [e7, ← sum_div]
      push_cast
      ring
    have e9 : arr s i j + (if i = j then 42 else 0) =
        ((gramF g D i j / 2 ^ 62 : ℤ) : ℝ) - 2 ^ 52 := by
      rw [← e2, arr]
      split_ifs <;> push_cast <;> ring
    rw [e9]
    rw [e6] at e3
    rw [abs_le] at e3 e5 ⊢
    have e10 : ((21 : ℕ) : ℝ) * (2 ^ 38 / 2 ^ 62) ≤ 1 / 1024 := by norm_num
    constructor <;> linarith [e3.1, e3.2, e5.1, e5.2]

end Petrie21Psd
