/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.TorusElim
public import Mathlib.Data.List.Chain
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.IntervalCases

/-!
# Enumeration of the boxes of the torus calibration

A box is a list `l = [l_0, …, l_11]` of cells `0 ≤ l_i ≤ 11` with `|l_i - l_{i+1}| ≤ 1` and
`|l_0 + l_11 - 11| ≤ 1` (`Adm`): the next entries are `l_{i+12} = 11 - l_i`. For every box we need
(`Bound`)

  `∑_{i<j} W_{j-i}(l_i, l_j) det (z_i, z_j) ≤ 1048578 = 2²⁰ + 2`  for `|z_i| ≤ 1`,

where `W` is the integer weight table. The left side is invariant under the shift
`l ↦ [l_1, …, l_11, 11 - l_0]` and under reversal, so it is enough to check boxes whose code
(base `16`, last entry most significant) is maximal among the 48 images (`Canonical`).

* `walk`: a depth-first enumeration of the canonical boxes, from the last entry `h` to the first.
  At each canonical box it takes the next certificate from a list and runs the positivity test
  `leaf` of `GromovFillingArea.TorusElim`.
* `walk_sound`: if the walk returns `true`, all canonical boxes ending in `l` satisfy `Bound`.
* `bound_of_canonical`: canonical boxes suffice.
-/

@[expose] public section

namespace TorusCalibration

/-! ### The weight table -/

/-- Base `2 ^ 320` digits of the packed weight table. -/
def tableDigits : List ℕ := [
    0x80001000020000400008000100002000040000800010000200004000080001000020000400008000,
    0x00008000100002000040000800010000200004000080001000020000400008000100002000040000,
    0x00040000800010000200004000080001000020000400008000100002000040000800010000200004,
    0x00200004000080001000020000400008000100002000040000800010000200004000080001000020,
    0x01000020000400008000100002000040000800010000200004000080001000020000400008000100,
    0x08000100002000040000800010000200004000080001000020000400008000100002000040000800,
    0x40000800010000200004000080001000020000400008000100002000040000800010000200004000,
    0x00004000080001000020000400008000100002000040000800010000200004000080001000020000,
    0x000200004000080001000020001dddd7df0b10000200004000080001000020000400008000100002,
    0x00100002000040000800010000200004000080001000051f70f6f3bbbba100002000040000800010,
    0x005db00a2ae1f410400008000100002000040000800010000200004000080000fa0826e64a3ee080,
    0x0400008000100002000034cd061df0bb602000040000800010000200004000080001000020000400,
    0x200004000080001000020000400008000100001aed835ad8699a1000020000400008000100002000,
    0xc3be1a668400008000100002000040000800010000200004000080000d3341ad6c35db0800010000,
    0x00010000200003e82051570bb602000040000800010000200004000080001000020000400005db00,
    0x000800010000200004000080001000051f704dcc87d0410000200004000080001000020000400008,
    0xe840000800010000200004000080001000020000400008000777747b79ca3ee08000100002000040,
    0xc59568e84888b7610000200004000080001000020000400008000100003b3ec45bb08000fbe16eee,
    0x100002000040000bb6a1898644a04b2ad0ecfb10000200004000080001000020000400008000205f,
    0x8000100002000040000800010000200003d8587bdb109243130c817f080001000020000400008000,
    0xb9c076100f616200004000080001000020000400008000100001d2bc3b080762b0f7b62eda840000,
    0x000400007b0b0ec201dce03b9a874af100002000040000800010000200004000080000e95e1dcd43,
    0x002000040000800010000200005db507bdb0ec561d8403a578800010000200004000080001000020,
    0x3176d42000040000800010000200004000080001000040bf86261884920f7b61ec2c400008000100,
    0x08000116ec74244b2ad102fe100002000040000800010000200004000080001d9f65956889408c4c,
    0x400008000134ae3bcbc4000080001000022dd8767d88000100002000040000800010000200004000,
    0x0000400008000100002000040000bfaf22d12536549acd8800010000200004000080001000020000,
    0xd0c4e29c8b4489a57100002000040000800010000200006f040f0a82714e5a2c8a6ca8ef2f100002,
    0x001286e22490461f8a20b1a9103c2a05fd7880001000020000400008000100002e63c5cd80d48821,
    0x008000100002000040000b98f112481fab03f6c88c3f173603782040000800010000200004000080,
    0xc449209437100002000040000800010000200006f040b9b01187e1fb643f56089241731e20000400,
    0x45a249c5390e861a9102e6c05cc7880001000020000400008000100002febc78540d48814416230f,
    0x0000200004000080001de5e53654b459138a71e150378204000080001000020000400008000134ae,
    0xa5710000200004000080001000020000400008000100004d66ca6ca9168917f5e200004000080001,
    0x000800010000200004000080001000020000400009b7c1ba52200004000080001000020000779789,
    0xb05f6910b95282a2497f0666408000100002000040000800010000200003d800d46a211c03332040,
    0x0200004000080001469e2995467ad119952aab45054484700dd29100002000040000800010000235,
    0x19eb42fb483d8008000100002000040000a34f11cd024ea857670e7ea2332a42e546a3509b7c1000,
    0xcf5a15d9c22aac42af893aa14caa235b0400008000100002000046b60a655127542157c45558aece,
    0x00008000136f8351a885ca919951cfd42bb3849d508e681469e20000400008000100001ec005f690,
    0xb4846b60800010000200004000080001ba5242380a0a89555a2332a33d68532a8a34f10000200004,
    0x00200006664108e01a8d41ec004000080001000020000400008000100003332092fe141512172a2f,
    0xd1000020000400008000100002000040000dd29136f8200004000080001000020000400008000100,
    0x08000100002274053370c7071195c200004000080001000020000400008000100002000050718bea,
    0x465708000100002000040000800016b7e29d7c59c18d2a1168de1bf4840000800010000200004000,
    0xf8ac7fcb9174e1f1e034a8463838bead100002000040000c08f1dc3236ce06f798f8f01babe2d1bc,
    0x0002274053af8db381fc563a2a4745f0ff971bde62ce0c53370a0e310000200005adf8ee19225d83,
    0xec1dc322d6fc400008000141c6299b859c18def31ff2e3a2f874548fe2b1b67029d7c44e80800010,
    0x78dd5f1f1e037bcc6d9c0ee191811e2000040000800017d5a31c1c69508f8f022e9c3fe5c7f15912,
    0x0400008000100002000037e90b46f1a5422ce0c53af8b5bf100002000040000800010000232b85a3,
    0x2838c40000800010000200004000080001000020000400008cae18e0e299b844e808000100002000,
    0x000020000400008000100002de5c5bcb880001000020000400008000100002000040000800017d5a,
    0x5df0dc282000040000800010000200004000080001063a4472488e48831d10000200004000080001,
    0x0a0a7aa218e2642e0c85c10c7114f541b8504000080001000020000400006e141abbe5688cad118d,
    0x8c88e48b7971000020c746aef90c712d07a7a118f4231683d218e23577c418e88000100002000037,
    0xc9980933011e846321705688c88e48b79716f2e44724ad11990b83d08c9980933011e84632170568,
    0x1000020c746aef90c712d07a7a118f4231683d218e23577c418e8800016f2e44724ad11990b83d08,
    0xd5df0dc28200004000080001000020000370a0a7aa218e2642e0c85c10c7114f541b850400008000,
    0x000080001063a4472488e48831d10000200004000080001000020000400006e141abbe5688cad118,
    0x0004000080001000020000400008000100002de5c5bcb88000100002000040000800010000200004,
    0x0e299b844e8080001000020000400008000100002000040000800017d5a2838c4000080001000020,
    0x0100002000037e90b46f1a5422ce0c53af8b5bf10000200004000080001000020000400008cae18e,
    0x912ec1dc322d6fc40000800010000232b85a378dd5f1f1e037bcc6d9c0ee191811e2000040000800,
    0x59c18def31ff2e3a2f874548fe2b1b67029d7c44e80800017d5a31c1c69508f8f022e9c3fe5c7f15,
    0x4a8463838bead100002274053af8db381fc563a2a4745f0ff971bde62ce0c53370a0e3141c6299b8,
    0xc3236ce06f798f8f01babe2d1bc46570800010000200005adf8ee19225d83f8ac7fcb9174e1f1e03,
    0x00100002000040000800016b7e29d7c59c18d2a1168de1bf48400008000100002000040000c08f1d,
    0x18bead10000200004000080001000020000400008000100002274053370c7071195c200004000080,
    0x040000dd29136f820000400008000100002000040000800010000200004000080001000020000507,
    0x2000040000800010000200006664108e01a8d41ec004000080001000020000400008000100002000,
    0x332a33d68532a8a34f1000020000400008000100003332092fe141512172a2fb4846b60800010000,
    0x000136f8351a885ca919951cfd42bb3849d508e681469e200004000080001ba5242380a0a89555a2,
    0x558aece19eb42fb483d8008000100001ec005f690cf5a15d9c22aac42af893aa14caa235b0400008,
    0x0040000a34f11cd024ea857670e7ea2332a42e546a3509b7c100002000046b60a655127542157c45,
    0x2497f066640800010000200004000080001469e2995467ad119952aab45054484700dd2910000200,
    0x10000200003d800d46a211c033320400008000100002000040000800010000235b05f6910b95282a,
    0x800010000200004000080001000020000400009b7c1ba52200004000080001000020000400008000,
    0x0000800010000200004000080001000020000779789a571000020000400008000100002000040000,
    0x654b459138a71e150378204000080001000020000400008000100004d66ca6ca9168917f5e200004,
    0x0020000400008000134ae45a249c5390e861a9102e6c05cc78800010000200004000080001de5e53,
    0x01187e1fb643f56089241731e20000400008000100002febc78540d48814416230fc449209437100,
    0x88000100002000040000b98f112481fab03f6c88c3f173603782040000800010000200006f040b9b,
    0x5cd80d48821d0c4e29c8b4489a5710000200004000080001286e22490461f8a20b1a9103c2a05fd7,
    0x000040000800010000200006f040f0a82714e5a2c8a6ca8ef2f1000020000400008000100002e63c,
    0x4ae3bcbc4000080001000020000400008000100002000040000bfaf22d12536549acd88000100002,
    0x00100002000040000800010000200004000080001000020000400008000100002000040000800013,
    0x008000116ec74244b2ad102fe100002000040000800010000200004000080001000022dd8767d880,
    0xc40000800010000200004000080001d9f65956889408c4c3176d4200004000080001000020000400,
    0x200005db507bdb0ec561d8403a578800010000200004000080001000040bf86261884920f7b61ec2,
    0xf616200004000080001000020000400007b0b0ec201dce03b9a874af100002000040000800010000,
    0x000100001d2bc3b080762b0f7b62eda840000800010000200004000080000e95e1dcd43b9c076100,
    0xad0ecfb100002000040000800010000200003d8587bdb109243130c817f080001000020000400008,
    0x00400008000205fc59568e84888b761000020000400008000100002000040000bb6a1898644a04b2,
    0x0200004000080001000020000400008000100003b3ec45bb08000100002000040000800010000200,
    0x1000020000400008000fbe16eeee8400008000100002000040000800010000200004000080001000,
    0x7d0410000200004000080001000020000400008000777747b79ca3ee080001000020000400008000,
    0x0000800010000200003e82051570bb602000040000800010000200004000080001000051f704dcc8,
    0xd6c35db0800010000200004000080001000020000400005db00c3be1a66840000800010000200004,
    0x0020000400008000100001aed835ad8699a100002000040000800010000200004000080000d3341a,
    0x00a2ae1f4104000080001000020000400008000100002000034cd061df0bb6020000400008000100,
    0x0800010000200004000080000fa0826e64a3ee0800010000200004000080001000020000400005db,
    0xdddd7df0b100002000040000800010000200004000080001000051f70f6f3bbbba10000200004000,
    0x00000000000000000000000000000000100002000040000800010000200004000080001000020001]

/-- The packed weight table: `W_k(a, b) + 32768` occupies the bits from `19 (144 k + 12 a + b)`. -/
def table : ℕ := tableDigits.foldr (fun a b => Nat.add a (Nat.mul (Nat.pow 2 320) b)) 0

/-- Table lookup: `W_k(a, b) + 32768`. -/
noncomputable def wt (k a b : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight table (Nat.mul 19 (Nat.add (Nat.mul 12 (Nat.add (Nat.mul 12 k) a)) b)))
    524288

/-- The integer weight `W_k(a, b)`, scaled by `2²⁰`, as a real number. -/
noncomputable def W (k a b : ℕ) : ℝ := (wt k a b : ℝ) - 32768

theorem wt_symm : ∀ k < 12, ∀ a < 12, ∀ b < 12, wt k a b = wt k b a := by decide +kernel

theorem wt_rot : ∀ k < 12, k ≠ 0 → ∀ a < 12, ∀ b < 12, wt (12 - k) b (11 - a) = wt k a b := by
  decide +kernel

/-! ### The matrix of a box -/

/-- Row of the entries `-W_{k+j}(a, l_j)`, scaled by `2¹⁰`. -/
noncomputable def mkRow (a : ℕ) (l : List ℕ) : ℕ → Row :=
  List.rec (motive := fun _ => ℕ → Row) (fun _ => Row.nil)
    (fun b _ ih k => Row.cons 0 0 33554432 (Nat.mul 1024 (wt k a b)) (ih (Nat.succ k))) l

/-- Matrix of a box; the diagonal entries are the base `2²⁰` digits of `D`. -/
noncomputable def mkMat (l : List ℕ) : ℕ → Mat :=
  List.rec (motive := fun _ => ℕ → Mat) (fun _ => Mat.nil)
    (fun a t ih D => Mat.cons (Nat.mul 1024 (Nat.mod D 1048576)) (mkRow a t 1)
      (ih (Nat.div D 1048576))) l

/-- Sum of the first `k` digits of `D` in base `2²⁰`. -/
noncomputable def dsum (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih D => Nat.add (Nat.mod D 1048576) (ih (Nat.div D 1048576))) k

/-- The test of one box `l` with certificate `D`. -/
noncomputable def leaf (l : List ℕ) (D : ℕ) : Bool :=
  cond (Nat.ble (dsum 12 D) 2097156) (psd 12 (mkMat l D)) false

/-- `∑_j W_{k+j}(a, l_j) det (z, z_j)` with `z = (x, y)`. -/
noncomputable def rowW (a : ℕ) (x y : ℝ) : List ℕ → List (ℝ × ℝ) → ℕ → ℝ
  | b :: l, z :: zs, k => W k a b * (x * z.2 - y * z.1) + rowW a x y l zs (k + 1)
  | _, _, _ => 0

/-- `∑_{i<j} W_{j-i}(l_i, l_j) det (z_i, z_j)`. -/
noncomputable def formW : List ℕ → List (ℝ × ℝ) → ℝ
  | a :: l, z :: zs => rowW a z.1 z.2 l zs 1 + formW l zs
  | _, _ => 0

/-- The inequality wanted for the box `l`. -/
def Bound (l : List ℕ) : Prop :=
  ∀ zs : List (ℝ × ℝ), zs.length = 12 → (∀ z ∈ zs, z.1 ^ 2 + z.2 ^ 2 ≤ 1) →
    formW l zs ≤ 1048578

theorem mkRow_cons (a b k : ℕ) (l : List ℕ) :
    mkRow a (b :: l) k = .cons 0 0 33554432 (1024 * wt k a b) (mkRow a l (k + 1)) := rfl

theorem mkMat_cons (a D : ℕ) (l : List ℕ) : mkMat (a :: l) D =
    .cons (1024 * (D % 1048576)) (mkRow a l 1) (mkMat l (D / 1048576)) := rfl

theorem dsum_succ (k D : ℕ) : dsum (k + 1) D = D % 1048576 + dsum k (D / 1048576) := rfl

theorem len_mkRow (a : ℕ) : ∀ (l : List ℕ) (k : ℕ), (mkRow a l k).len = l.length
  | [], _ => rfl
  | b :: l, k => by
    rw [mkRow_cons]
    simp only [Row.len, List.length_cons, len_mkRow a l]

theorem shape_mkMat : ∀ (l : List ℕ) (D : ℕ), Shape l.length (mkMat l D)
  | [], _ => trivial
  | a :: l, D => by
    rw [mkMat_cons]
    exact ⟨len_mkRow a l 1, shape_mkMat l _⟩

theorem rowForm_mkRow (a : ℕ) (x y : ℝ) : ∀ (l : List ℕ) (zs : List (ℝ × ℝ)) (k : ℕ),
    rowForm x y (mkRow a l k) zs = -1024 * rowW a x y l zs k
  | [], _, _ => by simp [mkRow, rowForm, rowW]
  | _ :: _, [], _ => by simp [mkRow_cons, rowForm, rowW]
  | b :: l, z :: zs, k => by
    rw [mkRow_cons]
    simp only [rowForm, rowW, rowForm_mkRow a x y l zs (k + 1), W]
    push_cast
    ring

theorem matForm_mkMat_le : ∀ (l : List ℕ) (D : ℕ) (zs : List (ℝ × ℝ)),
    (∀ z ∈ zs, z.1 ^ 2 + z.2 ^ 2 ≤ 1) →
    matForm (mkMat l D) zs ≤ 1024 * (dsum l.length D : ℝ) - 2048 * formW l zs
  | [], _, _, _ => by simp [mkMat, matForm, dsum, formW]
  | _ :: _, _, [], _ => by
    simp only [mkMat_cons, matForm, formW, mul_zero, sub_zero]
    positivity
  | a :: l, D, z :: zs, h => by
    have ih := matForm_mkMat_le l (D / 1048576) zs fun w hw => h w (List.mem_cons_of_mem _ hw)
    have hz := h z List.mem_cons_self
    have hD : (0 : ℝ) ≤ ((D % 1048576 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mkMat_cons, List.length_cons, dsum_succ]
    simp only [matForm, formW, rowForm_mkRow]
    push_cast at ih ⊢
    nlinarith [mul_le_mul_of_nonneg_left hz hD]

/-- **Soundness of the box test.** -/
theorem bound_of_leaf {l : List ℕ} {D : ℕ} (hl : l.length = 12) (h : leaf l D = true) :
    Bound l := by
  intro zs hzs hz
  unfold leaf at h
  cases hd : Nat.ble (dsum 12 D) 2097156 with
  | false => rw [hd] at h; exact absurd h (by simp)
  | true =>
    rw [hd] at h
    have hs := shape_mkMat l D
    rw [hl] at hs
    have h1 := psd_sound 12 (mkMat l D) hs h zs hzs
    have h2 := matForm_mkMat_le l D zs hz
    rw [hl] at h2
    have h3 : ((dsum 12 D : ℕ) : ℝ) ≤ 2097156 := by
      exact_mod_cast Nat.le_of_ble_eq_true hd
    linarith

/-! ### Symmetries of the form -/

/-- `∑_i W_{j + (n - 1 - i)}(l_i, b) det (z_i, z)`, for a list `l` of length `n`. -/
noncomputable def colW (b : ℕ) (z : ℝ × ℝ) : List ℕ → List (ℝ × ℝ) → ℕ → ℝ
  | a :: l, y :: ys, j => W (j + l.length) a b * (y.1 * z.2 - y.2 * z.1) + colW b z l ys j
  | _, _, _ => 0

theorem rowW_append (a b : ℕ) (x y : ℝ) (z : ℝ × ℝ) : ∀ (l : List ℕ) (zs : List (ℝ × ℝ)) (k : ℕ),
    l.length = zs.length → rowW a x y (l ++ [b]) (zs ++ [z]) k =
      rowW a x y l zs k + W (k + l.length) a b * (x * z.2 - y * z.1)
  | [], [], _, _ => by simp [rowW]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | c :: l, w :: zs, k, h => by
    simp only [List.cons_append, rowW, List.length_cons]
    rw [rowW_append a b x y z l zs (k + 1) (by simpa using h),
      show k + 1 + l.length = k + (l.length + 1) by ring]
    ring

theorem formW_append (b : ℕ) (z : ℝ × ℝ) : ∀ (l : List ℕ) (zs : List (ℝ × ℝ)),
    l.length = zs.length → formW (l ++ [b]) (zs ++ [z]) = formW l zs + colW b z l zs 1
  | [], [], _ => by simp [formW, rowW, colW]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | c :: l, w :: zs, h => by
    have h' : l.length = zs.length := by simpa using h
    simp only [List.cons_append, formW, colW]
    rw [rowW_append c b w.1 w.2 z l zs 1 h', formW_append b z l zs h']
    ring

theorem colW_append (b c : ℕ) (z w : ℝ × ℝ) : ∀ (l : List ℕ) (zs : List (ℝ × ℝ)) (j : ℕ),
    l.length = zs.length → colW b z (l ++ [c]) (zs ++ [w]) j =
      colW b z l zs (j + 1) + W j c b * (w.1 * z.2 - w.2 * z.1)
  | [], [], _, _ => by simp [colW]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l, y :: ys, j, h => by
    simp only [List.cons_append, colW, List.length_append, List.length_cons, List.length_nil]
    rw [colW_append b c z w l ys j (by simpa using h),
      show j + (l.length + (0 + 1)) = j + 1 + l.length by ring]
    ring

/-- The row of the first entry equals the column of the entry twelve places later. -/
theorem rowW_eq_colW (a : ℕ) (ha : a ≤ 11) (x y : ℝ) : ∀ (l : List ℕ) (zs : List (ℝ × ℝ)) (k : ℕ),
    l.length = zs.length → k + l.length = 12 → 1 ≤ k → (∀ b ∈ l, b ≤ 11) →
    rowW a x y l zs k = colW (11 - a) (-x, -y) l zs 1
  | [], [], _, _, _, _, _ => by simp [rowW, colW]
  | [], _ :: _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, h, _, _, _ => by simp at h
  | b :: l, z :: zs, k, h, hk, hk1, hl => by
    simp only [rowW, colW]
    simp only [List.length_cons] at hk
    rw [rowW_eq_colW a ha x y l zs (k + 1) (by simpa using h) (by omega) (by omega)
      fun c hc => hl c (List.mem_cons_of_mem _ hc)]
    have hb := hl b List.mem_cons_self
    have h1 := wt_rot k (by omega) (by omega) a (by omega) b (by omega)
    rw [show 12 - k = 1 + l.length by omega] at h1
    simp only [W, h1]
    ring

/-- Mirror image of a vector. -/
def refl (z : ℝ × ℝ) : ℝ × ℝ := (z.1, -z.2)

theorem rowW_eq_colW_reverse (a : ℕ) (ha : a ≤ 11) (x y : ℝ) :
    ∀ (l : List ℕ) (zs : List (ℝ × ℝ)) (k : ℕ),
    l.length = zs.length → k + l.length ≤ 12 → (∀ b ∈ l, b ≤ 11) →
    colW a (x, -y) l.reverse (zs.map refl).reverse k = rowW a x y l zs k
  | [], [], _, _, _, _ => by simp [rowW, colW]
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | b :: l, z :: zs, k, h, hk, hl => by
    simp only [List.length_cons] at hk
    simp only [List.reverse_cons, List.map_cons]
    rw [colW_append _ _ _ _ _ _ _ (by simpa using h),
      rowW_eq_colW_reverse a ha x y l zs (k + 1) (by simpa using h) (by omega)
      fun c hc => hl c (List.mem_cons_of_mem _ hc)]
    have hb := hl b List.mem_cons_self
    have h1 := wt_symm k (by omega) a (by omega) b (by omega)
    simp only [rowW, refl, W, h1]
    ring

theorem formW_reverse : ∀ (l : List ℕ) (zs : List (ℝ × ℝ)), l.length = zs.length →
    l.length ≤ 12 → (∀ b ∈ l, b ≤ 11) →
    formW l.reverse (zs.map refl).reverse = formW l zs
  | [], [], _, _, _ => by simp [formW]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | b :: l, z :: zs, h, hk, hl => by
    simp only [List.length_cons] at hk
    simp only [List.reverse_cons, List.map_cons]
    have hl' : ∀ c ∈ l, c ≤ 11 := fun c hc => hl c (List.mem_cons_of_mem _ hc)
    rw [formW_append _ _ _ _ (by simpa using h), formW_reverse l zs (by simpa using h)
      (by omega) hl']
    simp only [formW]
    rw [show refl z = (z.1, -z.2) from rfl,
      rowW_eq_colW_reverse b (hl b List.mem_cons_self) z.1 z.2 l zs 1 (by simpa using h)
      (by omega) hl']
    ring

/-- The shift `[l_0, …, l_11] ↦ [l_1, …, l_11, 11 - l_0]`. -/
def rotL : List ℕ → List ℕ
  | [] => []
  | a :: t => t ++ [11 - a]

theorem bound_of_rotL {l : List ℕ} (hl : l.length = 12) (hd : ∀ a ∈ l, a ≤ 11)
    (h : Bound (rotL l)) : Bound l := by
  intro zs hzs hz
  match l, zs, hl, hzs with
  | a :: t, z :: ys, hl, hzs =>
    have hl' : t.length = 11 := by simpa using hl
    have hy' : ys.length = 11 := by simpa using hzs
    have ht : ∀ b ∈ t, b ≤ 11 := fun b hb => hd b (List.mem_cons_of_mem _ hb)
    have h1 := h (ys ++ [(-z.1, -z.2)]) (by simp [hy']) (by
      intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · exact hz w (List.mem_cons_of_mem _ hw)
      · rw [List.mem_singleton.1 hw]
        have := hz z List.mem_cons_self
        simpa using this)
    simp only [rotL] at h1
    rw [formW_append _ _ _ _ (hl'.trans hy'.symm)] at h1
    simp only [formW]
    rw [rowW_eq_colW a (hd a List.mem_cons_self) z.1 z.2 t ys 1 (hl'.trans hy'.symm)
      (by omega) le_rfl ht]
    linarith

theorem bound_of_reverse {l : List ℕ} (hl : l.length = 12) (hd : ∀ a ∈ l, a ≤ 11)
    (h : Bound l.reverse) : Bound l := by
  intro zs hzs hz
  rw [← formW_reverse l zs (hl.trans hzs.symm) hl.le hd]
  refine h _ (by simpa using hzs) fun w hw => ?_
  obtain ⟨z, hz', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hw)
  simpa [refl] using hz z hz'

/-! ### Admissible boxes -/

/-- Consecutive cells differ by at most one. -/
def Near (a b : ℕ) : Prop := a ≤ b + 1 ∧ b ≤ a + 1

/-- Admissible boxes: twelve cells in `{0, …, 11}`, consecutive ones differ by at most one, and
so do the last cell and `11 - l_0`. -/
def Adm (l : List ℕ) : Prop :=
  l.length = 12 ∧ (∀ a ∈ l, a ≤ 11) ∧ (l ++ [11 - l.headD 0]).IsChain Near

theorem near_symm {a b : ℕ} (h : Near a b) : Near b a := ⟨h.2, h.1⟩

theorem adm_rotL {l : List ℕ} (h : Adm l) : Adm (rotL l) := by
  obtain ⟨hl, hd, hc⟩ := h
  match l, hl with
  | a :: b :: t, hl =>
    have ha := hd a (by simp)
    have hb := hd b (by simp)
    refine ⟨by simpa [rotL] using hl, ?_, ?_⟩
    · intro c hc'
      simp only [rotL, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hc' | rfl
      · exact hd c (List.mem_cons_of_mem _ hc')
      · omega
    · simp only [rotL, List.headD_cons, List.cons_append] at hc ⊢
      have hc' := List.isChain_cons_cons.1 hc
      rw [← List.cons_append, List.isChain_append]
      refine ⟨by simpa using hc'.2, by simp, ?_⟩
      intro x hx y hy
      simp only [Option.mem_def] at hx hy
      have hx' : x = 11 - a := by
        have : (b :: (t ++ [11 - a])).getLast? = some (11 - a) := by
          rw [← List.cons_append, List.getLast?_append]
          simp
        rw [this] at hx
        exact (Option.some.inj hx).symm
      have hy' : y = 11 - b := by simpa using hy.symm
      have := hc'.1
      unfold Near at this ⊢
      omega

theorem adm_iterate {l : List ℕ} (h : Adm l) (i : ℕ) : Adm (rotL^[i] l) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact adm_rotL ih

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
      have h1 := hc.2.2 b (Option.mem_def.2 List.getLast?_concat) (11 - a) (by simp)
      intro x hx y hy
      have hx' : x = a := by
        rw [List.getLast?_reverse] at hx
        simpa using hx.symm
      have hy' : y = 11 - b := by simpa using hy.symm
      unfold Near at h1 ⊢
      omega

theorem bound_of_iterate {l : List ℕ} (h : Adm l) : ∀ i : ℕ, Bound (rotL^[i] l) → Bound l
  | 0, h' => h'
  | i + 1, h' => by
    rw [Function.iterate_succ_apply'] at h'
    have hi := adm_iterate h i
    exact bound_of_iterate h i (bound_of_rotL hi.1 hi.2.1 h')

/-! ### Codes and canonical boxes -/

/-- The code of a box: base `16`, the last entry is the most significant digit. -/
def code : List ℕ → ℕ
  | [] => 0
  | a :: t => a + 16 * code t

/-- The shift on codes. -/
def rotc (y : ℕ) : ℕ :=
  Nat.add (Nat.div y 16) (Nat.mul 17592186044416 (Nat.sub 11 (Nat.mod y 16)))

theorem code_append (b : ℕ) : ∀ t : List ℕ, code (t ++ [b]) = code t + 16 ^ t.length * b
  | [] => by simp [code]
  | a :: t => by
    simp only [List.cons_append, code, code_append b t, List.length_cons]
    ring

theorem code_lt : ∀ t : List ℕ, (∀ a ∈ t, a ≤ 11) → code t < 16 ^ t.length
  | [], _ => by simp [code]
  | a :: t, h => by
    have h1 := h a List.mem_cons_self
    have h2 := code_lt t fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [code, List.length_cons, pow_succ]
    omega

theorem code_rotL {l : List ℕ} (hl : l.length = 12) (hd : ∀ a ∈ l, a ≤ 11) :
    code (rotL l) = rotc (code l) := by
  match l, hl with
  | a :: t, hl =>
    have ha := hd a List.mem_cons_self
    have ht : t.length = 11 := by simpa using hl
    change code (t ++ [11 - a]) = (code (a :: t)) / 16 + 17592186044416 * (11 - code (a :: t) % 16)
    rw [code_append, ht]
    simp only [code]
    have h1 : (a + 16 * code t) / 16 = code t := by omega
    have h2 : (a + 16 * code t) % 16 = a := by omega
    rw [h1, h2]
    norm_num

theorem code_iterate {l : List ℕ} (h : Adm l) (i : ℕ) :
    rotc^[i] (code l) = code (rotL^[i] l) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi := adm_iterate h i
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, code_rotL hi.1 hi.2.1]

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

/-- A box whose code is maximal among its 48 images. -/
def Canonical (l : List ℕ) : Prop :=
  (∀ i < 24, code (rotL^[i] l) ≤ code l) ∧ ∀ i < 24, code (rotL^[i] l.reverse) ≤ code l

/-- **Canonical boxes suffice**: induction on the code, from the top. -/
theorem bound_of_canonical (H : ∀ l, Adm l → Canonical l → Bound l) (l : List ℕ) (h : Adm l) :
    Bound l := by
  obtain ⟨n, hn⟩ : ∃ n, n = 16 ^ 12 - code l := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    have lt12 : ∀ l', Adm l' → code l' < 16 ^ 12 := fun l' h' => by
      have := code_lt l' h'.2.1
      rwa [h'.1] at this
    by_cases hc : Canonical l
    · exact H l h hc
    · unfold Canonical at hc
      rw [not_and_or] at hc
      push Not at hc
      rcases hc with ⟨i, -, hi⟩ | ⟨i, -, hi⟩
      · have h' := adm_iterate h i
        have := lt12 _ h'
        exact bound_of_iterate h i (ih _ (by omega) _ h' rfl)
      · have h' := adm_iterate (adm_reverse h) i
        have := lt12 _ h'
        exact bound_of_reverse h.1 h.2.1
          (bound_of_iterate (adm_reverse h) i (ih _ (by omega) _ h' rfl))

/-! ### Pruning -/

theorem rotL_iterate_append (t : List ℕ) : ∀ s : List ℕ,
    rotL^[s.length] (s ++ t) = t ++ s.map (11 - ·)
  | [] => by simp
  | a :: s => by
    rw [List.length_cons, Function.iterate_succ_apply]
    change rotL^[s.length] (s ++ t ++ [11 - a]) = _
    rw [List.append_assoc, rotL_iterate_append (t ++ [11 - a]) s]
    simp

/-- The last entry of an image is at most the last entry of a canonical box. -/
theorem last_le {M N : List ℕ} {b h : ℕ} (hM : M.length = N.length) (hN : ∀ a ∈ N, a ≤ 11)
    (hc : code (M ++ [b]) ≤ code (N ++ [h])) : b ≤ h := by
  rw [code_append, code_append, hM] at hc
  have h1 := code_lt N hN
  by_contra hb
  have h2 : 16 ^ N.length * (h + 1) ≤ 16 ^ N.length * b := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add, Nat.mul_one] at h2
  omega

/-- In a canonical box with last entry `h` all entries lie in `[11 - h, h]`. -/
theorem canonical_range {N : List ℕ} {h : ℕ} (hA : Adm (N ++ [h])) (hC : Canonical (N ++ [h]))
    {a : ℕ} (ha : a ∈ N ++ [h]) : 11 - h ≤ a ∧ a ≤ h := by
  obtain ⟨s, t, hst⟩ := List.append_of_mem ha
  have hN : ∀ a ∈ N, a ≤ 11 := fun b hb => hA.2.1 b (by simp [hb])
  have hlen : N.length = 11 := by simpa using hA.1
  have ha11 := hA.2.1 a ha
  have hs : s.length + t.length = 11 := by
    have := congrArg List.length hst
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  have e1 : rotL^[s.length + 1] (N ++ [h]) = (t ++ s.map (11 - ·)) ++ [11 - a] := by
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
  · have hlt : s.length + 1 ≤ 11 := by simp at hs; omega
    have e2 : rotL^[12] (N ++ [h]) = (N ++ [h]).map (11 - ·) := by
      have := rotL_iterate_append [] (N ++ [h])
      rwa [hA.1, List.append_nil, List.nil_append] at this
    have e3 : rotL^[s.length + 1 + 12] (N ++ [h]) =
        ((t' ++ [b]).map (11 - ·) ++ (s.map (11 - ·)).map (11 - ·)) ++ [11 - (11 - a)] := by
      rw [Function.iterate_add_apply, e2, hst]
      have := rotL_iterate_append ((t' ++ [b]).map (11 - ·)) ((s ++ [a]).map (11 - ·))
      simp only [List.length_map, List.length_append, List.length_cons, List.length_nil,
        List.map_append, List.map_cons, List.map_nil, List.append_assoc] at this ⊢
      simpa using this
    have h3 := hC.1 (s.length + 1 + 12) (by omega)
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

/-- All canonical boxes with the given ending satisfy the bound. -/
def Cov (m : ℕ) (l : List ℕ) : Prop :=
  ∀ pre : List ℕ, pre.length = m → Adm (pre ++ l) → Canonical (pre ++ l) → Bound (pre ++ l)

theorem closure_bounds {L : List ℕ} {h : ℕ} (hA : Adm L) (hL : L.getLast? = some h) :
    10 ≤ L.headD 0 + h ∧ L.headD 0 + h ≤ 12 := by
  have h1 := (List.isChain_append.1 hA.2.2).2.2 h (by simp [hL]) (11 - L.headD 0) (by simp)
  have h2 : L.headD 0 ≤ 11 := by
    match L, hA.1 with
    | a :: t, _ => exact hA.2.1 a List.mem_cons_self
  unfold Near at h1
  omega

/-- One step of the enumeration. -/
theorem cov_step {h m x : ℕ} {l : List ℕ} (hl : (x :: l).getLast? = some h)
    (h1 : 12 - h ≤ x → Cov m ((x - 1) :: x :: l)) (h2 : x + h ≤ 12 + m → Cov m (x :: x :: l))
    (h3 : x + 1 ≤ h → x + 1 + h ≤ 12 + m → Cov m ((x + 1) :: x :: l)) :
    Cov (m + 1) (x :: l) := by
  intro pre hpre hA hC
  rcases pre.eq_nil_or_concat with rfl | ⟨pre, x', rfl⟩
  · simp at hpre
  have hpre' : pre.length = m := by simpa using hpre
  rw [List.concat_eq_append, List.append_assoc, List.singleton_append] at hA hC ⊢
  have hlast : (pre ++ x' :: x :: l).getLast? = some h := by
    rw [List.getLast?_append, List.getLast?_cons_cons, hl]
    rfl
  obtain ⟨N, hN⟩ : ∃ N, pre ++ x' :: x :: l = N ++ [h] :=
    List.getLast?_eq_some_iff.1 hlast
  have hr := canonical_range (hN ▸ hA) (hN ▸ hC) (a := x') (by rw [← hN]; simp)
  have hchain := (List.isChain_append.1 hA.2.2).1
  have hn : Near x' x := by
    have := (List.isChain_append.1 hchain).2.1
    exact (List.isChain_cons_cons.1 this).1
  have hreach := chain_reach x' (x :: l) pre hchain
  have hcl := closure_bounds hA hlast
  have hx11 : h ≤ 11 := hA.2.1 h (by rw [hN]; simp)
  unfold Near at hn
  rw [hpre'] at hreach
  obtain h' | h' | h' : x' = x - 1 ∧ 1 ≤ x ∨ x' = x ∨ x' = x + 1 := by omega
  · obtain ⟨rfl, hx⟩ := h'
    exact h1 (by omega) pre hpre' hA hC
  · subst h'
    exact h2 (by omega) pre hpre' hA hC
  · subst h'
    exact h3 (by omega) (by omega) pre hpre' hA hC

/-! ### The walk -/

/-- Depth-first enumeration of the canonical boxes with last entry `h`. The arguments are the
number `m` of entries still to be chosen, the first entry `x` of the current list `l`, the codes
`y` of `l` and `z` of its reverse, `p = 16 ^ length l`, the remaining certificates `cs` and a
continuation `k`. -/
noncomputable def walk (h m : ℕ) :
    ℕ → List ℕ → ℕ → ℕ → ℕ → List ℕ → (List ℕ → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → ℕ → ℕ → ℕ → List ℕ → (List ℕ → Bool) → Bool)
    (fun x l y z _ cs k =>
      cond (cond (Nat.ble 10 (Nat.add x h)) (cond (Nat.ble (Nat.add x h) 12)
          (cond (below y 24 y) (below y 24 z) false) false) false)
        (List.rec (motive := fun _ => Bool) false
          (fun D cs' _ => cond (leaf l D) (k cs') false) cs)
        (k cs))
    (fun m ih x l y z p cs k =>
      (fun k2 => cond (Nat.ble (Nat.sub 12 h) x)
          (ih (Nat.sub x 1) (Nat.sub x 1 :: l) (Nat.add (Nat.sub x 1) (Nat.mul 16 y))
            (Nat.add z (Nat.mul p (Nat.sub x 1))) (Nat.mul 16 p) cs k2) (k2 cs))
        (fun cs2 =>
          (fun k3 => cond (Nat.ble (Nat.add x h) (Nat.add 12 m))
              (ih x (x :: l) (Nat.add x (Nat.mul 16 y)) (Nat.add z (Nat.mul p x))
                (Nat.mul 16 p) cs2 k3) (k3 cs2))
            (fun cs3 => cond (cond (Nat.ble (Nat.succ x) h)
                (Nat.ble (Nat.add (Nat.succ x) h) (Nat.add 12 m)) false)
              (ih (Nat.succ x) (Nat.succ x :: l) (Nat.add (Nat.succ x) (Nat.mul 16 y))
                (Nat.add z (Nat.mul p (Nat.succ x))) (Nat.mul 16 p) cs3 k) (k cs3)))) m

theorem cond_true_imp {b : Bool} {x y : Bool} (h : cond b x y = true) :
    (b = true ∧ x = true) ∨ (b = false ∧ y = true) := by
  cases b
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, h⟩

/-- The soundness statement for one node. -/
def WalkSound (h m : ℕ) : Prop :=
  ∀ (x : ℕ) (l : List ℕ) (cs : List ℕ) (k : List ℕ → Bool), (x :: l).length + m = 12 →
    (x :: l).getLast? = some h →
    walk h m x (x :: l) (code (x :: l)) (code (x :: l).reverse) (16 ^ (x :: l).length) cs k =
      true → Cov m (x :: l) ∧ ∃ cs', k cs' = true

/-- A recursive call of the walk, with its updated codes. -/
theorem walk_child {h m : ℕ} (ih : WalkSound h m) {x' : ℕ} {l : List ℕ} {cs : List ℕ}
    {k : List ℕ → Bool} (hlen : l.length + (m + 1) = 12) (hl : l.getLast? = some h)
    (hw : walk h m x' (x' :: l) (Nat.add x' (Nat.mul 16 (code l)))
      (Nat.add (code l.reverse) (Nat.mul (16 ^ l.length) x')) (Nat.mul 16 (16 ^ l.length)) cs k =
      true) : Cov m (x' :: l) ∧ ∃ cs', k cs' = true := by
  refine ih x' l cs k (by simp only [List.length_cons]; omega) ?_ ?_
  · match l, hl with
    | a :: t, hl => rwa [List.getLast?_cons_cons]
  · have e1 : code (x' :: l) = Nat.add x' (Nat.mul 16 (code l)) := rfl
    have e2 : code (x' :: l).reverse = Nat.add (code l.reverse) (Nat.mul (16 ^ l.length) x') := by
      rw [List.reverse_cons, code_append, List.length_reverse]
      rfl
    have e3 : 16 ^ (x' :: l).length = Nat.mul 16 (16 ^ l.length) := by
      rw [List.length_cons, pow_succ, Nat.mul_comm]
      rfl
    rw [e1, e2, e3]
    exact hw

/-- **Soundness of the walk.** -/
theorem walk_sound (h : ℕ) : ∀ m : ℕ, WalkSound h m
  | 0 => by
    intro x l cs k hlen hl hw
    have hlen' : (x :: l).length = 12 := by simpa using hlen
    rcases cond_true_imp hw with ⟨-, h2⟩ | ⟨h1, h2⟩
    · match cs, h2 with
      | D :: cs', h2 =>
        rcases cond_true_imp h2 with ⟨h3, h4⟩ | ⟨-, h4⟩
        · refine ⟨fun pre hpre _ _ => ?_, cs', h4⟩
          rw [List.eq_nil_of_length_eq_zero hpre]
          exact bound_of_leaf hlen' h3
        · exact absurd h4 (by simp)
    · refine ⟨fun pre hpre hA hC => ?_, cs, h2⟩
      rw [List.eq_nil_of_length_eq_zero hpre, List.nil_append] at hA hC ⊢
      exfalso
      have hcl := closure_bounds hA hl
      simp only [List.headD_cons] at hcl
      have b1 : Nat.ble 10 (Nat.add x h) = true := Nat.ble_eq_true_of_le hcl.1
      have b2 : Nat.ble (Nat.add x h) 12 = true := Nat.ble_eq_true_of_le hcl.2
      have b3 : below (code (x :: l)) 24 (code (x :: l)) = true :=
        below_of_forall _ _ _ fun i hi => by rw [code_iterate hA]; exact hC.1 i hi
      have b4 : below (code (x :: l)) 24 (code (x :: l).reverse) = true :=
        below_of_forall _ _ _ fun i hi => by
          rw [code_iterate (adm_reverse hA)]; exact hC.2 i hi
      rw [b1, b2, b3, b4] at h1
      exact absurd h1 (by simp)
  | m + 1 => by
    intro x l cs k hlen hl hw
    have ih := walk_sound h m
    have hlen' : (x :: l).length + (m + 1) = 12 := hlen
    -- the last branch
    have H3 : ∀ cs3, cond (cond (Nat.ble (Nat.succ x) h)
        (Nat.ble (Nat.add (Nat.succ x) h) (Nat.add 12 m)) false)
        (walk h m (Nat.succ x) (Nat.succ x :: x :: l)
          (Nat.add (Nat.succ x) (Nat.mul 16 (code (x :: l))))
          (Nat.add (code (x :: l).reverse) (Nat.mul (16 ^ (x :: l).length) (Nat.succ x)))
          (Nat.mul 16 (16 ^ (x :: l).length)) cs3 k) (k cs3) = true →
        (x + 1 ≤ h → x + 1 + h ≤ 12 + m → Cov m ((x + 1) :: x :: l)) ∧
          ∃ cs', k cs' = true := by
      intro cs3 h3
      rcases cond_true_imp h3 with ⟨-, h4⟩ | ⟨h4, h5⟩
      · have := walk_child ih hlen' hl h4
        exact ⟨fun _ _ => this.1, this.2⟩
      · refine ⟨fun c1 c2 => ?_, cs3, h5⟩
        exfalso
        rw [show Nat.ble (Nat.succ x) h = true from Nat.ble_eq_true_of_le c1,
          show Nat.ble (Nat.add (Nat.succ x) h) (Nat.add 12 m) = true from
            Nat.ble_eq_true_of_le c2] at h4
        exact absurd h4 (by simp)
    -- the middle branch
    have H2 : ∀ cs2, cond (Nat.ble (Nat.add x h) (Nat.add 12 m))
        (walk h m x (x :: x :: l) (Nat.add x (Nat.mul 16 (code (x :: l))))
          (Nat.add (code (x :: l).reverse) (Nat.mul (16 ^ (x :: l).length) x))
          (Nat.mul 16 (16 ^ (x :: l).length)) cs2 (fun cs3 => cond (cond (Nat.ble (Nat.succ x) h)
            (Nat.ble (Nat.add (Nat.succ x) h) (Nat.add 12 m)) false)
            (walk h m (Nat.succ x) (Nat.succ x :: x :: l)
              (Nat.add (Nat.succ x) (Nat.mul 16 (code (x :: l))))
              (Nat.add (code (x :: l).reverse) (Nat.mul (16 ^ (x :: l).length) (Nat.succ x)))
              (Nat.mul 16 (16 ^ (x :: l).length)) cs3 k) (k cs3)))
        (cond (cond (Nat.ble (Nat.succ x) h)
            (Nat.ble (Nat.add (Nat.succ x) h) (Nat.add 12 m)) false)
            (walk h m (Nat.succ x) (Nat.succ x :: x :: l)
              (Nat.add (Nat.succ x) (Nat.mul 16 (code (x :: l))))
              (Nat.add (code (x :: l).reverse) (Nat.mul (16 ^ (x :: l).length) (Nat.succ x)))
              (Nat.mul 16 (16 ^ (x :: l).length)) cs2 k) (k cs2)) = true →
        (x + h ≤ 12 + m → Cov m (x :: x :: l)) ∧
        (x + 1 ≤ h → x + 1 + h ≤ 12 + m → Cov m ((x + 1) :: x :: l)) ∧
          ∃ cs', k cs' = true := by
      intro cs2 h2
      rcases cond_true_imp h2 with ⟨-, h3⟩ | ⟨h3, h4⟩
      · obtain ⟨c1, cs3, h4⟩ := walk_child ih hlen' hl h3
        exact ⟨fun _ => c1, H3 cs3 h4⟩
      · refine ⟨fun c1 => ?_, H3 cs2 h4⟩
        exfalso
        rw [show Nat.ble (Nat.add x h) (Nat.add 12 m) = true from
          Nat.ble_eq_true_of_le c1] at h3
        exact absurd h3 (by simp)
    have H1 : (12 - h ≤ x → Cov m ((x - 1) :: x :: l)) ∧
        (x + h ≤ 12 + m → Cov m (x :: x :: l)) ∧
        (x + 1 ≤ h → x + 1 + h ≤ 12 + m → Cov m ((x + 1) :: x :: l)) ∧
          ∃ cs', k cs' = true := by
      rcases cond_true_imp hw with ⟨-, h2⟩ | ⟨h2, h3⟩
      · obtain ⟨c1, cs2, h3⟩ := walk_child ih hlen' hl h2
        exact ⟨fun _ => c1, H2 cs2 h3⟩
      · refine ⟨fun c1 => ?_, H2 cs h3⟩
        exfalso
        rw [show Nat.ble (Nat.sub 12 h) x = true from Nat.ble_eq_true_of_le c1] at h2
        exact absurd h2 (by simp)
    exact ⟨cov_step hl H1.1 H1.2.1 H1.2.2.1, H1.2.2.2⟩

/-! ### The top of the search tree -/

/-- Checks that every canonical box below the node `x :: l` (with last entry `h`) passes through
one of the listed `nodes`, all of which lie `n` steps further down. -/
def front (h : ℕ) (nodes : List (List ℕ)) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, x, l => nodes.contains (x :: l)
  | _ + 1, 0, _, _ => false
  | n + 1, m + 1, x, l =>
    (!Nat.ble (12 - h) x || front h nodes n m (x - 1) (x :: l)) &&
    ((!Nat.ble (x + h) (12 + m) || front h nodes n m x (x :: l)) &&
     (!(Nat.ble (x + 1) h && Nat.ble (x + 1 + h) (12 + m)) ||
        front h nodes n m (x + 1) (x :: l)))

theorem front_sound {h : ℕ} {nodes : List (List ℕ)}
    (H : ∀ l ∈ nodes, Cov (12 - l.length) l) : ∀ (n m x : ℕ) (l : List ℕ),
    (x :: l).length + m = 12 → (x :: l).getLast? = some h → front h nodes n m x l = true →
    Cov m (x :: l)
  | 0, m, x, l, hlen, _, hf => by
    have := H (x :: l) (by simpa [front] using hf)
    rwa [show 12 - (x :: l).length = m by omega] at this
  | _ + 1, 0, _, _, _, _, hf => by simp [front] at hf
  | n + 1, m + 1, x, l, hlen, hl, hf => by
    simp only [front, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hf
    have hl' : ∀ y, (y :: x :: l).getLast? = some h := fun y => by
      rwa [List.getLast?_cons_cons]
    have hlen' : ∀ y, (y :: x :: l).length + m = 12 := fun y => by
      simp only [List.length_cons] at hlen ⊢
      omega
    refine cov_step hl (fun c => ?_) (fun c => ?_) fun c c' => ?_
    · refine front_sound H n m (x - 1) (x :: l) (hlen' _) (hl' _) (hf.1.resolve_left fun h0 => ?_)
      rw [show Nat.ble (12 - h) x = true from Nat.ble_eq_true_of_le c] at h0
      exact absurd h0 (by simp)
    · refine front_sound H n m x (x :: l) (hlen' _) (hl' _) (hf.2.1.resolve_left fun h0 => ?_)
      rw [show Nat.ble (x + h) (12 + m) = true from Nat.ble_eq_true_of_le c] at h0
      exact absurd h0 (by simp)
    · refine front_sound H n m (x + 1) (x :: l) (hlen' _) (hl' _)
        (hf.2.2.resolve_left fun h0 => ?_)
      rw [show Nat.ble (x + 1) h = true from Nat.ble_eq_true_of_le c,
        show Nat.ble (x + 1 + h) (12 + m) = true from Nat.ble_eq_true_of_le c'] at h0
      exact absurd h0 (by simp)

/-- All admissible boxes satisfy the bound, once the six search trees are covered. -/
theorem bound_of_front {nodes : List (List ℕ)} (H : ∀ l ∈ nodes, Cov (12 - l.length) l) (n : ℕ)
    (hf : ∀ h < 12, 6 ≤ h → front h nodes n 11 h [] = true) {l : List ℕ} (hA : Adm l) :
    Bound l := by
  refine bound_of_canonical (fun l hA hC => ?_) l hA
  rcases l.eq_nil_or_concat with rfl | ⟨N, h, rfl⟩
  · simp [Adm] at hA
  · rw [List.concat_eq_append] at hA hC ⊢
    have h1 := canonical_range hA hC (a := h) (by simp)
    have h2 := hA.2.1 h (by simp)
    have hlen : N.length = 11 := by simpa using hA.1
    exact front_sound H n 11 h [] (by simp) (by simp) (hf h (by omega) (by omega)) N hlen hA hC

/-! ### Checking the nodes -/

/-- The check of one node `x :: l` with its certificates `cs`: the walk below the node, whose last
entry is taken from the node itself. -/
noncomputable def checkNode : List ℕ × List ℕ → Bool
  | ([], _) => false
  | (x :: l, cs) =>
    cond (Nat.ble (x :: l).length 12)
      (walk ((x :: l).getLast?.getD 0) (12 - (x :: l).length) x (x :: l) (code (x :: l))
        (code (x :: l).reverse) (16 ^ (x :: l).length) cs (fun _ => true)) false

theorem getLast_some_getD (x : ℕ) (l : List ℕ) :
    (x :: l).getLast? = some ((x :: l).getLast?.getD 0) := by
  cases hg : (x :: l).getLast? with
  | none => simp [List.getLast?_eq_none_iff] at hg
  | some a => simp

theorem checkNode_sound {l : List ℕ} {cs : List ℕ} (hx : l ≠ []) (h : checkNode (l, cs) = true) :
    Cov (12 - l.length) l := by
  cases l with
  | nil => exact absurd rfl hx
  | cons x t =>
    simp only [checkNode] at h
    cases hb : Nat.ble (x :: t).length 12 with
    | false => simp only [hb] at h; exact absurd h (by simp)
    | true =>
      simp only [hb] at h
      have hl : (x :: t).length ≤ 12 := Nat.le_of_ble_eq_true hb
      exact (walk_sound _ (12 - (x :: t).length) x t cs (fun _ => true) (by omega)
        (getLast_some_getD x t) h).1

end TorusCalibration
