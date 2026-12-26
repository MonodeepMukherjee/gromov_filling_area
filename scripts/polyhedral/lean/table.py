"""Write PetrieTable.lean or Petrie21Table.lean: the weights of a certificate as a packed table."""
import argparse
from pathlib import Path

import numpy as np
from packed import KERNELS

ROOT = Path(__file__).resolve().parents[3]
HEAD = """/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

"""


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=ROOT / "GromovFillingArea")
    ap.add_argument("--n", type=int, choices=KERNELS, default=19)
    a = ap.parse_args()
    out, p = a.out, KERNELS[a.n]
    z = np.load(ROOT / "results/polyhedral" / p.file)
    t = p.pack_table(z["weights"].astype(object))
    digits = []
    while t:
        digits.append("0x%080x" % (t & ((1 << 320) - 1)))
        t >>= 320
    body = ",\n    ".join(digits)
    text = HEAD + f"""public import Mathlib.Basic.Real.Basic

/-!
# The weight table of the Petrie-cube calibration

The calibration of `GromovFillingArea.{p.prefix}Bound` uses {p.N} boundary distance functions. Its
weights `W_k(a, b)`, `1 ≤ k ≤ {p.N - 1}`, depend on two cells `a, b ∈ {{0, …, {p.B - 1}}}` and are integers in
units of `2⁻²⁰`. The kernel checks the two symmetries `W_k(a, b) = W_k(b, a)` and
`W_{{{p.N}-k}}(b, {p.B - 1} - a) = W_k(a, b)`.
-/

@[expose] public section

namespace {p.prefix}Calibration

/-- Base `2 ^ 320` digits of the packed weight table. -/
def tableDigits : List ℕ := [
    {body}]

/-- The packed weight table: `W_k(a, b) + 2¹⁹` occupies the 20 bits from
`20 ({p.B} ({p.N - 1} a + k - 1) + b)`. -/
def table : ℕ := tableDigits.foldr (fun a b => Nat.add a (Nat.mul (Nat.pow 2 320) b)) 0

/-- Table lookup: `W_k(a, b) + 2¹⁹`. -/
noncomputable def wt (k a b : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (Nat.shiftRight table (Nat.mul {20 * p.B * (p.N - 1)} a))
    (Nat.mul 20 (Nat.add (Nat.mul {p.B} (Nat.sub k 1)) b))) 1048576

/-- The integer weight `W_k(a, b)`. -/
noncomputable def wz (k a b : ℕ) : ℤ := (wt k a b : ℤ) - 524288

/-- The integer weight `W_k(a, b)` as a real number. -/
noncomputable def W (k a b : ℕ) : ℝ := (wz k a b : ℝ)

theorem wt_lt (k a b : ℕ) : wt k a b < 1048576 := Nat.mod_lt _ (by norm_num)

theorem wt_symm : ∀ k < {p.N}, ∀ a < {p.B}, ∀ b < {p.B}, wt k a b = wt k b a := by decide +kernel

theorem wt_rot : ∀ k < {p.N}, k ≠ 0 → ∀ a < {p.B}, ∀ b < {p.B}, wt ({p.N} - k) b ({p.B - 1} - a) = wt k a b := by
  decide +kernel

end {p.prefix}Calibration
"""
    (out / f"{p.prefix}Table.lean").write_text(text)
    print(len(digits), "digits, longest line", max(map(len, text.split("\n"))))


if __name__ == "__main__":
    main()
