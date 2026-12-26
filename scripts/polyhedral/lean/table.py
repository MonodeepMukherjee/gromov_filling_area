"""Write GromovFillingArea/PetrieTable.lean: the weights of cube_n19_b7.npz as a packed table."""
import argparse
from pathlib import Path

import numpy as np
from packed import pack_table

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
    out = ap.parse_args().out
    z = np.load(ROOT / "results/polyhedral/cube_n19_b7.npz")
    t = pack_table(z["weights"].astype(object))
    digits = []
    while t:
        digits.append("0x%080x" % (t & ((1 << 320) - 1)))
        t >>= 320
    body = ",\n    ".join(digits)
    text = HEAD + f"""public import Mathlib.Basic.Real.Basic

/-!
# The weight table of the Petrie-cube calibration

The calibration of `GromovFillingArea.PetrieBound` uses 19 boundary distance functions. Its
weights `W_k(a, b)`, `1 ≤ k ≤ 18`, depend on two cells `a, b ∈ {{0, …, 14}}` and are integers in
units of `2⁻²⁰`. The kernel checks the two symmetries `W_k(a, b) = W_k(b, a)` and
`W_{{19-k}}(b, 14 - a) = W_k(a, b)`.
-/

@[expose] public section

namespace PetrieCalibration

/-- Base `2 ^ 320` digits of the packed weight table. -/
def tableDigits : List ℕ := [
    {body}]

/-- The packed weight table: `W_k(a, b) + 2¹⁹` occupies the 20 bits from
`20 (15 (18 a + k - 1) + b)`. -/
def table : ℕ := tableDigits.foldr (fun a b => Nat.add a (Nat.mul (Nat.pow 2 320) b)) 0

/-- Table lookup: `W_k(a, b) + 2¹⁹`. -/
noncomputable def wt (k a b : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (Nat.shiftRight table (Nat.mul 5400 a))
    (Nat.mul 20 (Nat.add (Nat.mul 15 (Nat.sub k 1)) b))) 1048576

/-- The integer weight `W_k(a, b)`. -/
noncomputable def wz (k a b : ℕ) : ℤ := (wt k a b : ℤ) - 524288

/-- The integer weight `W_k(a, b)` as a real number. -/
noncomputable def W (k a b : ℕ) : ℝ := (wz k a b : ℝ)

theorem wt_lt (k a b : ℕ) : wt k a b < 1048576 := Nat.mod_lt _ (by norm_num)

theorem wt_symm : ∀ k < 19, ∀ a < 15, ∀ b < 15, wt k a b = wt k b a := by decide +kernel

theorem wt_rot : ∀ k < 19, k ≠ 0 → ∀ a < 15, ∀ b < 15, wt (19 - k) b (14 - a) = wt k a b := by
  decide +kernel

end PetrieCalibration
"""
    (out / "PetrieTable.lean").write_text(text)
    print(len(digits), "digits, longest line", max(map(len, text.split("\n"))))


if __name__ == "__main__":
    main()
