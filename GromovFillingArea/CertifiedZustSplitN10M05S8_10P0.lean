/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S7
public import Mathlib.Tactic.IntervalCases

/-! Part 0 of slice `(a0, a1) = (8, 10)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u8_10_0 :
    (!st2 8 10 0 || L3 8 10 0) = true := by
  decide +kernel
theorem u8_10_1 :
    (!st2 8 10 1 || L3 8 10 1) = true := by
  decide +kernel
theorem u8_10_2 :
    (!st2 8 10 2 || L3 8 10 2) = true := by
  decide +kernel
theorem u8_10_3 :
    (!st2 8 10 3 || L3 8 10 3) = true := by
  decide +kernel
theorem u8_10_4 :
    (!st2 8 10 4 || L3 8 10 4) = true := by
  decide +kernel

end CertifiedZustSplitN10M05
