/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S7
public import Mathlib.Tactic.IntervalCases

/-! Part 2 of slice `(a0, a1) = (8, 7)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u8_7_10 :
    (!st2 8 7 10 || L3 8 7 10) = true := by
  decide +kernel
theorem u8_7_11 :
    (!st2 8 7 11 || L3 8 7 11) = true := by
  decide +kernel
theorem u8_7_12 :
    (!st2 8 7 12 || L3 8 7 12) = true := by
  decide +kernel
theorem u8_7_13 :
    (!st2 8 7 13 || L3 8 7 13) = true := by
  decide +kernel
theorem u8_7_14 :
    (!st2 8 7 14 || L3 8 7 14) = true := by
  decide +kernel

end CertifiedZustSplitN10M05
