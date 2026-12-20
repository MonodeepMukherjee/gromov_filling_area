/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S7
public import Mathlib.Tactic.IntervalCases

/-! Part 1 of slice `(a0, a1) = (8, 6)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u8_6_5 :
    (!st2 8 6 5 || L3 8 6 5) = true := by
  decide +kernel
theorem u8_6_6 :
    (!st2 8 6 6 || L3 8 6 6) = true := by
  decide +kernel
theorem u8_6_7 :
    (!st2 8 6 7 || L3 8 6 7) = true := by
  decide +kernel
theorem u8_6_8 :
    (!st2 8 6 8 || L3 8 6 8) = true := by
  decide +kernel
theorem u8_6_9 :
    (!st2 8 6 9 || L3 8 6 9) = true := by
  decide +kernel

end CertifiedZustSplitN10M05
