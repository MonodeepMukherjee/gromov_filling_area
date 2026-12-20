/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S7
public import Mathlib.Tactic.IntervalCases

/-! Part 1 of slice `(a0, a1) = (9, 9)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u9_9_5 :
    (!st2 9 9 5 || L3 9 9 5) = true := by
  decide +kernel
theorem u9_9_6 :
    (!st2 9 9 6 || L3 9 9 6) = true := by
  decide +kernel
theorem u9_9_7 :
    (!st2 9 9 7 || L3 9 9 7) = true := by
  decide +kernel
theorem u9_9_8 :
    (!st2 9 9 8 || L3 9 9 8) = true := by
  decide +kernel
theorem u9_9_9 :
    (!st2 9 9 9 || L3 9 9 9) = true := by
  decide +kernel

end CertifiedZustSplitN10M05
