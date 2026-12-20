/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S7
public import Mathlib.Tactic.IntervalCases

/-! Part 1 of slice `(a0, a1) = (9, 10)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u9_10_5 :
    (!st2 9 10 5 || L3 9 10 5) = true := by
  decide +kernel
theorem u9_10_6 :
    (!st2 9 10 6 || L3 9 10 6) = true := by
  decide +kernel
theorem u9_10_7 :
    (!st2 9 10 7 || L3 9 10 7) = true := by
  decide +kernel
theorem u9_10_8 :
    (!st2 9 10 8 || L3 9 10 8) = true := by
  decide +kernel
theorem u9_10_9 :
    (!st2 9 10 9 || L3 9 10 9) = true := by
  decide +kernel

end CertifiedZustSplitN10M05
