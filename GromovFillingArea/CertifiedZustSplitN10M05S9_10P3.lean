/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S7
public import Mathlib.Tactic.IntervalCases

/-! Part 3 of slice `(a0, a1) = (9, 10)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u9_10_15 :
    (!st2 9 10 15 || L3 9 10 15) = true := by
  decide +kernel
theorem u9_10_16 :
    (!st2 9 10 16 || L3 9 10 16) = true := by
  decide +kernel
theorem u9_10_17 :
    (!st2 9 10 17 || L3 9 10 17) = true := by
  decide +kernel
theorem u9_10_18 :
    (!st2 9 10 18 || L3 9 10 18) = true := by
  decide +kernel
theorem u9_10_19 :
    (!st2 9 10 19 || L3 9 10 19) = true := by
  decide +kernel

end CertifiedZustSplitN10M05
