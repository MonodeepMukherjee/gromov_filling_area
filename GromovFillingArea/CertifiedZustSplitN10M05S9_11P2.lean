/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S7
public import Mathlib.Tactic.IntervalCases

/-! Part 2 of slice `(a0, a1) = (9, 11)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u9_11_10 :
    (!st2 9 11 10 || L3 9 11 10) = true := by
  decide +kernel
theorem u9_11_11 :
    (!st2 9 11 11 || L3 9 11 11) = true := by
  decide +kernel
theorem u9_11_12 :
    (!st2 9 11 12 || L3 9 11 12) = true := by
  decide +kernel
theorem u9_11_13 :
    (!st2 9 11 13 || L3 9 11 13) = true := by
  decide +kernel
theorem u9_11_14 :
    (!st2 9 11 14 || L3 9 11 14) = true := by
  decide +kernel

end CertifiedZustSplitN10M05
