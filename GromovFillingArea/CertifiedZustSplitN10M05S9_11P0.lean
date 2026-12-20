/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S7
public import Mathlib.Tactic.IntervalCases

/-! Part 0 of slice `(a0, a1) = (9, 11)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u9_11_0 :
    (!st2 9 11 0 || L3 9 11 0) = true := by
  decide +kernel
theorem u9_11_1 :
    (!st2 9 11 1 || L3 9 11 1) = true := by
  decide +kernel
theorem u9_11_2 :
    (!st2 9 11 2 || L3 9 11 2) = true := by
  decide +kernel
theorem u9_11_3 :
    (!st2 9 11 3 || L3 9 11 3) = true := by
  decide +kernel
theorem u9_11_4 :
    (!st2 9 11 4 || L3 9 11 4) = true := by
  decide +kernel

end CertifiedZustSplitN10M05
