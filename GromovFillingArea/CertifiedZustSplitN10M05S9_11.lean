/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S9_10
public import Mathlib.Tactic.IntervalCases

/-! Slice `(a0, a1) = (9, 11)` of the kernel box enumeration of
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
theorem u9_11_5 :
    (!st2 9 11 5 || L3 9 11 5) = true := by
  decide +kernel
theorem u9_11_6 :
    (!st2 9 11 6 || L3 9 11 6) = true := by
  decide +kernel
theorem u9_11_7 :
    (!st2 9 11 7 || L3 9 11 7) = true := by
  decide +kernel
theorem u9_11_8 :
    (!st2 9 11 8 || L3 9 11 8) = true := by
  decide +kernel
theorem u9_11_9 :
    (!st2 9 11 9 || L3 9 11 9) = true := by
  decide +kernel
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
theorem u9_11_15 :
    (!st2 9 11 15 || L3 9 11 15) = true := by
  decide +kernel
theorem u9_11_16 :
    (!st2 9 11 16 || L3 9 11 16) = true := by
  decide +kernel
theorem u9_11_17 :
    (!st2 9 11 17 || L3 9 11 17) = true := by
  decide +kernel
theorem u9_11_18 :
    (!st2 9 11 18 || L3 9 11 18) = true := by
  decide +kernel
theorem u9_11_19 :
    (!st2 9 11 19 || L3 9 11 19) = true := by
  decide +kernel
theorem v9_11 : L2 9 11 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u9_11_0, u9_11_1, u9_11_2, u9_11_3, u9_11_4, u9_11_5, u9_11_6, u9_11_7, u9_11_8,
      u9_11_9, u9_11_10, u9_11_11, u9_11_12, u9_11_13, u9_11_14, u9_11_15, u9_11_16, u9_11_17,
      u9_11_18, u9_11_19]

end CertifiedZustSplitN10M05
