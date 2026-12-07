/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S7_6
public import Mathlib.Tactic.IntervalCases

/-! Slice `(a0, a1) = (7, 7)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u7_7_0 :
    (!st2 7 7 0 || L3 7 7 0) = true := by
  decide +kernel
theorem u7_7_1 :
    (!st2 7 7 1 || L3 7 7 1) = true := by
  decide +kernel
theorem u7_7_2 :
    (!st2 7 7 2 || L3 7 7 2) = true := by
  decide +kernel
theorem u7_7_3 :
    (!st2 7 7 3 || L3 7 7 3) = true := by
  decide +kernel
theorem u7_7_4 :
    (!st2 7 7 4 || L3 7 7 4) = true := by
  decide +kernel
theorem u7_7_5 :
    (!st2 7 7 5 || L3 7 7 5) = true := by
  decide +kernel
theorem u7_7_6 :
    (!st2 7 7 6 || L3 7 7 6) = true := by
  decide +kernel
theorem u7_7_7 :
    (!st2 7 7 7 || L3 7 7 7) = true := by
  decide +kernel
theorem u7_7_8 :
    (!st2 7 7 8 || L3 7 7 8) = true := by
  decide +kernel
theorem u7_7_9 :
    (!st2 7 7 9 || L3 7 7 9) = true := by
  decide +kernel
theorem u7_7_10 :
    (!st2 7 7 10 || L3 7 7 10) = true := by
  decide +kernel
theorem u7_7_11 :
    (!st2 7 7 11 || L3 7 7 11) = true := by
  decide +kernel
theorem u7_7_12 :
    (!st2 7 7 12 || L3 7 7 12) = true := by
  decide +kernel
theorem u7_7_13 :
    (!st2 7 7 13 || L3 7 7 13) = true := by
  decide +kernel
theorem u7_7_14 :
    (!st2 7 7 14 || L3 7 7 14) = true := by
  decide +kernel
theorem u7_7_15 :
    (!st2 7 7 15 || L3 7 7 15) = true := by
  decide +kernel
theorem u7_7_16 :
    (!st2 7 7 16 || L3 7 7 16) = true := by
  decide +kernel
theorem u7_7_17 :
    (!st2 7 7 17 || L3 7 7 17) = true := by
  decide +kernel
theorem u7_7_18 :
    (!st2 7 7 18 || L3 7 7 18) = true := by
  decide +kernel
theorem u7_7_19 :
    (!st2 7 7 19 || L3 7 7 19) = true := by
  decide +kernel
theorem v7_7 : L2 7 7 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u7_7_0, u7_7_1, u7_7_2, u7_7_3, u7_7_4, u7_7_5, u7_7_6, u7_7_7, u7_7_8, u7_7_9,
      u7_7_10, u7_7_11, u7_7_12, u7_7_13, u7_7_14, u7_7_15, u7_7_16, u7_7_17, u7_7_18,
      u7_7_19]

end CertifiedZustSplitN10M05
