/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S9_9
public import Mathlib.Tactic.IntervalCases

/-! Slice `(a0, a1) = (9, 10)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u9_10_0 :
    (!st2 9 10 0 || L3 9 10 0) = true := by
  decide +kernel
theorem u9_10_1 :
    (!st2 9 10 1 || L3 9 10 1) = true := by
  decide +kernel
theorem u9_10_2 :
    (!st2 9 10 2 || L3 9 10 2) = true := by
  decide +kernel
theorem u9_10_3 :
    (!st2 9 10 3 || L3 9 10 3) = true := by
  decide +kernel
theorem u9_10_4 :
    (!st2 9 10 4 || L3 9 10 4) = true := by
  decide +kernel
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
theorem u9_10_10 :
    (!st2 9 10 10 || L3 9 10 10) = true := by
  decide +kernel
theorem u9_10_11 :
    (!st2 9 10 11 || L3 9 10 11) = true := by
  decide +kernel
theorem u9_10_12 :
    (!st2 9 10 12 || L3 9 10 12) = true := by
  decide +kernel
theorem u9_10_13 :
    (!st2 9 10 13 || L3 9 10 13) = true := by
  decide +kernel
theorem u9_10_14 :
    (!st2 9 10 14 || L3 9 10 14) = true := by
  decide +kernel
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
theorem v9_10 : L2 9 10 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u9_10_0, u9_10_1, u9_10_2, u9_10_3, u9_10_4, u9_10_5, u9_10_6, u9_10_7, u9_10_8,
      u9_10_9, u9_10_10, u9_10_11, u9_10_12, u9_10_13, u9_10_14, u9_10_15, u9_10_16, u9_10_17,
      u9_10_18, u9_10_19]

end CertifiedZustSplitN10M05
