/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S7
public import GromovFillingArea.CertifiedZustSplitN10M05S8_6
public import GromovFillingArea.CertifiedZustSplitN10M05S8_7
public import GromovFillingArea.CertifiedZustSplitN10M05S8_8
public import GromovFillingArea.CertifiedZustSplitN10M05S8_9
public import GromovFillingArea.CertifiedZustSplitN10M05S8_10
public import Mathlib.Tactic.IntervalCases

/-! Slice `a0 = 8` of the kernel box enumeration of `CertifiedZustSplitN10M05`: one kernel
`decide` per surviving `(a0, a1, a2)`, checked sequentially (`Elab.async`
off) so that only one kernel evaluation is live at a time. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem t8_0 : (!st1 8 0 || L2 8 0) = true := by
  decide +kernel
theorem t8_1 : (!st1 8 1 || L2 8 1) = true := by
  decide +kernel
theorem t8_2 : (!st1 8 2 || L2 8 2) = true := by
  decide +kernel
theorem t8_3 : (!st1 8 3 || L2 8 3) = true := by
  decide +kernel
theorem t8_4 : (!st1 8 4 || L2 8 4) = true := by
  decide +kernel
theorem t8_5 : (!st1 8 5 || L2 8 5) = true := by
  decide +kernel
theorem t8_6 : (!st1 8 6 || L2 8 6) = true := by
  rw [v8_6, Bool.or_true]
theorem t8_7 : (!st1 8 7 || L2 8 7) = true := by
  rw [v8_7, Bool.or_true]
theorem t8_8 : (!st1 8 8 || L2 8 8) = true := by
  rw [v8_8, Bool.or_true]
theorem t8_9 : (!st1 8 9 || L2 8 9) = true := by
  rw [v8_9, Bool.or_true]
theorem t8_10 : (!st1 8 10 || L2 8 10) = true := by
  rw [v8_10, Bool.or_true]
theorem t8_11 : (!st1 8 11 || L2 8 11) = true := by
  decide +kernel
theorem t8_12 : (!st1 8 12 || L2 8 12) = true := by
  decide +kernel
theorem t8_13 : (!st1 8 13 || L2 8 13) = true := by
  decide +kernel
theorem t8_14 : (!st1 8 14 || L2 8 14) = true := by
  decide +kernel
theorem t8_15 : (!st1 8 15 || L2 8 15) = true := by
  decide +kernel
theorem t8_16 : (!st1 8 16 || L2 8 16) = true := by
  decide +kernel
theorem t8_17 : (!st1 8 17 || L2 8 17) = true := by
  decide +kernel
theorem t8_18 : (!st1 8 18 || L2 8 18) = true := by
  decide +kernel
theorem t8_19 : (!st1 8 19 || L2 8 19) = true := by
  decide +kernel

theorem c8 : L1 8 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [t8_0, t8_1, t8_2, t8_3, t8_4, t8_5, t8_6, t8_7, t8_8, t8_9, t8_10, t8_11, t8_12,
      t8_13, t8_14, t8_15, t8_16, t8_17, t8_18, t8_19]

end CertifiedZustSplitN10M05
