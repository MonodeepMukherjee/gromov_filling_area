/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN4M05S1
public import Mathlib.Tactic.IntervalCases

/-! Slice `a0 = 2` of the kernel box enumeration of `CertifiedZustSplitN4M05`: one kernel
`decide` per surviving `(a0, a1, a2)`, checked sequentially (`Elab.async`
off) so that only one kernel evaluation is live at a time. -/

@[expose] public section

namespace CertifiedZustSplitN4M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u2_0_0 :
    (!st2 2 0 0 || L3 2 0 0) = true := by
  decide +kernel
theorem u2_0_1 :
    (!st2 2 0 1 || L3 2 0 1) = true := by
  decide +kernel
theorem u2_0_2 :
    (!st2 2 0 2 || L3 2 0 2) = true := by
  decide +kernel
theorem u2_0_3 :
    (!st2 2 0 3 || L3 2 0 3) = true := by
  decide +kernel
theorem u2_0_4 :
    (!st2 2 0 4 || L3 2 0 4) = true := by
  decide +kernel
theorem u2_0_5 :
    (!st2 2 0 5 || L3 2 0 5) = true := by
  decide +kernel
theorem u2_0_6 :
    (!st2 2 0 6 || L3 2 0 6) = true := by
  decide +kernel
theorem u2_0_7 :
    (!st2 2 0 7 || L3 2 0 7) = true := by
  decide +kernel
theorem v2_0 : L2 2 0 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u2_0_0, u2_0_1, u2_0_2, u2_0_3, u2_0_4, u2_0_5, u2_0_6, u2_0_7]
theorem t2_0 : (!st1 2 0 || L2 2 0) = true := by
  rw [v2_0, Bool.or_true]
theorem u2_1_0 :
    (!st2 2 1 0 || L3 2 1 0) = true := by
  decide +kernel
theorem u2_1_1 :
    (!st2 2 1 1 || L3 2 1 1) = true := by
  decide +kernel
theorem u2_1_2 :
    (!st2 2 1 2 || L3 2 1 2) = true := by
  decide +kernel
theorem u2_1_3 :
    (!st2 2 1 3 || L3 2 1 3) = true := by
  decide +kernel
theorem u2_1_4 :
    (!st2 2 1 4 || L3 2 1 4) = true := by
  decide +kernel
theorem u2_1_5 :
    (!st2 2 1 5 || L3 2 1 5) = true := by
  decide +kernel
theorem u2_1_6 :
    (!st2 2 1 6 || L3 2 1 6) = true := by
  decide +kernel
theorem u2_1_7 :
    (!st2 2 1 7 || L3 2 1 7) = true := by
  decide +kernel
theorem v2_1 : L2 2 1 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u2_1_0, u2_1_1, u2_1_2, u2_1_3, u2_1_4, u2_1_5, u2_1_6, u2_1_7]
theorem t2_1 : (!st1 2 1 || L2 2 1) = true := by
  rw [v2_1, Bool.or_true]
theorem u2_2_0 :
    (!st2 2 2 0 || L3 2 2 0) = true := by
  decide +kernel
theorem u2_2_1 :
    (!st2 2 2 1 || L3 2 2 1) = true := by
  decide +kernel
theorem u2_2_2 :
    (!st2 2 2 2 || L3 2 2 2) = true := by
  decide +kernel
theorem u2_2_3 :
    (!st2 2 2 3 || L3 2 2 3) = true := by
  decide +kernel
theorem u2_2_4 :
    (!st2 2 2 4 || L3 2 2 4) = true := by
  decide +kernel
theorem u2_2_5 :
    (!st2 2 2 5 || L3 2 2 5) = true := by
  decide +kernel
theorem u2_2_6 :
    (!st2 2 2 6 || L3 2 2 6) = true := by
  decide +kernel
theorem u2_2_7 :
    (!st2 2 2 7 || L3 2 2 7) = true := by
  decide +kernel
theorem v2_2 : L2 2 2 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u2_2_0, u2_2_1, u2_2_2, u2_2_3, u2_2_4, u2_2_5, u2_2_6, u2_2_7]
theorem t2_2 : (!st1 2 2 || L2 2 2) = true := by
  rw [v2_2, Bool.or_true]
theorem u2_3_0 :
    (!st2 2 3 0 || L3 2 3 0) = true := by
  decide +kernel
theorem u2_3_1 :
    (!st2 2 3 1 || L3 2 3 1) = true := by
  decide +kernel
theorem u2_3_2 :
    (!st2 2 3 2 || L3 2 3 2) = true := by
  decide +kernel
theorem u2_3_3 :
    (!st2 2 3 3 || L3 2 3 3) = true := by
  decide +kernel
theorem u2_3_4 :
    (!st2 2 3 4 || L3 2 3 4) = true := by
  decide +kernel
theorem u2_3_5 :
    (!st2 2 3 5 || L3 2 3 5) = true := by
  decide +kernel
theorem u2_3_6 :
    (!st2 2 3 6 || L3 2 3 6) = true := by
  decide +kernel
theorem u2_3_7 :
    (!st2 2 3 7 || L3 2 3 7) = true := by
  decide +kernel
theorem v2_3 : L2 2 3 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u2_3_0, u2_3_1, u2_3_2, u2_3_3, u2_3_4, u2_3_5, u2_3_6, u2_3_7]
theorem t2_3 : (!st1 2 3 || L2 2 3) = true := by
  rw [v2_3, Bool.or_true]
theorem u2_4_0 :
    (!st2 2 4 0 || L3 2 4 0) = true := by
  decide +kernel
theorem u2_4_1 :
    (!st2 2 4 1 || L3 2 4 1) = true := by
  decide +kernel
theorem u2_4_2 :
    (!st2 2 4 2 || L3 2 4 2) = true := by
  decide +kernel
theorem u2_4_3 :
    (!st2 2 4 3 || L3 2 4 3) = true := by
  decide +kernel
theorem u2_4_4 :
    (!st2 2 4 4 || L3 2 4 4) = true := by
  decide +kernel
theorem u2_4_5 :
    (!st2 2 4 5 || L3 2 4 5) = true := by
  decide +kernel
theorem u2_4_6 :
    (!st2 2 4 6 || L3 2 4 6) = true := by
  decide +kernel
theorem u2_4_7 :
    (!st2 2 4 7 || L3 2 4 7) = true := by
  decide +kernel
theorem v2_4 : L2 2 4 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u2_4_0, u2_4_1, u2_4_2, u2_4_3, u2_4_4, u2_4_5, u2_4_6, u2_4_7]
theorem t2_4 : (!st1 2 4 || L2 2 4) = true := by
  rw [v2_4, Bool.or_true]
theorem t2_5 : (!st1 2 5 || L2 2 5) = true := by
  decide +kernel
theorem t2_6 : (!st1 2 6 || L2 2 6) = true := by
  decide +kernel
theorem t2_7 : (!st1 2 7 || L2 2 7) = true := by
  decide +kernel

theorem c2 : L1 2 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [t2_0, t2_1, t2_2, t2_3, t2_4, t2_5, t2_6, t2_7]

end CertifiedZustSplitN4M05
