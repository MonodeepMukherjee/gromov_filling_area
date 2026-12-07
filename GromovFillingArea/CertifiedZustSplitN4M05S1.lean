/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN4M05S0
public import Mathlib.Tactic.IntervalCases

/-! Slice `a0 = 1` of the kernel box enumeration of `CertifiedZustSplitN4M05`: one kernel
`decide` per surviving `(a0, a1, a2)`, checked sequentially (`Elab.async`
off) so that only one kernel evaluation is live at a time. -/

@[expose] public section

namespace CertifiedZustSplitN4M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem u1_0_0 :
    (!st2 1 0 0 || L3 1 0 0) = true := by
  decide +kernel
theorem u1_0_1 :
    (!st2 1 0 1 || L3 1 0 1) = true := by
  decide +kernel
theorem u1_0_2 :
    (!st2 1 0 2 || L3 1 0 2) = true := by
  decide +kernel
theorem u1_0_3 :
    (!st2 1 0 3 || L3 1 0 3) = true := by
  decide +kernel
theorem u1_0_4 :
    (!st2 1 0 4 || L3 1 0 4) = true := by
  decide +kernel
theorem u1_0_5 :
    (!st2 1 0 5 || L3 1 0 5) = true := by
  decide +kernel
theorem u1_0_6 :
    (!st2 1 0 6 || L3 1 0 6) = true := by
  decide +kernel
theorem u1_0_7 :
    (!st2 1 0 7 || L3 1 0 7) = true := by
  decide +kernel
theorem v1_0 : L2 1 0 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u1_0_0, u1_0_1, u1_0_2, u1_0_3, u1_0_4, u1_0_5, u1_0_6, u1_0_7]
theorem t1_0 : (!st1 1 0 || L2 1 0) = true := by
  rw [v1_0, Bool.or_true]
theorem u1_1_0 :
    (!st2 1 1 0 || L3 1 1 0) = true := by
  decide +kernel
theorem u1_1_1 :
    (!st2 1 1 1 || L3 1 1 1) = true := by
  decide +kernel
theorem u1_1_2 :
    (!st2 1 1 2 || L3 1 1 2) = true := by
  decide +kernel
theorem u1_1_3 :
    (!st2 1 1 3 || L3 1 1 3) = true := by
  decide +kernel
theorem u1_1_4 :
    (!st2 1 1 4 || L3 1 1 4) = true := by
  decide +kernel
theorem u1_1_5 :
    (!st2 1 1 5 || L3 1 1 5) = true := by
  decide +kernel
theorem u1_1_6 :
    (!st2 1 1 6 || L3 1 1 6) = true := by
  decide +kernel
theorem u1_1_7 :
    (!st2 1 1 7 || L3 1 1 7) = true := by
  decide +kernel
theorem v1_1 : L2 1 1 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u1_1_0, u1_1_1, u1_1_2, u1_1_3, u1_1_4, u1_1_5, u1_1_6, u1_1_7]
theorem t1_1 : (!st1 1 1 || L2 1 1) = true := by
  rw [v1_1, Bool.or_true]
theorem u1_2_0 :
    (!st2 1 2 0 || L3 1 2 0) = true := by
  decide +kernel
theorem u1_2_1 :
    (!st2 1 2 1 || L3 1 2 1) = true := by
  decide +kernel
theorem u1_2_2 :
    (!st2 1 2 2 || L3 1 2 2) = true := by
  decide +kernel
theorem u1_2_3 :
    (!st2 1 2 3 || L3 1 2 3) = true := by
  decide +kernel
theorem u1_2_4 :
    (!st2 1 2 4 || L3 1 2 4) = true := by
  decide +kernel
theorem u1_2_5 :
    (!st2 1 2 5 || L3 1 2 5) = true := by
  decide +kernel
theorem u1_2_6 :
    (!st2 1 2 6 || L3 1 2 6) = true := by
  decide +kernel
theorem u1_2_7 :
    (!st2 1 2 7 || L3 1 2 7) = true := by
  decide +kernel
theorem v1_2 : L2 1 2 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u1_2_0, u1_2_1, u1_2_2, u1_2_3, u1_2_4, u1_2_5, u1_2_6, u1_2_7]
theorem t1_2 : (!st1 1 2 || L2 1 2) = true := by
  rw [v1_2, Bool.or_true]
theorem u1_3_0 :
    (!st2 1 3 0 || L3 1 3 0) = true := by
  decide +kernel
theorem u1_3_1 :
    (!st2 1 3 1 || L3 1 3 1) = true := by
  decide +kernel
theorem u1_3_2 :
    (!st2 1 3 2 || L3 1 3 2) = true := by
  decide +kernel
theorem u1_3_3 :
    (!st2 1 3 3 || L3 1 3 3) = true := by
  decide +kernel
theorem u1_3_4 :
    (!st2 1 3 4 || L3 1 3 4) = true := by
  decide +kernel
theorem u1_3_5 :
    (!st2 1 3 5 || L3 1 3 5) = true := by
  decide +kernel
theorem u1_3_6 :
    (!st2 1 3 6 || L3 1 3 6) = true := by
  decide +kernel
theorem u1_3_7 :
    (!st2 1 3 7 || L3 1 3 7) = true := by
  decide +kernel
theorem v1_3 : L2 1 3 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u1_3_0, u1_3_1, u1_3_2, u1_3_3, u1_3_4, u1_3_5, u1_3_6, u1_3_7]
theorem t1_3 : (!st1 1 3 || L2 1 3) = true := by
  rw [v1_3, Bool.or_true]
theorem t1_4 : (!st1 1 4 || L2 1 4) = true := by
  decide +kernel
theorem t1_5 : (!st1 1 5 || L2 1 5) = true := by
  decide +kernel
theorem t1_6 : (!st1 1 6 || L2 1 6) = true := by
  decide +kernel
theorem t1_7 : (!st1 1 7 || L2 1 7) = true := by
  decide +kernel

theorem c1 : L1 1 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [t1_0, t1_1, t1_2, t1_3, t1_4, t1_5, t1_6, t1_7]

end CertifiedZustSplitN4M05
