/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN4M05S2
public import Mathlib.Tactic.IntervalCases

/-! Slice `a0 = 3` of the kernel box enumeration of `CertifiedZustSplitN4M05`: one kernel
`decide` per surviving `(a0, a1, a2)`, checked sequentially (`Elab.async`
off) so that only one kernel evaluation is live at a time. -/

@[expose] public section

namespace CertifiedZustSplitN4M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem t3_0 : (!st1 3 0 || L2 3 0) = true := by
  decide +kernel
theorem u3_1_0 :
    (!st2 3 1 0 || L3 3 1 0) = true := by
  decide +kernel
theorem u3_1_1 :
    (!st2 3 1 1 || L3 3 1 1) = true := by
  decide +kernel
theorem u3_1_2 :
    (!st2 3 1 2 || L3 3 1 2) = true := by
  decide +kernel
theorem u3_1_3 :
    (!st2 3 1 3 || L3 3 1 3) = true := by
  decide +kernel
theorem u3_1_4 :
    (!st2 3 1 4 || L3 3 1 4) = true := by
  decide +kernel
theorem u3_1_5 :
    (!st2 3 1 5 || L3 3 1 5) = true := by
  decide +kernel
theorem u3_1_6 :
    (!st2 3 1 6 || L3 3 1 6) = true := by
  decide +kernel
theorem u3_1_7 :
    (!st2 3 1 7 || L3 3 1 7) = true := by
  decide +kernel
theorem v3_1 : L2 3 1 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u3_1_0, u3_1_1, u3_1_2, u3_1_3, u3_1_4, u3_1_5, u3_1_6, u3_1_7]
theorem t3_1 : (!st1 3 1 || L2 3 1) = true := by
  rw [v3_1, Bool.or_true]
theorem u3_2_0 :
    (!st2 3 2 0 || L3 3 2 0) = true := by
  decide +kernel
theorem u3_2_1 :
    (!st2 3 2 1 || L3 3 2 1) = true := by
  decide +kernel
theorem u3_2_2 :
    (!st2 3 2 2 || L3 3 2 2) = true := by
  decide +kernel
theorem u3_2_3 :
    (!st2 3 2 3 || L3 3 2 3) = true := by
  decide +kernel
theorem u3_2_4 :
    (!st2 3 2 4 || L3 3 2 4) = true := by
  decide +kernel
theorem u3_2_5 :
    (!st2 3 2 5 || L3 3 2 5) = true := by
  decide +kernel
theorem u3_2_6 :
    (!st2 3 2 6 || L3 3 2 6) = true := by
  decide +kernel
theorem u3_2_7 :
    (!st2 3 2 7 || L3 3 2 7) = true := by
  decide +kernel
theorem v3_2 : L2 3 2 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u3_2_0, u3_2_1, u3_2_2, u3_2_3, u3_2_4, u3_2_5, u3_2_6, u3_2_7]
theorem t3_2 : (!st1 3 2 || L2 3 2) = true := by
  rw [v3_2, Bool.or_true]
theorem u3_3_0 :
    (!st2 3 3 0 || L3 3 3 0) = true := by
  decide +kernel
theorem u3_3_1 :
    (!st2 3 3 1 || L3 3 3 1) = true := by
  decide +kernel
theorem u3_3_2 :
    (!st2 3 3 2 || L3 3 3 2) = true := by
  decide +kernel
theorem u3_3_3 :
    (!st2 3 3 3 || L3 3 3 3) = true := by
  decide +kernel
theorem u3_3_4 :
    (!st2 3 3 4 || L3 3 3 4) = true := by
  decide +kernel
theorem u3_3_5 :
    (!st2 3 3 5 || L3 3 3 5) = true := by
  decide +kernel
theorem u3_3_6 :
    (!st2 3 3 6 || L3 3 3 6) = true := by
  decide +kernel
theorem u3_3_7 :
    (!st2 3 3 7 || L3 3 3 7) = true := by
  decide +kernel
theorem v3_3 : L2 3 3 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u3_3_0, u3_3_1, u3_3_2, u3_3_3, u3_3_4, u3_3_5, u3_3_6, u3_3_7]
theorem t3_3 : (!st1 3 3 || L2 3 3) = true := by
  rw [v3_3, Bool.or_true]
theorem u3_4_0 :
    (!st2 3 4 0 || L3 3 4 0) = true := by
  decide +kernel
theorem u3_4_1 :
    (!st2 3 4 1 || L3 3 4 1) = true := by
  decide +kernel
theorem u3_4_2 :
    (!st2 3 4 2 || L3 3 4 2) = true := by
  decide +kernel
theorem u3_4_3 :
    (!st2 3 4 3 || L3 3 4 3) = true := by
  decide +kernel
theorem u3_4_4 :
    (!st2 3 4 4 || L3 3 4 4) = true := by
  decide +kernel
theorem u3_4_5 :
    (!st2 3 4 5 || L3 3 4 5) = true := by
  decide +kernel
theorem u3_4_6 :
    (!st2 3 4 6 || L3 3 4 6) = true := by
  decide +kernel
theorem u3_4_7 :
    (!st2 3 4 7 || L3 3 4 7) = true := by
  decide +kernel
theorem v3_4 : L2 3 4 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u3_4_0, u3_4_1, u3_4_2, u3_4_3, u3_4_4, u3_4_5, u3_4_6, u3_4_7]
theorem t3_4 : (!st1 3 4 || L2 3 4) = true := by
  rw [v3_4, Bool.or_true]
theorem u3_5_0 :
    (!st2 3 5 0 || L3 3 5 0) = true := by
  decide +kernel
theorem u3_5_1 :
    (!st2 3 5 1 || L3 3 5 1) = true := by
  decide +kernel
theorem u3_5_2 :
    (!st2 3 5 2 || L3 3 5 2) = true := by
  decide +kernel
theorem u3_5_3 :
    (!st2 3 5 3 || L3 3 5 3) = true := by
  decide +kernel
theorem u3_5_4 :
    (!st2 3 5 4 || L3 3 5 4) = true := by
  decide +kernel
theorem u3_5_5 :
    (!st2 3 5 5 || L3 3 5 5) = true := by
  decide +kernel
theorem u3_5_6 :
    (!st2 3 5 6 || L3 3 5 6) = true := by
  decide +kernel
theorem u3_5_7 :
    (!st2 3 5 7 || L3 3 5 7) = true := by
  decide +kernel
theorem v3_5 : L2 3 5 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u3_5_0, u3_5_1, u3_5_2, u3_5_3, u3_5_4, u3_5_5, u3_5_6, u3_5_7]
theorem t3_5 : (!st1 3 5 || L2 3 5) = true := by
  rw [v3_5, Bool.or_true]
theorem t3_6 : (!st1 3 6 || L2 3 6) = true := by
  decide +kernel
theorem t3_7 : (!st1 3 7 || L2 3 7) = true := by
  decide +kernel

theorem c3 : L1 3 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [t3_0, t3_1, t3_2, t3_3, t3_4, t3_5, t3_6, t3_7]

end CertifiedZustSplitN4M05
