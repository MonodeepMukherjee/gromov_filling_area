/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S2
public import Mathlib.Tactic.IntervalCases

/-! Slice `a0 = 3` of the kernel box enumeration of `CertifiedZustSplitN10M05`: one kernel
`decide` per surviving `(a0, a1, a2)`, checked sequentially (`Elab.async`
off) so that only one kernel evaluation is live at a time. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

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
theorem u3_1_8 :
    (!st2 3 1 8 || L3 3 1 8) = true := by
  decide +kernel
theorem u3_1_9 :
    (!st2 3 1 9 || L3 3 1 9) = true := by
  decide +kernel
theorem u3_1_10 :
    (!st2 3 1 10 || L3 3 1 10) = true := by
  decide +kernel
theorem u3_1_11 :
    (!st2 3 1 11 || L3 3 1 11) = true := by
  decide +kernel
theorem u3_1_12 :
    (!st2 3 1 12 || L3 3 1 12) = true := by
  decide +kernel
theorem u3_1_13 :
    (!st2 3 1 13 || L3 3 1 13) = true := by
  decide +kernel
theorem u3_1_14 :
    (!st2 3 1 14 || L3 3 1 14) = true := by
  decide +kernel
theorem u3_1_15 :
    (!st2 3 1 15 || L3 3 1 15) = true := by
  decide +kernel
theorem u3_1_16 :
    (!st2 3 1 16 || L3 3 1 16) = true := by
  decide +kernel
theorem u3_1_17 :
    (!st2 3 1 17 || L3 3 1 17) = true := by
  decide +kernel
theorem u3_1_18 :
    (!st2 3 1 18 || L3 3 1 18) = true := by
  decide +kernel
theorem u3_1_19 :
    (!st2 3 1 19 || L3 3 1 19) = true := by
  decide +kernel
theorem v3_1 : L2 3 1 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u3_1_0, u3_1_1, u3_1_2, u3_1_3, u3_1_4, u3_1_5, u3_1_6, u3_1_7, u3_1_8, u3_1_9,
      u3_1_10, u3_1_11, u3_1_12, u3_1_13, u3_1_14, u3_1_15, u3_1_16, u3_1_17, u3_1_18,
      u3_1_19]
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
theorem u3_2_8 :
    (!st2 3 2 8 || L3 3 2 8) = true := by
  decide +kernel
theorem u3_2_9 :
    (!st2 3 2 9 || L3 3 2 9) = true := by
  decide +kernel
theorem u3_2_10 :
    (!st2 3 2 10 || L3 3 2 10) = true := by
  decide +kernel
theorem u3_2_11 :
    (!st2 3 2 11 || L3 3 2 11) = true := by
  decide +kernel
theorem u3_2_12 :
    (!st2 3 2 12 || L3 3 2 12) = true := by
  decide +kernel
theorem u3_2_13 :
    (!st2 3 2 13 || L3 3 2 13) = true := by
  decide +kernel
theorem u3_2_14 :
    (!st2 3 2 14 || L3 3 2 14) = true := by
  decide +kernel
theorem u3_2_15 :
    (!st2 3 2 15 || L3 3 2 15) = true := by
  decide +kernel
theorem u3_2_16 :
    (!st2 3 2 16 || L3 3 2 16) = true := by
  decide +kernel
theorem u3_2_17 :
    (!st2 3 2 17 || L3 3 2 17) = true := by
  decide +kernel
theorem u3_2_18 :
    (!st2 3 2 18 || L3 3 2 18) = true := by
  decide +kernel
theorem u3_2_19 :
    (!st2 3 2 19 || L3 3 2 19) = true := by
  decide +kernel
theorem v3_2 : L2 3 2 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u3_2_0, u3_2_1, u3_2_2, u3_2_3, u3_2_4, u3_2_5, u3_2_6, u3_2_7, u3_2_8, u3_2_9,
      u3_2_10, u3_2_11, u3_2_12, u3_2_13, u3_2_14, u3_2_15, u3_2_16, u3_2_17, u3_2_18,
      u3_2_19]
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
theorem u3_3_8 :
    (!st2 3 3 8 || L3 3 3 8) = true := by
  decide +kernel
theorem u3_3_9 :
    (!st2 3 3 9 || L3 3 3 9) = true := by
  decide +kernel
theorem u3_3_10 :
    (!st2 3 3 10 || L3 3 3 10) = true := by
  decide +kernel
theorem u3_3_11 :
    (!st2 3 3 11 || L3 3 3 11) = true := by
  decide +kernel
theorem u3_3_12 :
    (!st2 3 3 12 || L3 3 3 12) = true := by
  decide +kernel
theorem u3_3_13 :
    (!st2 3 3 13 || L3 3 3 13) = true := by
  decide +kernel
theorem u3_3_14 :
    (!st2 3 3 14 || L3 3 3 14) = true := by
  decide +kernel
theorem u3_3_15 :
    (!st2 3 3 15 || L3 3 3 15) = true := by
  decide +kernel
theorem u3_3_16 :
    (!st2 3 3 16 || L3 3 3 16) = true := by
  decide +kernel
theorem u3_3_17 :
    (!st2 3 3 17 || L3 3 3 17) = true := by
  decide +kernel
theorem u3_3_18 :
    (!st2 3 3 18 || L3 3 3 18) = true := by
  decide +kernel
theorem u3_3_19 :
    (!st2 3 3 19 || L3 3 3 19) = true := by
  decide +kernel
theorem v3_3 : L2 3 3 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u3_3_0, u3_3_1, u3_3_2, u3_3_3, u3_3_4, u3_3_5, u3_3_6, u3_3_7, u3_3_8, u3_3_9,
      u3_3_10, u3_3_11, u3_3_12, u3_3_13, u3_3_14, u3_3_15, u3_3_16, u3_3_17, u3_3_18,
      u3_3_19]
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
theorem u3_4_8 :
    (!st2 3 4 8 || L3 3 4 8) = true := by
  decide +kernel
theorem u3_4_9 :
    (!st2 3 4 9 || L3 3 4 9) = true := by
  decide +kernel
theorem u3_4_10 :
    (!st2 3 4 10 || L3 3 4 10) = true := by
  decide +kernel
theorem u3_4_11 :
    (!st2 3 4 11 || L3 3 4 11) = true := by
  decide +kernel
theorem u3_4_12 :
    (!st2 3 4 12 || L3 3 4 12) = true := by
  decide +kernel
theorem u3_4_13 :
    (!st2 3 4 13 || L3 3 4 13) = true := by
  decide +kernel
theorem u3_4_14 :
    (!st2 3 4 14 || L3 3 4 14) = true := by
  decide +kernel
theorem u3_4_15 :
    (!st2 3 4 15 || L3 3 4 15) = true := by
  decide +kernel
theorem u3_4_16 :
    (!st2 3 4 16 || L3 3 4 16) = true := by
  decide +kernel
theorem u3_4_17 :
    (!st2 3 4 17 || L3 3 4 17) = true := by
  decide +kernel
theorem u3_4_18 :
    (!st2 3 4 18 || L3 3 4 18) = true := by
  decide +kernel
theorem u3_4_19 :
    (!st2 3 4 19 || L3 3 4 19) = true := by
  decide +kernel
theorem v3_4 : L2 3 4 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u3_4_0, u3_4_1, u3_4_2, u3_4_3, u3_4_4, u3_4_5, u3_4_6, u3_4_7, u3_4_8, u3_4_9,
      u3_4_10, u3_4_11, u3_4_12, u3_4_13, u3_4_14, u3_4_15, u3_4_16, u3_4_17, u3_4_18,
      u3_4_19]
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
theorem u3_5_8 :
    (!st2 3 5 8 || L3 3 5 8) = true := by
  decide +kernel
theorem u3_5_9 :
    (!st2 3 5 9 || L3 3 5 9) = true := by
  decide +kernel
theorem u3_5_10 :
    (!st2 3 5 10 || L3 3 5 10) = true := by
  decide +kernel
theorem u3_5_11 :
    (!st2 3 5 11 || L3 3 5 11) = true := by
  decide +kernel
theorem u3_5_12 :
    (!st2 3 5 12 || L3 3 5 12) = true := by
  decide +kernel
theorem u3_5_13 :
    (!st2 3 5 13 || L3 3 5 13) = true := by
  decide +kernel
theorem u3_5_14 :
    (!st2 3 5 14 || L3 3 5 14) = true := by
  decide +kernel
theorem u3_5_15 :
    (!st2 3 5 15 || L3 3 5 15) = true := by
  decide +kernel
theorem u3_5_16 :
    (!st2 3 5 16 || L3 3 5 16) = true := by
  decide +kernel
theorem u3_5_17 :
    (!st2 3 5 17 || L3 3 5 17) = true := by
  decide +kernel
theorem u3_5_18 :
    (!st2 3 5 18 || L3 3 5 18) = true := by
  decide +kernel
theorem u3_5_19 :
    (!st2 3 5 19 || L3 3 5 19) = true := by
  decide +kernel
theorem v3_5 : L2 3 5 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u3_5_0, u3_5_1, u3_5_2, u3_5_3, u3_5_4, u3_5_5, u3_5_6, u3_5_7, u3_5_8, u3_5_9,
      u3_5_10, u3_5_11, u3_5_12, u3_5_13, u3_5_14, u3_5_15, u3_5_16, u3_5_17, u3_5_18,
      u3_5_19]
theorem t3_5 : (!st1 3 5 || L2 3 5) = true := by
  rw [v3_5, Bool.or_true]
theorem t3_6 : (!st1 3 6 || L2 3 6) = true := by
  decide +kernel
theorem t3_7 : (!st1 3 7 || L2 3 7) = true := by
  decide +kernel
theorem t3_8 : (!st1 3 8 || L2 3 8) = true := by
  decide +kernel
theorem t3_9 : (!st1 3 9 || L2 3 9) = true := by
  decide +kernel
theorem t3_10 : (!st1 3 10 || L2 3 10) = true := by
  decide +kernel
theorem t3_11 : (!st1 3 11 || L2 3 11) = true := by
  decide +kernel
theorem t3_12 : (!st1 3 12 || L2 3 12) = true := by
  decide +kernel
theorem t3_13 : (!st1 3 13 || L2 3 13) = true := by
  decide +kernel
theorem t3_14 : (!st1 3 14 || L2 3 14) = true := by
  decide +kernel
theorem t3_15 : (!st1 3 15 || L2 3 15) = true := by
  decide +kernel
theorem t3_16 : (!st1 3 16 || L2 3 16) = true := by
  decide +kernel
theorem t3_17 : (!st1 3 17 || L2 3 17) = true := by
  decide +kernel
theorem t3_18 : (!st1 3 18 || L2 3 18) = true := by
  decide +kernel
theorem t3_19 : (!st1 3 19 || L2 3 19) = true := by
  decide +kernel

theorem c3 : L1 3 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [t3_0, t3_1, t3_2, t3_3, t3_4, t3_5, t3_6, t3_7, t3_8, t3_9, t3_10, t3_11, t3_12,
      t3_13, t3_14, t3_15, t3_16, t3_17, t3_18, t3_19]

end CertifiedZustSplitN10M05
