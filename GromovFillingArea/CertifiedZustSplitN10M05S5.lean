/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S4
public import Mathlib.Tactic.IntervalCases

/-! Slice `a0 = 5` of the kernel box enumeration of `CertifiedZustSplitN10M05`: one kernel
`decide` per surviving `(a0, a1, a2)`, checked sequentially (`Elab.async`
off) so that only one kernel evaluation is live at a time. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem t5_0 : (!st1 5 0 || L2 5 0) = true := by
  decide +kernel
theorem t5_1 : (!st1 5 1 || L2 5 1) = true := by
  decide +kernel
theorem t5_2 : (!st1 5 2 || L2 5 2) = true := by
  decide +kernel
theorem u5_3_0 :
    (!st2 5 3 0 || L3 5 3 0) = true := by
  decide +kernel
theorem u5_3_1 :
    (!st2 5 3 1 || L3 5 3 1) = true := by
  decide +kernel
theorem u5_3_2 :
    (!st2 5 3 2 || L3 5 3 2) = true := by
  decide +kernel
theorem u5_3_3 :
    (!st2 5 3 3 || L3 5 3 3) = true := by
  decide +kernel
theorem u5_3_4 :
    (!st2 5 3 4 || L3 5 3 4) = true := by
  decide +kernel
theorem u5_3_5 :
    (!st2 5 3 5 || L3 5 3 5) = true := by
  decide +kernel
theorem u5_3_6 :
    (!st2 5 3 6 || L3 5 3 6) = true := by
  decide +kernel
theorem u5_3_7 :
    (!st2 5 3 7 || L3 5 3 7) = true := by
  decide +kernel
theorem u5_3_8 :
    (!st2 5 3 8 || L3 5 3 8) = true := by
  decide +kernel
theorem u5_3_9 :
    (!st2 5 3 9 || L3 5 3 9) = true := by
  decide +kernel
theorem u5_3_10 :
    (!st2 5 3 10 || L3 5 3 10) = true := by
  decide +kernel
theorem u5_3_11 :
    (!st2 5 3 11 || L3 5 3 11) = true := by
  decide +kernel
theorem u5_3_12 :
    (!st2 5 3 12 || L3 5 3 12) = true := by
  decide +kernel
theorem u5_3_13 :
    (!st2 5 3 13 || L3 5 3 13) = true := by
  decide +kernel
theorem u5_3_14 :
    (!st2 5 3 14 || L3 5 3 14) = true := by
  decide +kernel
theorem u5_3_15 :
    (!st2 5 3 15 || L3 5 3 15) = true := by
  decide +kernel
theorem u5_3_16 :
    (!st2 5 3 16 || L3 5 3 16) = true := by
  decide +kernel
theorem u5_3_17 :
    (!st2 5 3 17 || L3 5 3 17) = true := by
  decide +kernel
theorem u5_3_18 :
    (!st2 5 3 18 || L3 5 3 18) = true := by
  decide +kernel
theorem u5_3_19 :
    (!st2 5 3 19 || L3 5 3 19) = true := by
  decide +kernel
theorem v5_3 : L2 5 3 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u5_3_0, u5_3_1, u5_3_2, u5_3_3, u5_3_4, u5_3_5, u5_3_6, u5_3_7, u5_3_8, u5_3_9,
      u5_3_10, u5_3_11, u5_3_12, u5_3_13, u5_3_14, u5_3_15, u5_3_16, u5_3_17, u5_3_18,
      u5_3_19]
theorem t5_3 : (!st1 5 3 || L2 5 3) = true := by
  rw [v5_3, Bool.or_true]
theorem u5_4_0 :
    (!st2 5 4 0 || L3 5 4 0) = true := by
  decide +kernel
theorem u5_4_1 :
    (!st2 5 4 1 || L3 5 4 1) = true := by
  decide +kernel
theorem u5_4_2 :
    (!st2 5 4 2 || L3 5 4 2) = true := by
  decide +kernel
theorem u5_4_3 :
    (!st2 5 4 3 || L3 5 4 3) = true := by
  decide +kernel
theorem u5_4_4 :
    (!st2 5 4 4 || L3 5 4 4) = true := by
  decide +kernel
theorem u5_4_5 :
    (!st2 5 4 5 || L3 5 4 5) = true := by
  decide +kernel
theorem u5_4_6 :
    (!st2 5 4 6 || L3 5 4 6) = true := by
  decide +kernel
theorem u5_4_7 :
    (!st2 5 4 7 || L3 5 4 7) = true := by
  decide +kernel
theorem u5_4_8 :
    (!st2 5 4 8 || L3 5 4 8) = true := by
  decide +kernel
theorem u5_4_9 :
    (!st2 5 4 9 || L3 5 4 9) = true := by
  decide +kernel
theorem u5_4_10 :
    (!st2 5 4 10 || L3 5 4 10) = true := by
  decide +kernel
theorem u5_4_11 :
    (!st2 5 4 11 || L3 5 4 11) = true := by
  decide +kernel
theorem u5_4_12 :
    (!st2 5 4 12 || L3 5 4 12) = true := by
  decide +kernel
theorem u5_4_13 :
    (!st2 5 4 13 || L3 5 4 13) = true := by
  decide +kernel
theorem u5_4_14 :
    (!st2 5 4 14 || L3 5 4 14) = true := by
  decide +kernel
theorem u5_4_15 :
    (!st2 5 4 15 || L3 5 4 15) = true := by
  decide +kernel
theorem u5_4_16 :
    (!st2 5 4 16 || L3 5 4 16) = true := by
  decide +kernel
theorem u5_4_17 :
    (!st2 5 4 17 || L3 5 4 17) = true := by
  decide +kernel
theorem u5_4_18 :
    (!st2 5 4 18 || L3 5 4 18) = true := by
  decide +kernel
theorem u5_4_19 :
    (!st2 5 4 19 || L3 5 4 19) = true := by
  decide +kernel
theorem v5_4 : L2 5 4 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u5_4_0, u5_4_1, u5_4_2, u5_4_3, u5_4_4, u5_4_5, u5_4_6, u5_4_7, u5_4_8, u5_4_9,
      u5_4_10, u5_4_11, u5_4_12, u5_4_13, u5_4_14, u5_4_15, u5_4_16, u5_4_17, u5_4_18,
      u5_4_19]
theorem t5_4 : (!st1 5 4 || L2 5 4) = true := by
  rw [v5_4, Bool.or_true]
theorem u5_5_0 :
    (!st2 5 5 0 || L3 5 5 0) = true := by
  decide +kernel
theorem u5_5_1 :
    (!st2 5 5 1 || L3 5 5 1) = true := by
  decide +kernel
theorem u5_5_2 :
    (!st2 5 5 2 || L3 5 5 2) = true := by
  decide +kernel
theorem u5_5_3 :
    (!st2 5 5 3 || L3 5 5 3) = true := by
  decide +kernel
theorem u5_5_4 :
    (!st2 5 5 4 || L3 5 5 4) = true := by
  decide +kernel
theorem u5_5_5 :
    (!st2 5 5 5 || L3 5 5 5) = true := by
  decide +kernel
theorem u5_5_6 :
    (!st2 5 5 6 || L3 5 5 6) = true := by
  decide +kernel
theorem u5_5_7 :
    (!st2 5 5 7 || L3 5 5 7) = true := by
  decide +kernel
theorem u5_5_8 :
    (!st2 5 5 8 || L3 5 5 8) = true := by
  decide +kernel
theorem u5_5_9 :
    (!st2 5 5 9 || L3 5 5 9) = true := by
  decide +kernel
theorem u5_5_10 :
    (!st2 5 5 10 || L3 5 5 10) = true := by
  decide +kernel
theorem u5_5_11 :
    (!st2 5 5 11 || L3 5 5 11) = true := by
  decide +kernel
theorem u5_5_12 :
    (!st2 5 5 12 || L3 5 5 12) = true := by
  decide +kernel
theorem u5_5_13 :
    (!st2 5 5 13 || L3 5 5 13) = true := by
  decide +kernel
theorem u5_5_14 :
    (!st2 5 5 14 || L3 5 5 14) = true := by
  decide +kernel
theorem u5_5_15 :
    (!st2 5 5 15 || L3 5 5 15) = true := by
  decide +kernel
theorem u5_5_16 :
    (!st2 5 5 16 || L3 5 5 16) = true := by
  decide +kernel
theorem u5_5_17 :
    (!st2 5 5 17 || L3 5 5 17) = true := by
  decide +kernel
theorem u5_5_18 :
    (!st2 5 5 18 || L3 5 5 18) = true := by
  decide +kernel
theorem u5_5_19 :
    (!st2 5 5 19 || L3 5 5 19) = true := by
  decide +kernel
theorem v5_5 : L2 5 5 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u5_5_0, u5_5_1, u5_5_2, u5_5_3, u5_5_4, u5_5_5, u5_5_6, u5_5_7, u5_5_8, u5_5_9,
      u5_5_10, u5_5_11, u5_5_12, u5_5_13, u5_5_14, u5_5_15, u5_5_16, u5_5_17, u5_5_18,
      u5_5_19]
theorem t5_5 : (!st1 5 5 || L2 5 5) = true := by
  rw [v5_5, Bool.or_true]
theorem u5_6_0 :
    (!st2 5 6 0 || L3 5 6 0) = true := by
  decide +kernel
theorem u5_6_1 :
    (!st2 5 6 1 || L3 5 6 1) = true := by
  decide +kernel
theorem u5_6_2 :
    (!st2 5 6 2 || L3 5 6 2) = true := by
  decide +kernel
theorem u5_6_3 :
    (!st2 5 6 3 || L3 5 6 3) = true := by
  decide +kernel
theorem u5_6_4 :
    (!st2 5 6 4 || L3 5 6 4) = true := by
  decide +kernel
theorem u5_6_5 :
    (!st2 5 6 5 || L3 5 6 5) = true := by
  decide +kernel
theorem u5_6_6 :
    (!st2 5 6 6 || L3 5 6 6) = true := by
  decide +kernel
theorem u5_6_7 :
    (!st2 5 6 7 || L3 5 6 7) = true := by
  decide +kernel
theorem u5_6_8 :
    (!st2 5 6 8 || L3 5 6 8) = true := by
  decide +kernel
theorem u5_6_9 :
    (!st2 5 6 9 || L3 5 6 9) = true := by
  decide +kernel
theorem u5_6_10 :
    (!st2 5 6 10 || L3 5 6 10) = true := by
  decide +kernel
theorem u5_6_11 :
    (!st2 5 6 11 || L3 5 6 11) = true := by
  decide +kernel
theorem u5_6_12 :
    (!st2 5 6 12 || L3 5 6 12) = true := by
  decide +kernel
theorem u5_6_13 :
    (!st2 5 6 13 || L3 5 6 13) = true := by
  decide +kernel
theorem u5_6_14 :
    (!st2 5 6 14 || L3 5 6 14) = true := by
  decide +kernel
theorem u5_6_15 :
    (!st2 5 6 15 || L3 5 6 15) = true := by
  decide +kernel
theorem u5_6_16 :
    (!st2 5 6 16 || L3 5 6 16) = true := by
  decide +kernel
theorem u5_6_17 :
    (!st2 5 6 17 || L3 5 6 17) = true := by
  decide +kernel
theorem u5_6_18 :
    (!st2 5 6 18 || L3 5 6 18) = true := by
  decide +kernel
theorem u5_6_19 :
    (!st2 5 6 19 || L3 5 6 19) = true := by
  decide +kernel
theorem v5_6 : L2 5 6 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u5_6_0, u5_6_1, u5_6_2, u5_6_3, u5_6_4, u5_6_5, u5_6_6, u5_6_7, u5_6_8, u5_6_9,
      u5_6_10, u5_6_11, u5_6_12, u5_6_13, u5_6_14, u5_6_15, u5_6_16, u5_6_17, u5_6_18,
      u5_6_19]
theorem t5_6 : (!st1 5 6 || L2 5 6) = true := by
  rw [v5_6, Bool.or_true]
theorem u5_7_0 :
    (!st2 5 7 0 || L3 5 7 0) = true := by
  decide +kernel
theorem u5_7_1 :
    (!st2 5 7 1 || L3 5 7 1) = true := by
  decide +kernel
theorem u5_7_2 :
    (!st2 5 7 2 || L3 5 7 2) = true := by
  decide +kernel
theorem u5_7_3 :
    (!st2 5 7 3 || L3 5 7 3) = true := by
  decide +kernel
theorem u5_7_4 :
    (!st2 5 7 4 || L3 5 7 4) = true := by
  decide +kernel
theorem u5_7_5 :
    (!st2 5 7 5 || L3 5 7 5) = true := by
  decide +kernel
theorem u5_7_6 :
    (!st2 5 7 6 || L3 5 7 6) = true := by
  decide +kernel
theorem u5_7_7 :
    (!st2 5 7 7 || L3 5 7 7) = true := by
  decide +kernel
theorem u5_7_8 :
    (!st2 5 7 8 || L3 5 7 8) = true := by
  decide +kernel
theorem u5_7_9 :
    (!st2 5 7 9 || L3 5 7 9) = true := by
  decide +kernel
theorem u5_7_10 :
    (!st2 5 7 10 || L3 5 7 10) = true := by
  decide +kernel
theorem u5_7_11 :
    (!st2 5 7 11 || L3 5 7 11) = true := by
  decide +kernel
theorem u5_7_12 :
    (!st2 5 7 12 || L3 5 7 12) = true := by
  decide +kernel
theorem u5_7_13 :
    (!st2 5 7 13 || L3 5 7 13) = true := by
  decide +kernel
theorem u5_7_14 :
    (!st2 5 7 14 || L3 5 7 14) = true := by
  decide +kernel
theorem u5_7_15 :
    (!st2 5 7 15 || L3 5 7 15) = true := by
  decide +kernel
theorem u5_7_16 :
    (!st2 5 7 16 || L3 5 7 16) = true := by
  decide +kernel
theorem u5_7_17 :
    (!st2 5 7 17 || L3 5 7 17) = true := by
  decide +kernel
theorem u5_7_18 :
    (!st2 5 7 18 || L3 5 7 18) = true := by
  decide +kernel
theorem u5_7_19 :
    (!st2 5 7 19 || L3 5 7 19) = true := by
  decide +kernel
theorem v5_7 : L2 5 7 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u5_7_0, u5_7_1, u5_7_2, u5_7_3, u5_7_4, u5_7_5, u5_7_6, u5_7_7, u5_7_8, u5_7_9,
      u5_7_10, u5_7_11, u5_7_12, u5_7_13, u5_7_14, u5_7_15, u5_7_16, u5_7_17, u5_7_18,
      u5_7_19]
theorem t5_7 : (!st1 5 7 || L2 5 7) = true := by
  rw [v5_7, Bool.or_true]
theorem t5_8 : (!st1 5 8 || L2 5 8) = true := by
  decide +kernel
theorem t5_9 : (!st1 5 9 || L2 5 9) = true := by
  decide +kernel
theorem t5_10 : (!st1 5 10 || L2 5 10) = true := by
  decide +kernel
theorem t5_11 : (!st1 5 11 || L2 5 11) = true := by
  decide +kernel
theorem t5_12 : (!st1 5 12 || L2 5 12) = true := by
  decide +kernel
theorem t5_13 : (!st1 5 13 || L2 5 13) = true := by
  decide +kernel
theorem t5_14 : (!st1 5 14 || L2 5 14) = true := by
  decide +kernel
theorem t5_15 : (!st1 5 15 || L2 5 15) = true := by
  decide +kernel
theorem t5_16 : (!st1 5 16 || L2 5 16) = true := by
  decide +kernel
theorem t5_17 : (!st1 5 17 || L2 5 17) = true := by
  decide +kernel
theorem t5_18 : (!st1 5 18 || L2 5 18) = true := by
  decide +kernel
theorem t5_19 : (!st1 5 19 || L2 5 19) = true := by
  decide +kernel

theorem c5 : L1 5 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [t5_0, t5_1, t5_2, t5_3, t5_4, t5_5, t5_6, t5_7, t5_8, t5_9, t5_10, t5_11, t5_12,
      t5_13, t5_14, t5_15, t5_16, t5_17, t5_18, t5_19]

end CertifiedZustSplitN10M05
