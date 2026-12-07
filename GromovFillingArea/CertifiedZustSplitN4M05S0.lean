/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN4M05Data
public import Mathlib.Tactic.IntervalCases

/-! Slice `a0 = 0` of the kernel box enumeration of `CertifiedZustSplitN4M05`: one kernel
`decide` per surviving `(a0, a1, a2)`, checked sequentially (`Elab.async`
off) so that only one kernel evaluation is live at a time. -/

@[expose] public section

namespace CertifiedZustSplitN4M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem t0_0 : (!st1 0 0 || L2 0 0) = true := by
  decide +kernel
theorem u0_1_0 :
    (!st2 0 1 0 || L3 0 1 0) = true := by
  decide +kernel
theorem u0_1_1 :
    (!st2 0 1 1 || L3 0 1 1) = true := by
  decide +kernel
theorem u0_1_2 :
    (!st2 0 1 2 || L3 0 1 2) = true := by
  decide +kernel
theorem u0_1_3 :
    (!st2 0 1 3 || L3 0 1 3) = true := by
  decide +kernel
theorem u0_1_4 :
    (!st2 0 1 4 || L3 0 1 4) = true := by
  decide +kernel
theorem u0_1_5 :
    (!st2 0 1 5 || L3 0 1 5) = true := by
  decide +kernel
theorem u0_1_6 :
    (!st2 0 1 6 || L3 0 1 6) = true := by
  decide +kernel
theorem u0_1_7 :
    (!st2 0 1 7 || L3 0 1 7) = true := by
  decide +kernel
theorem v0_1 : L2 0 1 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u0_1_0, u0_1_1, u0_1_2, u0_1_3, u0_1_4, u0_1_5, u0_1_6, u0_1_7]
theorem t0_1 : (!st1 0 1 || L2 0 1) = true := by
  rw [v0_1, Bool.or_true]
theorem u0_2_0 :
    (!st2 0 2 0 || L3 0 2 0) = true := by
  decide +kernel
theorem u0_2_1 :
    (!st2 0 2 1 || L3 0 2 1) = true := by
  decide +kernel
theorem u0_2_2 :
    (!st2 0 2 2 || L3 0 2 2) = true := by
  decide +kernel
theorem u0_2_3 :
    (!st2 0 2 3 || L3 0 2 3) = true := by
  decide +kernel
theorem u0_2_4 :
    (!st2 0 2 4 || L3 0 2 4) = true := by
  decide +kernel
theorem u0_2_5 :
    (!st2 0 2 5 || L3 0 2 5) = true := by
  decide +kernel
theorem u0_2_6 :
    (!st2 0 2 6 || L3 0 2 6) = true := by
  decide +kernel
theorem u0_2_7 :
    (!st2 0 2 7 || L3 0 2 7) = true := by
  decide +kernel
theorem v0_2 : L2 0 2 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u0_2_0, u0_2_1, u0_2_2, u0_2_3, u0_2_4, u0_2_5, u0_2_6, u0_2_7]
theorem t0_2 : (!st1 0 2 || L2 0 2) = true := by
  rw [v0_2, Bool.or_true]
theorem t0_3 : (!st1 0 3 || L2 0 3) = true := by
  decide +kernel
theorem t0_4 : (!st1 0 4 || L2 0 4) = true := by
  decide +kernel
theorem t0_5 : (!st1 0 5 || L2 0 5) = true := by
  decide +kernel
theorem t0_6 : (!st1 0 6 || L2 0 6) = true := by
  decide +kernel
theorem t0_7 : (!st1 0 7 || L2 0 7) = true := by
  decide +kernel

theorem c0 : L1 0 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [t0_0, t0_1, t0_2, t0_3, t0_4, t0_5, t0_6, t0_7]

end CertifiedZustSplitN4M05
