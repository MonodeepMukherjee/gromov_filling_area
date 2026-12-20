/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S9_10P0
public import GromovFillingArea.CertifiedZustSplitN10M05S9_10P1
public import GromovFillingArea.CertifiedZustSplitN10M05S9_10P2
public import GromovFillingArea.CertifiedZustSplitN10M05S9_10P3
public import Mathlib.Tactic.IntervalCases

/-! Slice `(a0, a1) = (9, 10)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem v9_10 : L2 9 10 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u9_10_0, u9_10_1, u9_10_2, u9_10_3, u9_10_4, u9_10_5, u9_10_6, u9_10_7, u9_10_8,
      u9_10_9, u9_10_10, u9_10_11, u9_10_12, u9_10_13, u9_10_14, u9_10_15, u9_10_16, u9_10_17,
      u9_10_18, u9_10_19]

end CertifiedZustSplitN10M05
