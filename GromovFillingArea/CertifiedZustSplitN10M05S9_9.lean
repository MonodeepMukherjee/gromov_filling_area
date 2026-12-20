/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S9_9P0
public import GromovFillingArea.CertifiedZustSplitN10M05S9_9P1
public import GromovFillingArea.CertifiedZustSplitN10M05S9_9P2
public import GromovFillingArea.CertifiedZustSplitN10M05S9_9P3
public import Mathlib.Tactic.IntervalCases

/-! Slice `(a0, a1) = (9, 9)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem v9_9 : L2 9 9 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u9_9_0, u9_9_1, u9_9_2, u9_9_3, u9_9_4, u9_9_5, u9_9_6, u9_9_7, u9_9_8, u9_9_9,
      u9_9_10, u9_9_11, u9_9_12, u9_9_13, u9_9_14, u9_9_15, u9_9_16, u9_9_17, u9_9_18,
      u9_9_19]

end CertifiedZustSplitN10M05
