/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.CertifiedZustSplitN10M05S9_11P0
public import GromovFillingArea.CertifiedZustSplitN10M05S9_11P1
public import GromovFillingArea.CertifiedZustSplitN10M05S9_11P2
public import GromovFillingArea.CertifiedZustSplitN10M05S9_11P3
public import Mathlib.Tactic.IntervalCases

/-! Slice `(a0, a1) = (9, 11)` of the kernel box enumeration of
`CertifiedZustSplitN10M05`. -/

@[expose] public section

namespace CertifiedZustSplitN10M05

open CertifiedBoxLP CertifiedLP CertifiedBoxWalk

set_option Elab.async false

theorem v9_11 : L2 9 11 = true :=
  allBelow_of_forall fun m hm => by
    interval_cases m
    exacts [u9_11_0, u9_11_1, u9_11_2, u9_11_3, u9_11_4, u9_11_5, u9_11_6, u9_11_7, u9_11_8,
      u9_11_9, u9_11_10, u9_11_11, u9_11_12, u9_11_13, u9_11_14, u9_11_15, u9_11_16, u9_11_17,
      u9_11_18, u9_11_19]

end CertifiedZustSplitN10M05
