# Area-formula marathon — progress log

- 2026-12-04 20:50 IST — start. GP angle campaign finishing (done 20:52); LinearImageProjection
  being verified by another session (not touched here).
- 2026-12-04 20:55 IST — Mathlib check: `exists_partition_approximatesLinearOn_of_hasFDerivWithinAt`
  (works for `E → F`, any `r : (E →L F) → ℝ≥0`) plus `addHaar_image_le_mul_of_det_lt`
  (`ApproximatesLinearOn f A s δ → μ (f '' s) ≤ m μ s` for `m > |det A|`, δ small) replace
  milestones 2–3: no Jacobian integrals, no hand-made Rademacher decomposition. Revised route:
  choose `r(A)` so that each `π_k ∘ g` expands area by `≤ |m_k(A)| + η(S/3+1)` and, when
  `S(A) = Σ|m_k| > η`, `r‖u‖ ≤ η‖Au‖`. Degenerate pieces contribute `≤ 5η λ(K)`; on
  nondegenerate pieces `g` is injective, images are Borel (Lusin–Souslin), disjointify, and
  the cover argument against `hausdorffMeasure_apply` gives `Σ_k λ(π_k T) ≤ C_η μH[2](T)`.
- 2026-12-04 21:00 IST — M1 `LipschitzParamFilling` [PASS].
- 2026-12-04 21:13 IST — M2 `NearlyLinearPieceBound` [PASS]: per-piece bounds (degenerate 5η·λ(B), nondegenerate (9/4+60η)d², injectivity).
- 2026-12-04 21:17 IST — M3 `LinearApproxPieces` [PASS]: good scales exist, Mathlib partition gives pieces, Rademacher null remainder, Lipschitz null images.
- 2026-12-04 21:20 IST — M4 `PieceAreaLowerBound` [PASS]: cover argument + disjointified images; projSum(gK) ≤ 5η λ(K) + (9/4+60η) μH[2](gK).
- 2026-12-04 21:26 IST — M5 `LipschitzSixteenPiSq` [PASS]: key inequality + `gromov_lipschitz_sixteen_pi_sq_div_27`; #print axioms = propext, Classical.choice, Quot.sound.
- 2026-12-04 21:34 IST — root imports added; full `lake build` green (7178 jobs), 0 warnings in new modules; README/REPORT §3.18, §5, §6 updated.
- 2026-12-04 21:39 IST — M6a bridge `LipschitzParamFilling.sum_volume_pairProj_range_le` [PASS] (the consequence of `area_formula` actually used, now a theorem for any Lipschitz f : M → ℓ^∞_3). Starting M6b HemisphereWitness.
- 2026-12-04 22:01 IST — M6b `HemisphereWitness` [PASS]: hemisphere (angle metric) is a LipschitzParamFilling; axioms clean; full `lake build` green (7220 jobs). Docs updated. Marathon complete (M1–M6).
