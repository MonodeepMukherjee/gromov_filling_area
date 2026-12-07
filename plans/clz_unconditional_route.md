# Goal (set 2026-12-07): unconditional `56ζ(3)/π² ≈ 6.82` for `LipschitzParamFilling`

**Why this goal.** The full conjecture (`8 ≤ μH[2]`) is open for genus ≥ 2 fillings; no known route
closes it. The best *realistic* theorem is Chen–Li–Zhong's `14ζ(3)/π` (μH form `56ζ(3)/π²`),
which beats the repo's proven `2π²/3 ≈ 6.58`. Everything except two facts is already in Lean
(`FourierJordanBound`, `FourierJordanBridge`, `FourierJordanData`, `FourierCurveWinding`).
`FourierJordanData` names the two remaining facts. Target: discharge both for
`LipschitzParamFilling` (Lipschitz param `K ⊆ ℝ² → M`), where Rademacher + area-formula
machinery (`NearlyLinear*`) already exists, giving

    theorem gromov_lipschitz_fourier_constant (F : LipschitzParamFilling M) :
        ENNReal.ofReal (56 * ζ(3).re / π ^ 2) ≤ μH[2] univ

## Milestones

1. **M1 (done, `FourierJacobianPointwise`)** — pointwise algebra of Prop. 2.4:
   `|J₂| ≤ (|∂₁|²+|∂₂|²)/2` and orthogonal invariance, giving
   `∑ⱼ |J₂ Gⱼ| ≤ ½ ∑ₖ(‖pₖ‖²+‖qₖ‖²)` for any orthogonal `U`.
2. **M2 — odd-mode gradient energy.** For a.e. `x ∈ K`, with `v(θ) = ∇(u_θ∘param)(x)` and
   `c_m = ∫ v e^{-imθ}`: `∑_{m odd>0} ‖c_m‖² ≤ 1/2·(total) ` using `‖v‖_x* ≤ 1` and the
   antipodal relation `u_θ + u_{θ+π} ≥ π`. This needs the pulled-back norm of `param`
   (Kirchheim) and a differentiation-under-the-integral step. Target statement:
   `∑ₖ (‖pₖ‖²+‖qₖ‖²)/2 ≤ 1` in the weighted normalisation of `jacobian`.
3. **M3 — `jacobian` field.** Integrate M1+M2 over `K` against the Busemann–Hausdorff
   density: `∑ⱼ ∫ J₂ Gⱼ ≤ μH[2](M)`. Reuses `NearlyLinear.sum_volume_*` partition argument.
4. **M4 — `coverage` field.** `Gⱼ∘param : K → ℂ` Lipschitz, boundary trace the Jordan curve
   `curve (mixCoeff (U j))`; `no_boundary_retraction` ⇒ `Gⱼ(M)` ⊇ interior (winding ≠ 0);
   area formula ⇒ `∫ J₂ ≥ λ(interior) = curveArea`. Jordan interior is avoided by working
   with `windNumber ≠ 0` sets (`FourierWindFubini`).
5. **M5 — assemble** `FourierJordanData` for `LipschitzParamFilling`; apply
   `area_ge_fourier_constant_of_data`; convert Riem→μH (`×4/π`); update README/REPORT.

## Rules of engagement
- One new module per milestone, appended (not rewritten) to `GromovFillingArea.lean`.
- Respect `CLAUDE.md` (verify_and_log after each edit, no `sorry`/`axiom`, lines < 100).
- Do not build while the certified campaign (`run_certified_20h.sh`) is mid-build (8 GB host).
- Risks: M2 (pulled-back norm vs Euclidean gradient) is the likely obstruction; if the
  Euclidean-gradient normalisation fails for non-round metrics, fall back to the
  `RectifiableIsometricFilling` class that assumes the area formula.
