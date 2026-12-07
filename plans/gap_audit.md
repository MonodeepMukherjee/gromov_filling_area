# Gap audit: conditional paths to `8 ≤ μH[2] univ` (2026-12-07)

Scope: `ConformalChartArea`, `PuCrofton`, `CapExcessThreshold`, `HarmonicTorusArea`,
`LipschitzSixteenPiSq`, plus the modules they feed. "Mathlib" = the v4.36 pinned in this repo.

## Dependency table

| # | Path (entry theorem) | Exact missing hypotheses | Discharged in-repo? | Mathlib tool to discharge |
|---|---|---|---|---|
| 1 | `ConformalChartArea.gromov_eight_of_uniformized_conformal_disk` | `h_iso : PlanarIsodiametricInequality`; `ψ : M → ℂ` 1-Lipschitz; `h_vol` (image of `ψ` has area ≥ `2π∫r·mean λ²`); `h_ray` pointwise ray-tail | `h_iso`: **yes**, `IsodiametricPlane.planarIsodiametricInequality`. `ψ`, `h_vol`, `h_ray`: no (they encode a conformal chart on an arbitrary filling) | `h_iso`: Mathlib has no isodiametric inequality; repo proves it. Chart existence: none (needs uniformization / Riemann mapping) |
| 2 | `PuCrofton.conformal_hemisphere_area_ge_two_pi` → `PuConformalEight`, `ConformalHausdorffBridge`, `PuHausdorffBound` | a conformal chart `Φ` of `M` by the closed disk, injective on the open disk, plus the antipodal condition `π ≤ dist` | Pu/Crofton core: **yes, 0 sorry**. Chart `Φ` for a general filling: **no** | None (Riemann mapping / uniformization of metric disks is absent) |
| 3 | `CapExcessThreshold.gromov_eight_iff_mean_ball_add_deficit_ge_four` (and `AngularCapExcess`, `CapExcessSymmetric`) | `[SFinite μH[2]]`, `μH univ ≠ ⊤`, then the *analytic* gap `4 ≤ mean half-ball + deficit` | `SFinite`: **now yes** (`SFiniteDischarge`). `μH univ ≠ ⊤`: harmless (else goal is `8 ≤ ⊤`). `4 ≤ mean + deficit`: **no, this is the conjecture** | `SFinite` from finiteness: `IsFiniteMeasure → SFinite` instance; not provable in general (μH can be non-σ-finite) |
| 4 | `HarmonicTorusArea.gromov_conjecture_of_harmonic_torus_area_ge_eight` | `8 ≤ μH[2](range (oddHarmonicVectorMap K ∘ kuratowskiBanach F))` in `Fin K → ℂ` | no; `4/π` version is unconditional given `h_no_retract` (itself a topological hypothesis on `F`) | `h_no_retract`: Brouwer/no-retraction for the disk is **not** in Mathlib |
| 5 | `LipschitzSixteenPiSq.gromov_lipschitz_sixteen_pi_sq_div_27` | `LipschitzParamFilling` structure (Lipschitz parametrization by compact `K ⊆ ℝ²`) | Unconditional *given the structure*; yields only `16π²/27 ≈ 5.85 < 8` | Rademacher, change of variables: yes, already used |

### Structural facts about the table

* No row yields the full `8` for an arbitrary `IsometricFilling`: rows 1, 2, 4 need a
  chart/torus-area hypothesis, row 3 needs the unproved analytic inequality, row 5 gives `5.85`.
* The *only* purely technical gap that was a hypothesis rather than mathematics was
  `[SFinite μH[2]]` in row 3 (and `AngularCapExcess`/`IncidenceFubini`). It is a case split:
  `μH[2] univ = ⊤` makes `8 ≤ μH[2] univ` trivial; otherwise `μH[2]` is finite hence s-finite.
* `PlanarIsodiametricInequality` in row 1 is already discharged
  (`muH_ge_eight_of_lipschitz_area_ge_two_pi`); `ConformalChartArea` itself still carries the
  hypothesis for historical reasons (the primed lemma `conformal_h_area_of_lipschitz_chart'`
  in `IsodiametricPlane` drops it).
* `PuCrofton` + `IsodiametricPlane` are already connected for conformally round models
  (`PuConformalEight.eight_le_muH_hemi`, `ConformalHausdorffBridge`); what remains is the
  chart, not the analysis.

## Selected path

**Row 3, `SFinite` discharge.** Shortest formal distance: a ~10-line case split, no new
analysis. Implemented in `GromovFillingArea/SFiniteDischarge.lean` (0 sorry): the cap-excess
route now needs only `μH[2] univ ≠ ⊤` (or nothing, for the one-directional
`eight_le_of_mean_ball_ge_four'`). This does **not** prove the conjecture: the residual
hypothesis there is `4 ≤ mean boundary half-ball (+ deficit)`.
