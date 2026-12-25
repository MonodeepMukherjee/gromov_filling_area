# Routes toward progress on the Filling Area Conjecture (literature scan, 2026-12-06)

Units: "Riem" = Riemannian area (conjecture: 2π ≈ 6.283). "μH" = Mathlib μH[2] = (4/π)·Riem
(conjecture: 8). Convert Riem→μH by ×4/π.

## State of the art (arXiv, found by web search; abstracts read, full proofs NOT checked)

| Result | Riem | μH | Class |
|---|---|---|---|
| Pu / Gromov (disk), BCIK 2005 (genus 1) | 2π (sharp) | 8 | genus ≤ 1 |
| Briggs–Wells 2602.17859 (discrete) | 3π²/4 ≈ 4.274 | 5.44 | all, incl. non-orientable |
| Züst 2104.04498 (almost calibration) | 2π + O(d_H²) | – | oriented, near hemisphere |
| This repo: π²/2 / 2π²/3 (Lipschitz-param.) | 4.935 / 5.168 | 6.28 / 6.58 | |
| Chen–Li–Zhong 2609.08251, Thm 1.1 | 14ζ(3)/π ≈ 5.357 | 6.82 | all |
| Chen–Li–Zhong, Thm 1.2 | > 5.40154 | 6.88 | orientable |
| Züst 2610.29593, n=4 polyhedral calibration | 11π²/20 ≈ 5.428 | 6.91 | (check class) |
| Chambers 2202.01342 | (1+2G/π)·Area ≥ Area(D) | | genus G, comparison form |
| Ambi 2301.08503 | systolic ratio bound; FAC for large genus + systole bound | | |

## Findings that matter for this repo

1. `56ζ(3)/π² ≈ 6.8205` (README "ceiling") is exactly the μH form of Chen–Li–Zhong's
   14ζ(3)/π. The repo found numerically the same constant that is now a published theorem
   (Sept 2026), proved there for ALL fillings, no Lipschitz-parametrization hypothesis.
   The repo's proven 2π²/3 (μH) = 5.168 Riem is BELOW it.
2. Their method is the odd Fourier coefficients of u_θ = d(·, γ(θ)), with Z/2-fundamental-class
   area formula. The repo already has FourierShift/OddHarmonics/OddEnergy/ZetaBound;
   missing pieces are the Jordan-curve orthogonal combinations + Z/2 coverage step.
3. Züst's 11π²/20 comes from exact minimal disks in ℓ∞^n with *piecewise-constant*
   calibrations. The repo's "constant calibrations cap at 56ζ(3)/π²" does not forbid this.
   Verify the unit conversion before comparing (inscribed Riemannian area on normed planes
   vs Hausdorff on ℓ∞).
4. Discrete route is a dead end for the sharp constant: 2605.08909 shows discrete D* ≤ 1/6 <
   hemisphere value, so the discrete problem is a strict relaxation. Cossarini's wall-system
   discretisation (2009.02415) is equivalent to FAC only for self-reverse Finsler/HT area.
5. The conjecture is false for rational Finsler 2-chains (Wikipedia) — any proof must use
   orientability/integrality in an essential way. Chen–Li–Zhong's orientable gain comes
   from exactly that (cubic resonant perturbation, first-variation of boundary action).

## Ranked routes

A. (Highest value, tractable) Formalize/replicate the 14ζ(3)/π universal bound in Lean.
   It would move the repo's headline from 0.822·2π to 0.853·2π and drop the
   LipschitzParamFilling hypothesis. Needs: Jordan-curve boundary traces of orthogonal
   Fourier combos, Z/2 relative fundamental class (no Mathlib support — model via the
   existing `no_boundary_retraction` field, or Brouwer-degree mod 2 on the planar image).

B. Improve the orientable bound by higher resonant perturbations (their Remark 4.8 says
   constants are unoptimised). Numerics first: optimise the cubic/quintic coupling by
   LP/SDP on the comass inequality; this is where a new theorem is plausible.

C. Combine Züst's piecewise-constant ℓ∞^n calibrations (n=4: 5.428; LP for n>4) with
   Fourier anchor selection. The repo's ℓ∞ ceilings (6.81…7.48 for n=5…11) suggest a
   route to ≥ 7 μH ≈ 5.5 Riem. Search for the n→∞ limit of piecewise-constant calibrations.

D. Full calibration in the injective hull (Züst's question): find a closed 2-form with
   comass ≤ 1 globally. Open; Züst's form is stationary at the hemisphere. Numerically,
   test second-variation positivity away from the hemisphere — a failure would be a
   counterexample lead, success a stability theorem.

E. Higher-genus reduction: Chambers' (1+2G/π) factor plus Ambi's systole bound shows the
   hard region is moderate genus with small systole. Target: FAC for fillings of genus 2.
   CORRECTION (2026-12-06): BCIK already prove FAC for all fillings of genus <= 1 — the
   closed double/antipodal cover of a genus-1 filling has genus 2, which is always
   hyperelliptic. The open case starts at filling genus 2 (closed genus 4+), where
   hyperellipticity is no longer automatic. No new method found in the literature scan.

F. Disk case done in Lean: finish uniformization-free proof (Ivanov's cyclic-order
   gradient argument) to remove the `no_boundary_retraction`/conformal hypotheses. Not a
   breakthrough but closes the genus-0 story.
   DONE (2026-12-25): `IvanovDiskHausdorff.DiskSpace.eight_le_muH` gives `8 ≤ μH[2]` for every
   metric that is continuous on the closed disk, and `eight_le_muH_of_isometricFilling` for every
   `IsometricFilling` with a disk chart that runs along the boundary by arc length.

## Caveats
- All numbers above are from abstracts/search snippets and one paper's HTML; no proof was
  independently verified. Several 2026 preprints are very recent and unrefereed.
- No route above is known to prove the full conjecture. Realistic "breakthrough" = beating
  5.428 Riem (6.91 μH) or settling genus 2.

## Update 2026-12-06 (second scan)
- Hexagon 2611.01488 claims 6.130958 (all fillings). Site labels it AI-generated, unrefereed,
  not on arXiv, depends on another Hexagon preprint (Tang 2611.00218). DO NOT build on it.
- Zust 2610.29593 n=6 value 323*pi^2/576 ~ 5.5345 is an LP feasible value, "numerical only".
- Zust Question 1.1: do the l_inf^n calibrations reach 2*pi - eps for some n? (open frontier)
- Chen-Li-Zhong have a companion Lean repo: github.com/lowrank/gromov-filling-lower-bound
- FourierJordanBound.lean already proves the algebra; the Jordan-curve + Z/2 coverage +
  Jacobian-sum steps remain hypotheses in `FourierJordanInput`.

## Update 2026-12-24 (Züst's programs, route C)
- The programs with f ≥ 0 and Σf ≤ 1 do NOT reach 2π - eps: bounded by one constant M < 2π for all n and
  meshes (proof in visualizations/zust_lp/README.md, unrefereed). Extrapolated limit about 5.8; best value 5.6520
  at n = 16, mesh 1/2. This answers the question for this program only, not for general calibrations in l_inf^n.
- Route C is closed in this form. The calibration with true pointwise sines (visualizations/directions) is
  not covered by the proof and is already at 5.917.
