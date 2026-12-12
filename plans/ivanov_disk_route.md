# Route F: the disk case `2π ≤ Area` via distance-function 1-forms (Ivanov)

Status (2026-12-13): scoped, not started in Lean. Listed as route F in
`breakthrough_routes_2026-12.md`.

## Where the repo stands
- `BrouwerDiskFilling`: for a filling homeomorphic to the closed disk, the no-retraction
  property is proved, and gives `disk_filling_area_ge_four_div_pi` and
  `disk_filling_area_ge_pi_sq_div_two`. These are below the sharp `2π`.
- `CLZUnconditional`: `14ζ(3)/π` (Riemannian) for all genera.
- `TannakianBarrier`: holonomy and Chern–Weil flux cannot give `2π` without assuming it.
- `scripts/clz_gap_hemisphere.py`: on the hemisphere, the CLZ coverage step is tight and all of
  the `1 - 14ζ(3)/(2π²) ≈ 14.7%` loss is in the pointwise frame step, concentrated near the
  boundary (`docs/figures/clz_gap_hemisphere.png`). A sharp disk argument therefore has to
  replace the frame inequality, not the coverage step.

## Idea
For boundary points `p(θ)`, the functions `f_θ = d(·, p(θ))` are 1-Lipschitz, so the 1-forms
`df_θ` have norm at most 1 a.e. Pairing them, `|df_a ∧ df_b| ≤ 1` pointwise. Stokes on the disk
then turns integrals of `df_a ∧ df_b` into boundary terms that only depend on the boundary
distances `|a - b|`. Ivanov's proof for 2-disks chooses the pairing measure using the cyclic
order of the boundary, so that the averaged pointwise inequality is sharp on the hemisphere.

## Milestones (each a separate, small module)
1. Read the source (Ivanov, "On two-dimensional minimal fillings", St. Petersburg Math. J. 13
   (2002); and his Finsler-disk paper) and write the exact statement chain here before
   writing any Lean. Do not trust the sketch above for constants.
2. Pointwise: `|det(u, v)| ≤ ‖u‖ ‖v‖` for covectors of 1-Lipschitz functions, a.e., on a
   Lipschitz-parametrized disk (reuse the `ApproxFDerivGeneral` Jacobian machinery).
3. Boundary term: `∫_M df_a ∧ df_b` in terms of boundary data, via the area formula plus a
   degree argument (reuse `FourierCoverage*`, `BoundaryWinding`).
4. The averaging measure over pairs `(a, b)` and the identity that makes it sharp.
5. Assemble `2π ≤ Area` for `IsometricFilling` homeomorphic to the closed disk.

Milestone 1 is the gate: if the chain needs smoothness the repo cannot supply, record that
here first.
