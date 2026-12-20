# Schottky double · extremal length · length–area — results (Attack #11)

*Run 2026-12-18. Script: `experiments/run_schottky_modulus_attack.py` (P1 cotangent Laplacian, 2 workers
under `scripts/memguard.py`). Raw data: `results/schottky_modulus/configs.jsonl`. Lean:
`GromovFillingArea/ConformalModulus/SchottkyCapacityDuality.lean` ([PASS], 0 warnings, no sorry
or axiom). Figure: `visuals/schottky_conformal_modulus_attack.png`.*

**Bottom line.** Extremal length gives a valid, genus-independent bound `Area ≥ Mod(Γ)·ℓ²`.
On the round hemisphere, the best single arc-to-arc family gives only `3.962`, not `2π`. On
every genus 0–4 surface tested the bound stays between 3.96 and 4.66. The bound is not tight
at the conjectured extremal surface, so this attack does not prove the conjecture, and no
choice of α can rescue it. Asking period-matrix handle moduli on the double to "force
`Area ≥ 2π`" amounts to proving the open conjecture; nothing here does that.

## 1. What is proved

Let `M` be a filling (`∂M ≅ S¹` of length 2π, `d_M ≥ d_{S¹}` on `∂M`). Let `A₀, A₁` be
opposite boundary arcs of angle α, and `Γ` the curves in `M` joining them.

1. **Length–area (Lean `modulus_mul_sq_le_area`).** Every `γ ∈ Γ` has length
   `≥ d_M(A₀, A₁) ≥ d_{S¹}(A₀, A₁) = π − α`. Taking `ρ ≡ 1/(π − α)` gives
   `Mod(Γ)·(π − α)² ≤ Area(M)`, for every genus.
2. **Schottky double (Lean `measure_univ_eq_two_mul`, `lintegral_eq_two_mul_of_symm`).** On
   `Σ = M ∪ τM`: `Area(Σ) = 2 Area(M)`, and a τ-symmetric energy density has
   `∫_Σ = 2∫_M`. The mixed Dirichlet–Neumann extremal `u` (Neumann on the gaps) reflects to
   a symmetric harmonic function on `Σ`. Hence `Mod_Σ = 2 Mod_M`, and the bound on the double
   is the same inequality; doubling adds no information.
3. **Radial Cauchy–Schwarz (Lean `sq_le_integral_mul_integral_inv`,
   `hemisphere_radial_length_area`).** `(b − a)² ≤ (∫c)(∫1/c)`. For a rotationally
   symmetric annulus with circle lengths `c(r)` this says `Area ≥ (b − a)²·Mod_radial`.
   On the hemisphere, `∫₀^{π/2} 2π sin r dr = 2π` (`integral_hemisphere_profile`).

**Why it falls short.** Genus 0 fillings are conformal disks, and Mod is a conformal invariant.
For the round hemisphere (conformally the round disk, by stereographic projection) Mod is
exactly `K(sin(α/2))/K(cos(α/2))`. So `sup_α Mod(α)(π − α)² = 3.9620` at `α = 0.478`. The
constant test density `1/ℓ` is far from the extremal density `|∇u|`, and the boundary-distance
input `π − α` ignores the interior. The same loss occurs in Attack #10's chord floor (π²/2).

## 2. Numerics (43 configs; g = 0 at N = 128/256/512, g = 1–4 at N = 256)

* **Convergence to the exact modulus (genus 0).** Maximum relative error is 4.8%, 2.3% and
  1.2% at N = 128, 256 and 512. P1 elements overestimate the modulus. `sup` bound:
  4.047 → 3.997 → 3.970, converging to the exact 3.962.
* **Conformal invariance.** The modulus on the hemisphere mesh and on its stereographic flat
  disk image agree to 0.03% at N = 512 (0.1% at 256), although the metrics differ.
* **Planar duality.** For genus 0, `Mod(arcs)·Mod(gaps) = 1` holds up to the FEM error
  (1.007–1.023 at N = 512). In genus ≥ 1 the product exceeds 1, by up to about 15% on
  admissible surfaces and up to 165% on shortcut surfaces. This is a measurable handle
  signature: handles add curves to both families.
* **Handles raise Mod but not the bound/area ratio.** On admissible surfaces, `sup Mod·ℓ²`
  rises from 3.998 (g = 1, ℓ = 0.05) to 4.300 (g = 4, ℓ = 0.75), while the area rises to
  10.4. The ratio `bound/Area` falls from 0.64 to 0.41. Short handles (L = 0.5) are all
  shortcuts, as in Attack #10.
* 41 of 43 surfaces were built (`g = 4, ℓ = 2.5` does not fit); 15 are admissible.

The surfaces are hemisphere-plus-flat-handle models. They test the method, not the conjecture.

## 3. Table

| g | N | ell | L | adm | Area | sup Mod·ℓ² | at α | Mod(π/2) | max Mod·Mod* | bound/Area |
|---|---|---|---|---|---|---|---|---|---|---|
| 0 | 128 | 0.0 | 0.0 | Y | 6.280 | 4.0472 | 0.393 | 1.0148 | 1.0928 | 0.644 |
| 0 | 256 | 0.0 | 0.0 | Y | 6.282 | 3.9973 | 0.393 | 1.0074 | 1.0463 | 0.636 |
| 0 | 512 | 0.0 | 0.0 | Y | 6.283 | 3.9698 | 0.393 | 1.0037 | 1.0231 | 0.632 |
| 1 | 256 | 0.05 | 0.5 | N | 6.307 | 3.9998 | 0.393 | 1.0084 | 1.0540 | 0.634 |
| 1 | 256 | 0.25 | 0.5 | N | 6.398 | 4.0068 | 0.393 | 1.0113 | 1.0759 | 0.626 |
| 1 | 256 | 0.75 | 0.5 | N | 6.568 | 4.0167 | 0.393 | 1.0154 | 1.1073 | 0.612 |
| 1 | 256 | 1.5 | 0.5 | N | 6.670 | 4.0077 | 0.393 | 1.0115 | 1.1189 | 0.601 |
| 1 | 256 | 2.5 | 0.5 | N | 6.496 | 3.1827 | 1.178 | 1.0731 | 1.3127 | 0.490 |
| 1 | 256 | 0.05 | 1.5 | Y | 6.357 | 3.9982 | 0.393 | 1.0078 | 1.0491 | 0.629 |
| 1 | 256 | 0.25 | 1.5 | Y | 6.648 | 4.0014 | 0.393 | 1.0091 | 1.0590 | 0.602 |
| 1 | 256 | 0.75 | 1.5 | Y | 7.318 | 4.0077 | 0.393 | 1.0116 | 1.0771 | 0.548 |
| 1 | 256 | 1.5 | 1.5 | Y | 8.170 | 4.0134 | 0.393 | 1.0139 | 1.0905 | 0.491 |
| 1 | 256 | 2.5 | 1.5 | N | 8.996 | 4.1671 | 0.589 | 1.0780 | 1.2515 | 0.463 |
| 2 | 256 | 0.05 | 0.5 | N | 6.332 | 2.7642 | 0.589 | 1.0207 | 1.0638 | 0.437 |
| 2 | 256 | 0.25 | 0.5 | N | 6.513 | 2.6970 | 0.589 | 1.0590 | 1.1154 | 0.414 |
| 2 | 256 | 0.75 | 0.5 | N | 6.854 | 2.5983 | 0.589 | 1.1169 | 1.2259 | 0.379 |
| 2 | 256 | 1.5 | 0.5 | N | 7.057 | 2.6615 | 0.589 | 1.1479 | 1.2834 | 0.377 |
| 2 | 256 | 2.5 | 0.5 | N | 6.709 | 3.0470 | 0.589 | 1.0898 | 1.3552 | 0.454 |
| 2 | 256 | 0.05 | 1.5 | Y | 6.432 | 4.0086 | 0.393 | 1.0122 | 1.0526 | 0.623 |
| 2 | 256 | 0.25 | 1.5 | Y | 7.013 | 4.0478 | 0.393 | 1.0294 | 1.0754 | 0.577 |
| 2 | 256 | 0.75 | 1.5 | Y | 8.354 | 4.1222 | 0.589 | 1.0615 | 1.1182 | 0.493 |
| 2 | 256 | 1.5 | 1.5 | Y | 10.057 | 4.2004 | 0.589 | 1.0879 | 1.1678 | 0.418 |
| 2 | 256 | 2.5 | 1.5 | N | 11.709 | 4.3300 | 0.589 | 1.1197 | 1.3510 | 0.370 |
| 3 | 256 | 0.05 | 0.5 | N | 6.356 | 2.7704 | 0.589 | 1.0218 | 1.0647 | 0.436 |
| 3 | 256 | 0.25 | 0.5 | N | 6.628 | 2.7233 | 0.589 | 1.0640 | 1.1197 | 0.411 |
| 3 | 256 | 0.75 | 0.5 | N | 7.140 | 2.7047 | 0.589 | 1.1431 | 1.3173 | 0.379 |
| 3 | 256 | 1.5 | 0.5 | N | 7.444 | 2.5532 | 1.963 | 1.6771 | 1.8759 | 0.343 |
| 3 | 256 | 2.5 | 0.5 | N | 6.922 | 2.6549 | 1.963 | 1.5978 | 2.6849 | 0.384 |
| 3 | 256 | 0.05 | 1.5 | Y | 6.506 | 4.0119 | 0.393 | 1.0126 | 1.0529 | 0.617 |
| 3 | 256 | 0.25 | 1.5 | Y | 7.378 | 4.0642 | 0.393 | 1.0313 | 1.0769 | 0.551 |
| 3 | 256 | 0.75 | 1.5 | Y | 9.390 | 4.2213 | 0.589 | 1.0765 | 1.1629 | 0.450 |
| 3 | 256 | 1.5 | 1.5 | N | 11.944 | 4.4773 | 1.178 | 1.3847 | 1.5034 | 0.375 |
| 3 | 256 | 2.5 | 1.5 | N | 14.422 | 4.6557 | 0.982 | 1.3727 | 1.9438 | 0.323 |
| 4 | 256 | 0.05 | 0.5 | N | 6.381 | 1.7924 | 0.982 | 1.0470 | 1.0896 | 0.281 |
| 4 | 256 | 0.25 | 0.5 | N | 6.743 | 1.8249 | 0.982 | 1.1609 | 1.2781 | 0.271 |
| 4 | 256 | 0.75 | 0.5 | N | 7.425 | 2.8116 | 0.589 | 1.1788 | 1.3851 | 0.379 |
| 4 | 256 | 1.5 | 0.5 | N | 7.832 | 2.6053 | 1.963 | 1.7023 | 1.9688 | 0.333 |
| 4 | 256 | 2.5 | 0.5 | – | infeasible | | | | | |
| 4 | 256 | 0.05 | 1.5 | N | 6.581 | 4.0401 | 0.393 | 1.0218 | 1.0618 | 0.614 |
| 4 | 256 | 0.25 | 1.5 | N | 7.743 | 4.1910 | 0.589 | 1.0729 | 1.1251 | 0.541 |
| 4 | 256 | 0.75 | 1.5 | Y | 10.425 | 4.3004 | 0.589 | 1.0926 | 1.1940 | 0.412 |
| 4 | 256 | 1.5 | 1.5 | N | 13.832 | 4.4998 | 1.178 | 1.3960 | 1.5500 | 0.325 |
| 4 | 256 | 2.5 | 1.5 | – | infeasible | | | | | |

## 4. What would be needed

A bound that is tight at the hemisphere needs a family of curve families and an admissible
density adapted to it, such as Gromov's average over all antipodal pairs, or `ρ = |∇u|`
itself paired with a lower bound on `∫_γ |∇u|` that uses the interior geometry. A single
boundary-arc family with constant ρ is capped at 3.962 on the round hemisphere.
