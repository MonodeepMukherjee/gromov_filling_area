# Plan: Busemann–Hausdorff / Holmes–Thompson densities and Finsler fillings

Status (2026-12-12): corrections accepted. PASSED: `PlanarPolarBody` (polar basics, both pullback
bounds), `FinslerAreaDensities` (density defs, density-form pullback bounds). Not in root yet.

## Corrections to the original request (checked by hand)

1. **`π³/8 ≤ HT area` does not follow.** For 1-Lipschitz `q₁, q₂` the covectors
   `a = dq₁, b = dq₂` lie in `B°`, so `conv(±a, ±b) ⊆ B°` and `|det(a,b)| ≤ λ(B°)/2 =
   (π/2)·htDensity`. With `∫|det Dq| ≥ λ(quarterDiamond) = π²/2` this gives **`HT ≥ π`**, and the
   argument is sharp: the sup-norm diamond itself has HT area exactly `π`.
2. **`π³/8 ≤ BH area` is true** by a different pointwise bound. `a, b ∈ B°` puts
   `B ⊆ {x : |⟨a,x⟩| ≤ 1, |⟨b,x⟩| ≤ 1}`, of area `4/|det(a,b)|`, so
   `|det(a,b)| ≤ 4/λ(B) = (4/π)·busemannDensity`. This is the BH form of the repo's
   `gromov_universal_pi_sq_div_two_bound` (`μH[2] ≥ π²/2`). No Santaló is needed.
3. **`14ζ(3)/π ≤ HT` for all Finsler fillings is not provable here.** The repo's
   `14ζ(3)/π` bound is itself conditional (`FourierJordanData`). The HT comass of any pair
   calibration is at least the Riemannian one, so the transfer loses a factor. The Finsler (HT)
   FAC is open for orientable genus `≥ 1` (Cossarini), and that open statement would imply the claim.
4. **Wallsystem normalization.** Each crossing becomes an `ℓ¹` square cell of side `ε`. With
   `2n` wall endpoints and boundary length `2π`, `ε = π/n`. The `ℓ¹` ball has `B° = [-1,1]²`, so
   `htDensity = 4/π`, and **HT area = `4πC/n²`** (not `πC/n²`). The hemisphere count
   `C = n(n−1)/2` gives `2π(n−1)/n → 2π`. Splitting each cell over its 4 corner regions gives
   per-vertex mass `π/n²`, which is likely where `π/n²` came from. The exact version
   normalized to the hemisphere is `4πC/(n(n−1))`, not `2πC/(n(n−1))`.

## Module layout (new files only; another session edits the root file concurrently)

- `PlanarPolarBody.lean`: `polar B = {v | ∀ u ∈ B, |u 0 * v 0 + u 1 * v 1| ≤ 1}`,
  `IsUnitBall` (compact, convex, `-B = B`, nonempty interior ⇒ `0 ∈ interior`), and the
  volumes of the disk (`π`, via `Complex.volume_preserving_equiv_pi`), square (`4`) and diamond
  (`2`, image of the square under `(s,t) ↦ ((s+t)/2, (s−t)/2)`). Also the polars square ↔ diamond
  and disk ↔ disk, and both pullback bounds: (1) the diamond `conv(±a,±b) =
  seg((a+b)/2) + seg((a−b)/2)`, area `2|det|` via `Zonotope.volume_zono`; (2) the parallelogram
  containment above.
- `PlanarMahler.lean` proves `8 ≤ λ(B) λ(B°)`.
- `PrekopaLeindler1D.lean` and `PlanarSantalo.lean` prove `λ(B) λ(B°) ≤ π²`. **Done**, for every set, all in `PlanarSantalo.lean`.
- `FinslerAreaDensities.lean`: `busemannDensity B = π / λ(B)` and
  `holmesThompsonDensity B = λ(B°)/π`, with the example values (disk 1/1, square π/4 and 2/π,
  `ℓ¹` ball π/2 and 4/π), `(8/π²)·BH ≤ HT ≤ BH`, and both pullback inequalities.
- `HolmesThompsonFilling.lean`: `FinslerSurfaceFilling`, `HT ≥ π`, `BH ≥ π³/8`, `BH ≥ HT`, the
  `μH[2] ≥ π²/2` re-export and the wallsystem cell bridge to `DiscreteGraphFilling`.

## Mahler (2D, symmetric): `8 ≤ λ(B)λ(B°)`

1. Pick `a, b ∈ B` maximizing `det(a,b)` (`IsCompact.exists_isMaxOn` on `B ×ˢ B`); then `D₀ > 0`
   (`εe₁, εe₂ ∈ B`). By symmetry `|det(x,b)|, |det(a,x)| ≤ D₀` on `B`.
2. Let `P(s,t) = s a + t b` and `K = P⁻¹' B`. Then `e₁, e₂ ∈ K ⊆ [-1,1]²`, and
   `B° = (Pᵀ)⁻¹' K°` (Cramer for surjectivity). `addHaar_preimage_linearMap` gives
   `λ(B)λ(B°) = λ(K)λ(K°)`.
3. Quadrant lemma. Let `L ⊆ [0,1]²` be compact and convex with `0, e₁, e₂ ∈ L`, and
   `L* = {y ≥ 0 | ∀ x ∈ L, ⟨x,y⟩ ≤ 1}`. Take `x*` maximizing `x₀x₁` on `L`; then
   `x₀*x₁* ≥ 1/4`. A first-order argument gives the support line `x₀/x₀* + x₁/x₁* ≤ 2` on `L`,
   so `y* = (1/(2x₀*), 1/(2x₁*)) ∈ L*`. The triangles `tri(e₁,x*) ∪ tri(x*,e₂) ⊆ L` overlap only on
   the line `ℝx*` (`addHaar_submodule`), so `λ(L) ≥ (x₀*+x₁*)/2` and
   `λ(L*) ≥ (x₀*+x₁*)/(4x₀*x₁*)`, hence `λ(L)λ(L*) ≥ 1/2`. For `K` with
   `e₁, e₂ ∈ K ⊆ [-1,1]²`, `K° ∩ Q₁ ⊇ (K ∩ Q₁)*`.
4. Apply step 3 to `K` and to its reflection `(x₀,x₁) ↦ (−x₀,x₁)`. The quadrants are a.e.
   disjoint and `−` preserves `K`, so `λ(K) ≥ 2(a₁+a₂)` and `λ(K°) ≥ 2(b₁+b₂)` with
   `aᵢbᵢ ≥ 1/2`. Then `(a₁+a₂)(b₁+b₂) ≥ 1 + 2√(a₁b₁a₂b₂) ≥ 2`.
   Triangle area: `stdTri` has volume `1/2`, and `tri u v` is its linear image (volume `|det|/2`).

## Blaschke–Santaló (2D, symmetric, compact; convexity not needed): `λ(B)λ(B°) ≤ π²`

1. Steiner symmetral `SB = {(x₀, (t₁−t₂)/2) | (x₀,t₁), (x₀,t₂) ∈ B}`. It is compact (image of a
   compact set) and unconditional (uses `−B = B`).
   - `λ(SB) ≥ λ(B)`: the vertical slice is `½(X − X)`; use 1D BM
     (`BrunnMinkowski.volume_add_le_volume_add`) and Fubini.
   - `λ((SB)°) ≥ λ(B°)`: the horizontal slice satisfies `(SB)°_s ⊇ ½(B°_s + B°_{−s})`, from
     `x₀(y+y')/2 + ts = ½⟨(x₀,t₁),(y,s)⟩ + ½⟨(x₀,t₂),(y',−s)⟩`, with `B°_{−s} = −B°_s`.
     Integrate with `Measure.prod_apply_symm`.
2. For unconditional `C`, `λ(C) ≤ 4 λ(C ∩ Q₁)` by subadditivity and coordinate reflections, and
   `(SB)°` is unconditional too.
3. Quadrant lemma: compact `L, L' ⊆ Q₁` with `⟨x,y⟩ ≤ 1` on `L × L'` satisfy
   `λ(L)λ(L') ≤ (π/4)²`. Take `f(x) = λ(slice L x)` and `g(y) = λ(slice L' y)`; using the slice
   maxima, `f(x)g(y) ≤ 1 − xy`. Set `F(s) = eˢ f(eˢ)` and `H(r) = eʳ√((1−e²ʳ)₊)`; then
   `F(s)G(t) ≤ H((s+t)/2)²`. 1D Prékopa–Leindler (layer cake plus 1D BM, as in
   `BrunnMinkowski.inv_mul_volume_add_le`) gives `∫F ∫G ≤ (∫H)²`. Change variables with
   `lintegral_image_eq_lintegral_abs_deriv_mul` (f = exp), and get `∫H = ∫₀¹ √(1−x²) = π/4` from
   `integral_sqrt_one_sub_sq` plus evenness.

## `FinslerSurfaceFilling` (extends `IsometricFilling M`)

The structure has a finite chart index; open domains `V α` with `φ α` `LipschitzOnWith` there;
measurable pieces `U α ⊆ V α` that are injective with disjoint images covering `M`; a ball field
`ball α u` with `IsUnitBall`; a continuous norm `gauge (ball α u) v`; and the infinitesimal
metric bound `dist (φ α (u + t•v)) (φ α u) ≤ t (gauge (ball α u) v + ε)` for small `t > 0`. The
areas are `∑ α, ∫⁻ u in U α, ofReal(density (ball α u))`.

- If `f` is 1-Lipschitz and `f ∘ φ α` has `HasFDerivAt L` at `u ∈ V α`, then `L ∈ polar`
  (slope limit plus `gauge_le_one_of_mem`).
- For `HT ≥ π`: `quarterDiamond ⊆ range (quarterPairMap F)` (DiamondAreaBound), so `π²/2 ≤
  ∑ λ(Q_α(U α))`. Rademacher (`LipschitzOnWith.ae_differentiableWithinAt_of_mem`) and a measurable
  full-measure `G ⊆ U α` give `addHaar_image_le_lintegral_abs_det_fderiv` on `G`. The null rest
  maps to a null set by `LipschitzOnWith.hausdorffMeasure_image_le` with `hausdorffMeasure_pi_real`.

## Practical notes

- Another session was building `RadialIsothermal` / `MengerMetricBridge`. Free RAM was low.
- Verify each new module alone with `verify_and_log.py`, then add root imports (append only).
