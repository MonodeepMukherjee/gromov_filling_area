# Isospectral surfaces and the filling area conjecture (2026-12-31)

**Answer.** Isospectrality gives no proof route. For the Sunada pairs built here it is a provable
ceiling: the two surfaces have equal area, equal genus, equal boundary length and equal shortcut
factor `δ`, so the conjecture says exactly the same about both. The Steklov spectrum alone gives no
lower bound on the area. Together with the no-shortcut condition it gives one (§6), but for the
spectrum of the hemisphere that bound is only `5.262`, below `2π ≈ 6.283`.

**One positive partial result (§6).** A no-shortcut filling of any genus has
`Area ≥ (π³/6) σ₁`, with `σ₁` its first positive Steklov eigenvalue. So `σ₁ ≥ 12/π² ≈ 1.216` implies
`Area ≥ 2π`. This is proved on paper, not in Lean. The hemisphere itself has `σ₁ = 1` and does not
meet the hypothesis, and neither does any no-shortcut example computed here. We did not check
whether the result is new.

The conjecture stays open for genus `≥ 2`.

Status: §§1–7 are pen-and-paper proofs. §8 lists the parts that are Lean theorems, and §9 the
numerics, which are evidence only.

## 0. Setting

`M` is a compact connected surface with one boundary circle of length `2π`, `d_M` its distance and
`δ(M) = min d_M(x,y) / d_{S¹}(x,y)` over `x ≠ y` in `∂M`. "No-shortcut" means `δ(M) = 1`.
The conjecture says `Area(M) ≥ 2π` when `δ(M) = 1`, and is equivalent to `Area(M) ≥ 2π δ(M)²` for
all `M` (`DeltaLipschitzFilling`).

`G = GL(3, F₂)` has order 168. It acts on the 7 points and on the 7 lines of the Fano plane, with
stabilizers `H₁` and `H₂`.
- Every element fixes as many points as lines. So `H₁, H₂` are almost conjugate (Sunada's condition).
- They are not conjugate: `H₁` fixes a point but no line.
- The incidence matrix `A` commutes with the two actions, and `det A = -24`, so it is invertible.

Base: a disk `D` with `∂D` of length `2π/7`, interior points `b₁, …, b_k` and a homomorphism
`ρ : π₁(D ∖ {b_j}) → G` sending each small loop to an involution and `∂D` to an element `σ` of
order 7. `M₁` and `M₂` are the completed degree-7 covers given by points and by lines.

## 1. Topology: one boundary circle and genus `k - 3`

- `σ` has order 7, so it acts as a 7-cycle on points and on lines. Each `M_i` is connected and
  `∂M_i` is one circle covering `∂D` seven times. Its length is `2π`.
- An involution has cycle type `1³2²` on points, hence on lines, so 5 points of `M_i` lie over each
  `b_j`. Hence `χ(M_i) = 7(1 - k) + 5k = 7 - 2k`. `M_i` is orientable, so `1 - 2g = 7 - 2k` and
  `g = k - 3`. ∎
- `ρ` is onto: a proper subgroup of `G` has no order divisible by 14 (the maximal subgroups are
  `S₄`, `S₄` and `7:3`). So `M₁` and `M₂` are never equivalent as covers of `D`, because `H₁` and
  `H₂` are not conjugate. This holds for every tuple, not only for sampled ones.
- Every `k ≥ 3` occurs: 2352 of the 9261 triples of involutions have a product of order 7, and an
  involution is a product of two commuting involutions, which raises `k` by one.

**Cone points.** If the base has cone angle `α` at `b_j`, then `M_i` has angle `α` at three points
and `2α` at two. So these `M_i` are never smooth. A smooth version: let the base be a one-holed
torus with unbranched monodromy `(X, Y)` generating `G` and `[X, Y]` of order 7 (such pairs exist,
found by enumeration). Then `χ = -7`, which gives smooth pairs of genus 4. Everything below applies
to them.

## 2. Transplantation: Dirichlet, Neumann and Steklov

For `f` on `M₁` and `y ∈ M₂` over a regular point, let `(Tf)(y)` be the sum of `f(x)` over the three
points `x` in the same fibre that are incident to `y`. Incidence is `G`-invariant, so this does not
depend on the path used to label the fibre.

1. Away from the finite set over the `b_j`, `Tf` is locally a sum of `f` composed with isometries.
   So `T` maps finite-energy functions to finite-energy functions there. A finite set has zero
   capacity in dimension 2, so it is removable for `H¹`. Hence `T : H¹(M₁) → H¹(M₂)` is bounded,
   for any cone angles. It respects boundary values, so it maps `H¹₀` to `H¹₀`.
2. `A⁻¹` also commutes with the actions and defines `T⁻¹`. The transpose of `A` defines `T*`.
3. Let `B` be `∫⟨∇f, ∇h⟩`, `∫ f h` or `∫_∂ f h`. Summing over fibres gives
   `B(Tf, h) = B(f, T*h)`, since both sides are `∫_D Σ A(ℓ, p) b(f_p, h_ℓ)`.
4. Let `E(f, φ) = λ m(f, φ)` for all test functions `φ`, with `m` the area or the boundary
   integral. Then `E(Tf, h) = E(f, T*h) = λ m(f, T*h) = λ m(Tf, h)`. So `T` is an isomorphism of
   eigenspaces for the Dirichlet (`H¹₀`), Neumann and Steklov problems. ∎

The same proof works for finite elements on two lifts of one base triangulation, so the discrete
spectra agree exactly. On the boundary `T` is a sum of three rotations, by multiples of `2π/7` that
form a difference set mod 7. It satisfies `Λ₂ T = T Λ₁` for the Dirichlet-to-Neumann operators.

## 3. Heat trace: equal area and boundary length

For a smooth compact surface with boundary, as `t → 0`,

`Tr e^{-tΔ} = Area/(4πt) ∓ L/(8√(πt)) + χ/6 + O(√t)` (`-` Dirichlet, `+` Neumann).

So the Dirichlet spectrum determines `Area`, `L` and `χ`, and so does the Neumann spectrum. Interior
cone points change only the constant term and later ones, so `Area` and `L` are still determined,
but `χ` need not be. For the pairs of §1 no asymptotics are needed: `Area(M_i) = 7 Area(D)`. ∎

**Consequence for the genus.** Two smooth Dirichlet-isospectral fillings, each with one boundary
circle, have the same `χ`. So the known cases (genus 0 and 1) cannot be transferred to an orientable
filling of genus `≥ 2` by smooth isospectrality.

## 4. The shortcut factor is the same for both covers

**Theorem.** Let `M₁, M₂` be the covers of §1, or any two covers of a compact surface with one
boundary circle, given by almost conjugate subgroups of index `n`, for which the boundary acts as an
`n`-cycle on both. For a point `s ∈ ∂D` and `t ∈ ℝ/2π` let `m_i(s, t)` be the minimum of
`d_{M_i}(u, u + t)` over the points `u ∈ ∂M_i` above `s`. Then `m₁ = m₂`. In particular
`δ(M₁) = δ(M₂)`, and `M₁` is no-shortcut exactly when `M₂` is.

*Proof.* Let `ℓ = 2π/n`. Take `u, u + t ∈ ∂M₂`, `ε > 0`, and a path between them of length at most
`d_{M₂}(u, u + t) + ε`. Move it slightly so that it avoids the finite set over the branch points.
Its image in `D` has a holonomy `g ∈ G`: in both covers the lift starting on sheet `x` ends on sheet
`g x`, and all `2n` lifts have the same length. If `g x = σʲ x`, the ends of that lift differ along
the boundary by `t₀ + jℓ`, where `t₀` depends only on the path in `D`. The number of sheets `x` with
`g x = σʲ x` is the number of fixed points of `σ⁻ʲ g`, which is the same in both actions. So some
lift to `M₁` also joins two points that differ by `t`, and `m₁(s, t) ≤ m₂(s, t) + ε`. Let `ε → 0`,
then exchange the roles. For `δ`, minimize `m_i(s, t)/|t|`. ∎

- The covers therefore agree in area, genus, boundary length, all three spectra, `δ` and
  `Area/(2πδ²)`. A lower bound for the area of one is a lower bound for the area of the other.
- The theorem does not say that `d_{M₁} = d_{M₂}` on the boundary. If `δ = 1`, both equal `d_{S¹}`.
  If `δ < 1` they can differ: a small discrete example (one base graph, both lifts) has
  `δ = 0.31240` for both and boundary distances that differ by at least `0.42` for every rotation
  and reflection.
- For isospectral pairs that do not come from such covers, nothing here compares `δ`.
- We did not find this statement in the sources we checked, most of them only as abstracts or
  records (see References). We do not claim it is new.
- The quotient gives a poor bound. If `δ(M) = 1`, then `D` is a no-shortcut disk with boundary
  `2π/7`, so `Area(M) = 7 Area(D) ≥ 7 · 2π/49 = 2π/7`.

## 5. Both cases occur, and the pairs are not isometric

**Collar.** Let `D` end in a flat collar `∂D × [0, h]` with `h ≥ π/2`. The lift is a collar
`S¹ × [0, h]` in `M_i`. A path between boundary points that stays in it is at least as long as its
projection to `∂M_i`. A path that leaves it crosses it twice and has length `≥ 2h ≥ π`. So
`δ(M₁) = δ(M₂) = 1`. But then `Area ≥ 2πh ≥ π² > 2π`. These examples satisfy the conjecture for a
trivial reason and do not test it.

**Thin base.** Shrink the metric away from `∂D`, as in §6. The diameters tend to 0, so `δ → 0`.

**Not isometric.** Put three small bumps in `D`, away from the `b_j`, at `q₁, q₂, q₃` in a small
convex disk, not on one geodesic. Let the curvature have a strict local maximum at each `q_i`, with
three different values that no other local maximum has. Let `F : M₁ → M₂` be an isometry and let `V` be
the lift of the disk around a point over `q₁`.
- `F` maps the lift of each `q_i` in `V` to the lift of `q_i` in `F(V)`. So the induced isometry of
  the disk fixes `q₁, q₂, q₃`, and it is the identity.
- So `p₂ ∘ F = p₁` on `V`. Both sides are local isometries off a finite set, whose complement is
  connected. So they agree everywhere.
- Then `F` is an equivalence of covers, which §1 excludes. ∎

The bumps can be arbitrarily small and can lie outside the collar. So there are non-isometric
no-shortcut pairs of every genus `k - 3 ≥ 0`, and smooth ones of genus 4.

## 6. The Steklov spectrum and the area

**Alone it gives no bound.** Let `φ_ε = 1` within distance `ε` of `∂M`, `φ_ε = ε` beyond `2ε`, and
`ε ≤ φ_ε ≤ 1`, smooth. Put `g_ε = φ_ε² g`.
- In dimension 2 the Dirichlet energy is the same for `g` and `g_ε`, and so are the boundary and its
  length element. So the Steklov spectrum is the same for every `ε`.
- `Area(g_ε) ≤ Area_g{d(·, ∂M) ≤ 2ε} + ε² Area(g) → 0`. Each `g_ε` is a smooth metric. The infimum 0
  is not attained.
- Boundary distances are at most `4ε + ε · C` for a constant `C`, so `δ → 0`.

The area can also be made arbitrarily large, so every positive value occurs. The flat unit disk
(area `π`, `δ = 2/π`) and the hemisphere (area `2π`, `δ = 1`) share the spectrum `0, 1, 1, 2, 2, …`.

**It does not fix the area of no-shortcut fillings either.** If `φ ≥ 1` with `φ = 1` on `∂M`, then
`φ²g` is still no-shortcut and has the same Steklov spectrum, but a larger area.

**With the no-shortcut condition it gives a bound.** Let `0 = σ₀ < σ₁ ≤ σ₂ ≤ …` be the Steklov
spectrum of `M`. Then

`Area(M) ≥ δ(M)² · (8/π) · Σ_{j ≥ 1} (σ_{2j-1} + σ_{2j}) / (2j - 1)⁴ ≥ δ(M)² · (π³/6) · σ₁`.

*Proof.* Let `h` be 1-Lipschitz on `S¹`. Then `δh` is 1-Lipschitz for `d_M` on `∂M`, so it extends
to a 1-Lipschitz function on `M`, of energy `≤ Area(M)`. The harmonic extension has the least
energy, so `δ² ⟨h, Λh⟩ ≤ Area(M)`. Take the triangle wave
`h = Σ_{n odd} (4/(πn²)) cos nθ` and average over its rotations. The mean of `⟨h, Λh⟩` is
`Σ_{n odd} (8/(πn⁴)) (⟨c_n, Λc_n⟩ + ⟨s_n, Λs_n⟩)`, where `c_n, s_n` are the normalized cosine and
sine. These are orthonormal with mean zero, and the weights decrease. By Ky Fan's inequality for
partial sums and summation by parts, the sum is at least the one with `σ₁, σ₂, …` in order. Finally
`σ_j ≥ σ₁` and `Σ_{n odd} n⁻⁴ = π⁴/96`. ∎

- For the hemisphere's spectrum the sum is `5.262`. Using the operator `Λ` itself instead of its
  spectrum gives `14ζ(3)/π ≈ 5.357`, the pair-calibration constant already known in this project.
  So this route has a ceiling below `2π` for that spectrum.
- **Corollary.** Let `M` be a no-shortcut filling of any genus. If `σ₁ ≥ 12/π² ≈ 1.216`, or only
  `σ₁ + σ₂ ≥ π²/4`, then `Area(M) ≥ 2π`.
  - It is proved here on paper, not in Lean, and we did not check whether it is new.
  - The hemisphere has `σ₁ = 1`, so the corollary does not cover the conjectured minimum or
    surfaces close to it.
  - None of our no-shortcut examples meets it. The five collar pairs have `σ₁` between 0.997 and
    1.042 on the finest mesh. The genus 4 thin pair has `σ₁ = 1.71` but `δ = 0.04`, so the corollary
    does not apply to it. We do not know a no-shortcut filling with `σ₁ ≥ 12/π²`.
- Both members of a Sunada pair get the same bound.

## 7. What Dirichlet isospectrality adds to the no-shortcut condition

- **For a general spectrum, nothing beyond §3 is proved.** If `M` is no-shortcut with Dirichlet
  spectrum `S`, the conjecture for `M` is a statement about the leading heat coefficient of `S`. It
  holds for all no-shortcut surfaces with spectrum `S` or for none.
- **An equivalent form.** The conjecture holds for `M` if there are `t_n → 0` with
  `Tr e^{-t_nΔ_M} ≥ Tr e^{-t_nΔ_H}`, with `H` the hemisphere. If `Area(M) > 2π`, that inequality
  holds for all small `t`. This rewrites the conjecture and does not make it easier.
- **For the hemisphere there is rigidity.** A smooth no-shortcut filling with the Dirichlet spectrum
  of the hemisphere is isometric to it. By §3 it has `χ = 1` and area `2π`, so it is a disk that
  attains equality in Pu's theorem. Glue antipodal boundary points to get `RP²` with a Lipschitz
  metric `φ²g₀`, where every projective line has length `≥ π`. Averaging over lines gives mean
  `φ ≥ 1`, hence `Area = ∫φ² ≥ 2π`, with equality only for `φ = 1`. Then `∂M` is a non-contractible
  loop of length `π`, so it is a projective line, and `M` is the hemisphere. This uses the
  known genus 0 case and says nothing about higher genus.

| Statement | Kind |
| :--- | :--- |
| Dirichlet- or Neumann-isospectral ⇒ equal area and boundary length | true, classical |
| Steklov-isospectral ⇒ equal area | **false** (§6) |
| Steklov spectrum alone ⇒ area bound | **false** (§6) |
| Steklov spectrum and no-shortcut ⇒ area bound | true, with ceiling `5.262` for the disk spectrum |
| No-shortcut and `σ₁ ≥ 12/π²` ⇒ `Area ≥ 2π`, any genus | true, on paper (§6); no example known to us |
| Sunada pair ⇒ equal `δ` and equal `Area/(2πδ²)` | true (§4), a **ceiling**: no new information |
| Sunada pair ⇒ equal boundary distances | true if `δ = 1`, false in general |
| Heat-trace comparison with the hemisphere for small `t` | an **equivalent form**, not a route |
| Transfer from genus ≤ 1 to genus ≥ 2 by smooth isospectrality | **impossible** (§3) |

**Open.** The conjecture for genus `≥ 2`. Whether Dirichlet-isospectral fillings that are not Sunada
pairs can have different `δ`. Whether any no-shortcut filling of genus `≥ 2` has
`σ₁ + σ₂ ≥ π²/4`.

## 8. Lean

[`GromovFillingArea/IsospectralFilling.lean`](../GromovFillingArea/IsospectralFilling.lean) passes
with standard axioms only. No surface with a prescribed spectrum is constructed in it.

| Theorem | What is proved | What is assumed or not covered |
| :--- | :--- | :--- |
| `area_eq_of_heatTrace`, `muH_eq_of_isospectral`, `eight_le_muH_iff_of_isospectral` | equal eigenvalue lists give equal areas, so `8 ≤ μH[2]` holds for both or for neither | the leading heat asymptotics are **hypotheses**; the lists are not tied to a Laplacian |
| `sunada_multiplicity`, `AlmostConjugate.measure_fundamentalDomain_eq` | almost conjugate subgroups have equally many invariants in each eigenspace, and fundamental domains of equal measure | finite-dimensional eigenspaces of an abstract operator |
| `Fano.almostConjugate`, `Fano.not_conjugate` | the stabilizers of a point and of a line are almost conjugate and not conjugate | nothing |
| `Fano.exists_sunada_tuple` | for every `n`, `n + 3` involutions with product a 7-cycle on points and on lines, Euler number `1 - 2n`, covers not equivalent over the base | **permutations only**: `coverEuler` is a count of cycles; no surface or metric is built, and non-isometry is not proved |
| `AlmostConjugate.shortcutFactor_eq`, `Fano.shortcutFactor_eq` | the shortcut factor of §4 is the same for both covers | **combinatorial model**: `liftDist` is an infimum over a given set of (holonomy, length) pairs and is not tied to a metric space |
| `steklov_ceiling` | conformal metrics on the unit disk with the boundary length and the Steklov min-max values of the hemisphere, and area below any `ε > 0` | min-max values over `C¹` functions; not identified with the eigenvalues of an operator |
| `flat_disk_shortcut` | the flat disk has shortcut factor `2/π` | nothing |

Paper only: transplantation on surfaces (§2), non-isometry (§5), the Steklov bound with its
corollary (§6), and the rigidity of the hemisphere (§7).

## 9. Numerics

Script: [`scripts/isospectral_attack.py`](../scripts/isospectral_attack.py). Full tables:
[`isospectral_summary.md`](isospectral_summary.md). Data:
[`isospectral_manifolds.json`](isospectral_manifolds.json).

There are 18 pairs: `thin`, `collar` and `near_extremal` in genus 0–4, and `adversarial` in genus
1–3. The spectra use the first 50 eigenvalues of each problem, and each surface is solved separately.

| Kind | `Area/2π` | `δ` (equal for both) | `Area/(2πδ²)` | gap of boundary distances |
| :--- | :---: | :---: | :---: | :---: |
| thin | 0.064–0.080 | 0.040–0.075 | 14.3–40.7 | 0.086–0.343 |
| collar | 1.662–1.676 | 1 | 1.662–1.676 | 0 |
| near extremal | 0.995 | 0.941–0.948 | 1.108–1.124 | 0.003–0.014 |
| adversarial, `T = 2`, `m = 8` | 1.148–1.181 | 0.980 | 1.195–1.230 | 0.000 |

- **Spectra.** `M₁` and `M₂` agree to relative error `7e-13` or better in all three problems. A
  control cover with the same base, area and genus, but without Sunada's condition, differs by
  `5e-4` to `5e-1`.
- **Shortcut factor.** `δ(M₁) = δ(M₂)` to `2e-15`, as §4 says. The gap column is the least difference
  of the two distance matrices over rotations and reflections. For thin pairs it is not zero, so
  `δ` agrees and the distances do not.
- **Hemisphere limit.** Replace a polar cap of the hemisphere, divided by the rotation of order 7,
  by a small branched core. In genus 0, 2 and 4 the ratio falls to 1.013–1.015 for the smallest core.
  On paper the area is `2π + O(ε²)` and `δ = 1 - O(ε)` for a core of size `ε`. So Sunada pairs of
  every genus have ratios as close to 1 as desired.
- **Gordon–Webb–Wolpert drums.** Their Dirichlet and Neumann spectra agree to rounding error, but
  their Steklov spectra differ by up to 23% (`σ₁ = 0.356` and `0.322`). They are **not** Steklov
  isospectral.

### Limits of the numerics

- **No example is smooth.** The metrics are flat triangles times a piecewise linear factor, and the
  branch points are cone points (§1). The smooth genus 4 pairs of §1 were not computed.
- **Distances are upper bounds**, because they are lengths of actual paths. So `δ` is overestimated
  and `Area/(2πδ²)` is underestimated.
- **The value 0.996.** The search for small ratios returned 0.996 once, in genus 0 with `T = 3`, on
  the graph with `m = 4` points per edge that the optimizer used. This is graph error: the same
  metric gives 1.028 at `m = 8`, 1.047 at `m = 16`, and 1.052 at `m = 24`. The last value was
  computed in a separate run and is not in the JSON file. Genus 0 is a proven case.
- **`T = 3` is not settled.** The lower bound for these classes is only 0.980 to 0.994, also for
  genus 2 and 4. So the numerics do not exclude a ratio slightly below 1 there.
- **The adversarial runs are not converged.** Their ratios still grow at `m = 16`. Each run covers
  one conformal class and a coarse space of factors, not all fillings.
- The heat trace recovers the area only to a few percent from these eigenvalues. The equality of
  the areas is exact by construction and does not rest on this.

### Figures

All are 7680 × 4320, made by
[`scripts/render_isospectral_8k.py`](../scripts/render_isospectral_8k.py).
- [Covers](../visualizations/isospectral/01_sunada_transplantation_covers.png): the genus 1 thin
  pair, its gluings and one shortest path on each surface. The layout of the sheets is schematic,
  and drawn lengths are not metric lengths.
- [Spectra](../visualizations/isospectral/02_steklov_laplace_isospectral_spectra.png): the thin pairs,
  with the control cover. The heat trace is for genus 1, and its area is off by -1.9% to +0.3%.
- [Boundary distances](../visualizations/isospectral/03_boundary_rigidity_vs_isospectrality.png): equal
  `δ` for all 18 pairs, and distances that differ for the thin and near extremal ones.
- [Area against `δ` and `σ₁`](../visualizations/isospectral/04_zoll_hemisphere_isospectral_moduli.png):
  all pairs and reference surfaces, with the bound of §6 and the conjectured bound.

### Errors fixed in `analysis/besse_zoll_berger` (2027-01-01)

That analysis uses `(1 + h(cos r))² dr² + sin² r dθ²` with `h` odd.
1. It had `h = ε(x - 0.35x³)`. Then `h(1) = 0.65ε ≠ 0`, so the poles were cone points. It now uses
   `h = ε(x - x³)`, with smooth poles.
2. Its curvature formula was wrong. With `x = cos r` the correct one is
   `K = (1 + h - x h'(x))/(1 + h)³`. The script now checks `∫K = 4π`.
3. It said that these hemispheres are further `2π` extremals. They are not: for `ε > 0` they have no
   shortcuts and area `2π(1 + ε/4) > 2π`. Only the total sphere area is constant, `4π`.
4. Its `λ₁` quotient used a function whose mean is not zero. It now subtracts the mean, which gives an
   upper bound for `λ₁`.
5. Its Berger sphere panel used the eigenvalue 4 for functions lifted from `S²(1/2)`. The correct
   value is 8, so `λ₁ = min(8, 2 + t⁻²)`, with the crossing at `t = 1/√6`.

The JSON reference rows `zoll_repo_*` keep the former `h`, as examples with cone points.

### Other checks

Done for this note, with exact arithmetic unless stated: the group facts of §§0–1; equality of the
displacement counts of §4 for all 168 elements; and, in floating point, one random voltage graph
with 20 vertices, where the Dirichlet, Neumann and Steklov spectra of the two lifts agree to
`6e-14` and `Λ₂T = TΛ₁` to `4e-15`.

## References

The arXiv texts of Gordon–Herbrich–Webb, Girouard–Polterovich and Buser–Conway–Doyle–Semmler were
consulted through an automated reader, for the statements used here. All other entries were checked
only as an abstract or a bibliographic record. No paper was read in full.

- T. Sunada, *Riemannian coverings and isospectral manifolds*, Ann. of Math. 121 (1985), 169–186.
- P. Buser, *Isospectral Riemann surfaces*, Ann. Inst. Fourier 36 (1986), 167–192.
- C. Gordon, D. Webb, S. Wolpert, *One cannot hear the shape of a drum*, Bull. AMS 27 (1992),
  134–138; *Isospectral plane domains and surfaces via Riemannian orbifolds*, Invent. Math. 110
  (1992), 1–22.
- P. Buser, J. Conway, P. Doyle, K.-D. Semmler, *Some planar isospectral domains*, IMRN 1994,
  arXiv:1005.1839. Its first 7-sheeted pair uses `L₃(2)` on points and lines (§4 there).
- C. Gordon, P. Herbrich, D. Webb, *Steklov and Robin isospectral manifolds*, J. Spectr. Theory 11
  (2021), 39–61, arXiv:1808.10741. Theorem 3 is Sunada's theorem for Steklov spectra; Remark 6
  allows fixed points; §4.1.1 has flat surfaces from `GL(3, Z₂)`. So the isospectrality in §2 is
  known.
- A. Girouard, I. Polterovich, *Spectral geometry of the Steklov problem*, J. Spectr. Theory 7
  (2017), 321–359, arXiv:1411.6567. §5.1: conformal invariance. §5.2: the volume is not a Steklov
  invariant.
- A. Girouard, L. Parnovski, I. Polterovich, D. Sher, *The Steklov spectrum of surfaces: asymptotics
  and invariants*, arXiv:1311.5533. The spectrum determines the number and lengths of the boundary
  components.
- T. Arias-Marco et al., *Spectral geometry of the Steklov problem on orbifolds*, arXiv:1609.05142.
  A flat disk is Steklov isospectral to a cone.
- A. Fraser, R. Schoen, *Sharp eigenvalue bounds and minimal surfaces in the ball*, Invent. Math.
  203 (2016), 823–890, arXiv:1209.3789. Background only.
- V. Bangert, C. Croke, S. Ivanov, M. Katz, *Filling area conjecture and ovalless real hyperelliptic
  surfaces*, GAFA 15 (2005), 577–597, arXiv:math/0405583.

Cited from memory or from secondary sources only: H. McKean, I. Singer, *Curvature and the
eigenvalues of the Laplacian*, J. Differential Geom. 1 (1967), 43–69 (record checked, coefficients of
§3 not checked against the text); J. Cheeger, *Spectral geometry of singular Riemannian spaces*
(1983), for the heat expansion with cone points; Pu's theorem; Ky Fan's inequality.
