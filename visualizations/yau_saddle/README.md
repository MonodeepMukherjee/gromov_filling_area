# Attacking Yau's eigenvalue conjecture with saddle point optimisation

**Question.** Yau conjectured that every closed embedded minimal surface in the round S³ has first
Laplace eigenvalue λ₁ = 2. Minimal surfaces are exactly the saddle points of area. So: find as many
saddles as possible, and look for one with λ₁ < 2.

**Answer.**

- **No counterexample.** All 105 embedded minimal surfaces computed here, of genus 3 to 5115, have
  λ⊥ > 2, as the conjecture asks (for 40 of them only the critical symmetry class was checked).
- **This proves nothing.** It is numerical evidence on finite meshes, and the conjecture is about
  all surfaces. For reflection surfaces like many of those in section 1, the search results attribute
  λ₁ = 2 to a theorem of Choe and Soret, so they mostly test the code.
- **The bound is approached but not crossed.** Along towers joining great spheres, the gap above 2
  shrinks like 1/genus. This includes a family without mirror symmetry (section 3).
- **Near-counterexamples are cheap.** An embedded surface with mean curvature ‖2H‖ = 8 · 10⁻⁶ (L²)
  can have λ₁ = 1 (section 4). So a proof has to use exact minimality.

![Minimal surfaces over seven polyhedra](01_hopf_fans.png)

## What is measured

On a minimal surface in S³ the four coordinate functions have eigenvalue exactly 2. Let **λ⊥** be the
lowest eigenvalue orthogonal to them and to the constants. The conjecture says λ⊥ ≥ 2.

- The number of directions below 2 is an exact inertia count for the mesh matrices. It is 0 for
  every surface that was assembled as a closed mesh.
- Area, λ⊥ and the Morse index are extrapolated from two meshes, or three where noted.
- The raw λ₁ of a mesh can be slightly below 2, at worst 1.996 at genus 2281. That is mesh error of
  the coordinate functions: it shrinks as the mesh is refined, and λ⊥ is 5.31 there.

![Census](05_census.png)
![All surfaces](03_cabinet.png)

The cabinet shows 65 surfaces. The other 40 are Lawson's towers of section 3. For those, only the
eigenvalue in the symmetry class that approaches 2 was computed, on one symmetry piece, so for them
this is not a full count of the spectrum.

## 1. Mountain passes between mirrors

The mirrors of a finite reflection group cut S³ into congruent tetrahedra. Sweeping a tetrahedron
from one edge to the opposite one, area has a mountain pass, and there sits a minimal disk. Its
mirror images form a closed surface.

| Group | Genus | Area | λ⊥ |
| :--- | :--- | :--- | :--- |
| A₄ (5-cell) | 6, 11, 16 | 28.616, 34.548, 36.055 | 4.670, 5.130, 4.724 |
| B₄ (16-cell) | 17, 41, 57 | 37.601, 49.089, 50.307 | 4.987, 4.995, 4.896 |
| F₄ (24-cell) | 73, 97, 169 | 56.096, 65.333, 67.916 | 5.268, 5.297, 5.274 |
| H₄ (600-cell) | 601, 1681, 2281 | 110.79, 148.56, 150.35 | 5.318, 5.325, 5.314 |
| doubled spheres, 4 to 30 necks | 3 to 29 | 23.379 to 25.128 | 3.876 to 3.987 |

![600-cell surfaces](02_geodes_600_cell.png)
![Mountain pass](04_mountain_pass.png)
![Mountain pass film](mountain_pass.gif)

## 2. Vortices: saddles over saddles

Put N points on S² in balance under logarithmic repulsion and take the Hopf circles over them. A
high-index saddle search finds the balanced configurations. Most of them lead to a minimal surface
of genus (N − 1)².

![Landscape of 8 vortices](10_landscape.png)

**Observation.** The Morse index of the surface is 2N² − N − 2 plus the index of the point
configuration in 25 of 29 cases. I have not found this in the literature, and it is not a theorem.
The exceptions are informative:

- **N = 30 (icosidodecahedron, genus 841):** index 1784, not 1775. Three meshes agree on this limit.
  The configuration has 5 + 4 = 9 weakly stable directions, and area makes exactly as many unstable.
- **N = 7, two cases:** 91 instead of 89 and 90. The energy is nearly flat there.
- **N = 8, one case:** 120 instead of 119. The deciding eigenvalue is within mesh error, so this one
  is undecided.

![Index law](11_index_law.png)
![Eigenfunctions and unstable directions](08_modes.png)

## 3. Towers: where the bound is tightest

k great spheres through one circle can be joined along it by a tower with many periods. In the limit
the spheres carry extra eigenvalues equal to 2, so a small correction decides the sign of λ⊥ − 2.

**Lawson's towers** ξ(m−1, k−1). The margin follows

λ⊥ ≈ 2 + 3(S₂ − S₁)/m,  S_j = Σ_{d=1}^{2k−1} cos(πjd/k) · ln(2 sin(πd/2k)).

For k = 2 this is 2 + 3 ln 2/m; at m = 2048 the computed m(λ⊥ − 2) is 2.0800 and the formula gives
2.0794. The formula is a heuristic derivation of mine, not a proof.

**Helical towers** {Re w(w² − R zᵖ) = 0} have a helicoid along the axis and no mirror symmetry, so the
reflection argument does not apply.

| p | 3 | 5 | 8 | 12 | 16 | 24 | 32 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| genus | 7 | 13 | 22 | 34 | 46 | 70 | 94 |
| λ⊥ | 3.773 | 2.886 | 2.493 | 2.310 | 2.227 | 2.149 | 2.113 |
| p(λ⊥ − 2) | 5.32 | 4.43 | 3.95 | 3.72 | 3.63 | 3.58 | 3.60 |

The last row levels off near 3.6, which is positive, so λ⊥ reaches 2 only in the limit. Up to p = 5 an
independent method without symmetry gives the same values to three digits.

![Helical towers](12_helical_towers.png)
![Margins of the towers](07_towers.png)

## 4. The price of breaking the bound

Pinching the necks of a doubled sphere pushes λ₁ below 2, but the surface stops being minimal. The
least ‖2H‖ falls exponentially with the number of necks N:

‖2H‖ ≈ 2√(8π) τ x e^{−x},  x = N(2 − λ₁)/(4λ₁),  τ = neck radius.

| Necks | 6 | 12 | 20 | 30 |
| :--- | :--- | :--- | :--- | :--- |
| least ‖2H‖ for λ₁ = 1 | 0.606 | 0.042 | 0.0010 | 0.0000079 |

The formula is again heuristic; computed values are 0.89 to 0.99 of it.

![Price](06_price_of_a_violation.png)
![Pinching necks](pinching_necks.gif)

## Checks

- **It can find violations.** Lawson's immersed tori cross themselves, and the code finds the 5 to 19
  eigenvalues below 2 that Penskoi's formula predicts.
- **The index is right where a theorem gives it.** For ξ(g,1) it returns 2g + 3 for g = 2 to 12.
- **Overlaps agree.** Several surfaces were built by two or three independent methods.

![Immersed controls](09_immersed_controls.png)

## What is proved in Lean

The numerical census cannot be turned into a proof by formalising it. These statements around it are
proved in Lean 4, with only the three standard axioms:

| Statement | Lean |
| :--- | :--- |
| The Clifford torus is embedded, minimal, and its first eigenvalue is exactly 2 | [`YauClifford`](../../GromovFillingArea/YauClifford.lean) `clifford_isFirstEigenvalue` |
| Embeddedness is needed: for all m > k ≥ 1 Lawson's torus τ(m, k) is minimal, crosses itself transversally, and has an eigenvalue below 2 | [`YauLawsonTori`](../../GromovFillingArea/YauLawsonTori.lean) `yau_needs_embeddedness` |
| The correction in the tower formula is positive for every k ≥ 2: S₂ − S₁ ≥ k/4, and = ln 2 for k = 2 | [`YauTowerMargin`](../../GromovFillingArea/YauTowerMargin.lean) `towerSum_gap` |
| A Hopf circle meets {Re f = 0} in exactly 2N points or lies inside it | [`YauHopfSurface`](../../GromovFillingArea/YauHopfSurface.lean) `fibre_ncard` |
| One negative direction of L − 2M implies λ₁ ≥ 2 for the mesh | [`YauHopfSurface`](../../GromovFillingArea/YauHopfSurface.lean) `nonneg_of_one_negative_direction` |

Limits of these proofs:

- "Minimal" means: on the unit sphere with ΔX = −2X. That this is minimality is Takahashi's theorem,
  which is not formalised.
- The first eigenvalue is defined as the minimum of energy over mass among C¹ functions with mean zero.
- The tower formula itself stays heuristic. Only the sign of its correction is proved.
- The genus (N − 1)² follows from the 2N points if Euler characteristics add up. Lean takes that
  additivity as a hypothesis.
- Not formalised: the existence, area, λ⊥ and Morse index of the 105 surfaces, the index observation of
  section 2, and the price formula of section 4.

## What failed or is open

- No minimal surface was found for one configuration with N = 7 and three with N = 8. Two of these
  converged on a coarse mesh but not after refinement. That does not show that none exists.
- The Morse index of the 600-cell surfaces and of helical towers with p > 10 is not reported.
  Doubled spheres with 12 or more necks have a Jacobi eigenvalue within 0.002 of the threshold, so
  their recorded index is unsure.
- Helical towers with five spheres need better meshes and are left out.
- A proof of Yau's conjecture was claimed in 2025 ([Zeng](https://arxiv.org/abs/2508.06123)). I found
  no confirmation of it and do not rely on it.

## Films and 3D models

| Loop | Preview | Full size |
| :--- | :--- | :--- |
| Clifford translation, genus 601 | ![](flow_genus_601.gif) | [mp4](flow_genus_601.mp4) |
| Hopf flow, genus 841 | ![](flow_genus_841.gif) | [mp4](flow_genus_841.mp4) |

Also [mountain_pass.mp4](mountain_pass.mp4) and [pinching_necks.mp4](pinching_necks.mp4).
[`models/`](models) holds nine coloured GLB files; three also come as STL. The genus 601 and genus 841
models are cut open, the others are watertight.

## Reproduce

```bash
python3 scripts/memguard.py --max-gb 6 -- python3 scripts/yau_saddle/run.py
python3 scripts/yau_saddle/render.py
python3 scripts/yau_saddle/charts.py
python3 -m pytest tests/test_yau_saddle.py
```

A full run takes roughly an hour and a half on 4 cores. It needs numpy, scipy and numba, and is much
faster with scikit-sparse; the renders need pyvista, pillow, trimesh and ffmpeg.
Results: [`results/yau_saddle`](../../results/yau_saddle).

## References

Mostly known to me from abstracts and search summaries, not from a full reading.

- [Yau's conjecture on the first eigenvalue](https://en.wikipedia.org/wiki/Yau's_conjecture_on_the_first_eigenvalue), overview; [Brendle, survey](https://arxiv.org/pdf/1307.6938)
- [Choe and Soret, first eigenvalue of symmetric minimal surfaces](http://www.lmpt.univ-tours.fr/~soretm/MJeigenvalue1.pdf)
- [Karcher, Pinkall, Sterling, new minimal surfaces in S³](https://projecteuclid.org/journals/journal-of-differential-geometry/volume-28/issue-2/New-minimal-surfaces-in-S3/10.4310/jdg/1214442276.pdf)
- [Bai, Wang, Wang](https://arxiv.org/pdf/1804.05421), the seven polyhedral surfaces of section 2
- [Kapouleas and Wiygul, index 2g + 3](https://arxiv.org/pdf/1904.05812)
- [Penskoi, Lawson tori](https://arxiv.org/pdf/1009.0285)
- [Karpukhin, Kusner, McGrath, Stern](https://arxiv.org/abs/2402.13121)
- [High-index saddle dynamics](https://arxiv.org/pdf/2002.10690)
