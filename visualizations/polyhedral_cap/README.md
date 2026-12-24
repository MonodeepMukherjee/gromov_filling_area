# A pyramid in ℓ∞³ is not a counterexample

**Outcome.** The proposed counterexample fails, and no change of size, norm or curve repairs it. The
conjecture stays open.

The proposal fills the square with corners (±π/4, ±π/4, 0) in ℓ∞³ by the pyramid with apex
P = (0, 0, π/4). It claims that the rim is an isometric circle of length 2π, and that the area is
π³/8 ≈ 3.876 < 2π.

| Claim | Verdict |
| :--- | :--- |
| The rim has length 2π | correct |
| Rim distances equal arc lengths, up to π for opposite points | **false**. Every opposite pair is π/2 apart. The rim lies in a ball of radius π/4, so no two of its points can be further apart |
| The faces create no shortcuts | **false**. The path over the apex joins every opposite pair and has length π/2 |
| The slice of the unit ball by the plane of a face has area 2√2 | **false**. It is a rectangle with sides 2 and 2√2, so its area is 4√2 |
| The Busemann–Hausdorff area is π³/8 | **false**. It is π³/16 ≈ 1.938 |
| A smooth ℓp³ version works for large p | **false**. The middles of opposite sides stay π/2 apart for every p |

## Shortcuts

![The path over the apex](01_shortcut.png)

![Rim distances](02_distances.png)

## The pyramid is a flat square

On the pyramid z = π/4 − max(|x|, |y|). This height changes at most as fast as the ℓ∞ distance in the
plane, so dropping z changes no distance. The square is convex, so its straight segments are shortest
paths. The path distance on the pyramid is therefore the ℓ∞ distance, and both readings of the proposal
fail in the same way.

![Flat square](03_flat_square.png)

## Area

![Area](04_area.png)

The repository already proves μH² ≥ π²/2 for every filling
([`DiamondAreaBound`](../../GromovFillingArea/DiamondAreaBound.lean)). For the Busemann–Hausdorff area,
which is (π/4)·μH², this reads π³/8. So the claimed value is exactly the proved floor, and the true value
is half of it.

## Repairs that do not work

**Another size.** Opposite rim points are π apart only if the pyramid is at least twice as large. Its
Busemann–Hausdorff area is then at least π³/4 ≈ 7.752, which is 23% above 2π. Its Holmes–Thompson area at
twice the size is exactly 2π, a tie with the hemisphere.

![Every size](05_rescale.png)

**Another norm or another curve.** No normed space of finite dimension contains an isometric copy of the
circle.

*Proof.* Let f be such a copy. For each t choose a linear function φₜ of norm 1 with
φₜ(f(t + π) − f(t)) = π. By the triangle inequality φₜ(f(s) − f(t)) = d(s, t) for all s. As a function of
s, d(s, t) has kinks only at t and t + π. So the φₜ with 0 < t < π are linearly independent, and the
space has infinite dimension. ∎

![Smoothing and the obstruction](06_repairs.png)

**Another disc.** By Ivanov's theorem no disc with a Finsler metric beats the hemisphere, for the
Holmes–Thompson or the Busemann area. A counterexample needs handles.

## What is in Lean

[`PolyhedralCap`](../../GromovFillingArea/PolyhedralCap.lean) uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

| Theorem | Statement |
| :--- | :--- |
| `not_isometry_circle` | no isometric circle of length 2π in a finite-dimensional normed space |
| `isEmpty_isometricFilling` | so no compact subset of such a space, with the distance of the space, is a filling |
| `capMap_isometry` | the pyramid is isometric to the flat square |
| `dist_le_of_mem_cap` | two points of the pyramid of half side r are at most 2r apart |
| `busemann_area_cap` | (π/4)·μH² = π³/16 for the proposed pyramid |
| `eight_lt_of_no_shortcut` | a pyramid of any size that carries the circle without shortcuts has μH² > 8 |

## Limits

- On other surfaces in ℓ∞ⁿ the path distance can exceed the distance of the space. The Lean
  theorems do not cover them, apart from this pyramid. For discs we rely on Ivanov's theorem, which is
  not formalised here. We cite it from its abstract and did not re-read the proof.
- The value 2π for the Holmes–Thompson area is a computation, not a Lean theorem.

## Reproduce

```bash
python3 scripts/verify_and_log.py GromovFillingArea.PolyhedralCap GromovFillingArea/PolyhedralCap.lean me
```

```bash
.venv/bin/python3 -m pytest tests/test_polyhedral_cap.py
```

```bash
cd scripts/polyhedral_cap
for f in shortcut distances flat_square area rescale repairs; do python3 fig_$f.py; done
```

## References

- S. Ivanov, *Filling minimality of Finslerian 2-discs*, [arXiv:0910.2257](https://arxiv.org/abs/0910.2257).
