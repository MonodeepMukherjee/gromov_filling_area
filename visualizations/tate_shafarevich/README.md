# A Tate–Shafarevich group for fillings

**Outcome.** The conjecture stands, and no universal bound improves. Copying the Tate–Shafarevich idea gives a
new term that raises the area bound of an individual surface with thick handles, here from 4.93 to as much as
20.91. The same computation shows why it cannot settle the conjecture: the term dies as handles get thin.

| Result | Value | Kind of evidence |
| :-- | :-- | :-- |
| Ш of a filling of genus g is ℝ²ᵍ; it vanishes exactly for disks | exact | proof below; algebra in Lean |
| Twisted bound: Area ≥ π²/2 + ⟨a, b⟩ | every oriented filling | proof below; final step in Lean |
| Gain on 16 certified fillings, genus 1–5 | +0.14 to +15.98 | convex optimisation, functions rechecked, floating point |
| Smallest gain over all fillings of a given genus | **0**, so no better universal bound | proof below |
| The boundary loop is never a square in π₁ when g ≥ 1 | exact, all g | **Lean** |

Lean file: [`TateShafarevich`](../../GromovFillingArea/TateShafarevich.lean). Nothing here is refereed.

## 1. The idea

![Local and global](02_local_global.png)

For an elliptic curve, Ш collects curves that have points over ℝ and every ℚₚ but may have none over ℚ. They
look trivial at every place and are not trivial globally. Selmer's cubic is the standard example. That it has no
rational point is Selmer's theorem; our search up to 2000 only agrees with it.

For a filling M, replace places by small discs Uᵢ and points by functions:

> Ш(M) = ker( H¹(M; ℝ) → H¹(∂M; ℝ) × ∏ H¹(Uᵢ; ℝ) ).

A class in Ш is a "function" that is single-valued on every disc and on the rim, but changes by a constant round a
handle. This is an analogy. It is not the Ш of an elliptic curve.

| Arithmetic | Filling |
| :-- | :-- |
| Places of ℚ | small discs, and the rim |
| Class that is trivial at every place | multi-valued function; its jumps are its *periods* |
| Selmer group: local conditions | Selmer body: periods possible with slope at most 1 and given rim values |
| Cassels–Tate pairing, alternating | intersection pairing ⟨a, b⟩ = Σ (aᵢbᵢ′ − aᵢ′bᵢ), alternating |
| Ш = 0: local implies global | disk, where the conjecture is Pu's theorem |

Every disc has H¹ = 0, and the rim bounds M, so both conditions are automatic and Ш(M) = H¹(M; ℝ) = ℝ²ᵍ.

![Multi-valued functions](01_multivalued_functions.png)

## 2. The twisted bound

Take two rim points p, q a quarter turn apart. Let f and h be 1-Lipschitz multi-valued functions with periods
a and b that equal d(p, ·) and d(q, ·) on the rim. Cut M open along its handles and apply Stokes:

> Area(M) ≥ ∫ df∧dh = ∮ f dh + ⟨a, b⟩ = **π²/2 + ⟨a, b⟩**.

The inequality holds because df and dh have length at most 1. Taking f = d(p, ·) and h = d(q, ·) themselves gives a = b = 0,
the known bound π²/2. So the best twist never does worse.

The possible periods form a convex set K, the Selmer body. The best gain is the largest pairing between two of them.

![Selmer bodies](03_selmer_bodies.png)

![Density](04_where_area_is_certified.png)

The 3D pictures use their own, slightly different torus meshes, so their bounds differ a little from the table below.

## 3. What it gives

Test surfaces: a hemisphere with round holes, and a square flat torus glued into each. The side of the square is at
least (2 + π) sin ρ for a mouth of angular radius ρ, so crossing the torus is never a shortcut.

![Bounds](05_bounds.png)

| Surface | Area | π²/2 + best gain | Share of the area |
| :-- | :-: | :-: | :-: |
| genus 1, mouth 0.1 | 6.954 | 4.935 + 0.140 = 5.075 | 73% |
| genus 1, mouth 0.15 | 7.222 | 4.935 + 0.299 = 5.234 | 72% |
| genus 1, mouth 0.2 | 7.593 | 4.935 + 0.509 = 5.444 | 72% |
| genus 1, mouth 0.3 | 8.626 | 4.935 + 1.082 = 6.017 | 70% |
| genus 1, mouth 0.45 | 10.810 | 4.935 + 2.268 = 7.203 | 67% |
| genus 1, mouth 0.6 | 13.499 | 4.935 + 3.650 = 8.585 | 64% |
| genus 1, mouth 0.8 | 17.452 | 4.935 + 5.449 = 10.384 | 60% |
| genus 1, mouth 0.45, side × 1.25 | 13.829 | 4.935 + 4.712 = 9.647 | 70% |
| genus 1, mouth 0.45, side × 1.5 | 17.520 | 4.935 + 7.698 = 12.633 | 72% |
| genus 1, mouth 0.45, side × 2.0 | 26.914 | 4.935 + 15.979 = 20.914 | 78% |
| genus 2, mouth 0.3 | 10.515 | 4.935 + 2.085 = 7.020 | 67% |
| genus 3, mouth 0.3 | 12.308 | 4.935 + 3.050 = 7.984 | 65% |
| genus 4, mouth 0.3 | 14.183 | 4.935 + 4.155 = 9.089 | 64% |
| genus 5, mouth 0.3 | 15.995 | 4.935 + 5.076 = 10.011 | 63% |

- **Thick handles are seen.** From a mouth of about 0.31 on, the twisted bound for that surface is above 6.029, the best bound
  known here for all oriented fillings. The disk part alone would never notice the handle.
- **It is not tight.** It certifies 60–78% of the true area in these examples.
- **A test for counterexamples.** An oriented filling with area below 2π must have ⟨a, b⟩ < 2π − π²/2 ≈ 1.348 for every
  pair of anchors a quarter turn apart. So its handles must be thin in this sense.

## 4. Why it cannot settle the conjecture

Every period is at most the length of a loop that measures it. On these surfaces that is the side s of the square, so
⟨a, b⟩ ≤ 2gs² (Lean: `abs_pairing_le`). Let the mouths shrink with s = (2 + π) sin ρ. The surfaces stay fillings
of genus g, and the gain tends to 0. The smallest gain in each genus is therefore 0.

The same holds if period pairings are added to any other bound that is valid for all fillings, the 6.029 included.
A counterexample could hide in thin handles, which is where Ш is nonzero but its pairing is tiny.

## 5. The boundary loop is not a square

The rim is the product of commutators [a₁, b₁]⋯[a_g, b_g]. In every abelian group it becomes 1, which is a square. Yet for
g ≥ 1 it is not a square in π₁. A group of order 64, the Heisenberg group over ℤ/4, shows this:

> (x, y, z)² = (2x, 2y, 2z + xy). For this to be (0, 0, 1), x and y must be even, and then 2z + xy is even.

Over ℤ/n the commutator [a, b] fails to be a square exactly when 4 divides n (checked for n ≤ 64).

**This corrected the documentation.** The README and write-up said that milestone M5 assumes the boundary is "a square in
π₁". That would exclude every oriented surface with handles. The Lean theorem assumes a *product of squares*, which always
holds, so the theorem is fine. The two descriptions have been fixed.

## Models

![Rotation](06_rotation.webp)

[`models/`](models) has genus 1 and genus 3 as GLB, coloured by the function (`_f`) and by the certified density (`_density`).
Shapes in space show topology only. The metric used in the computation is flat on each triangle.

## Limits

- **Fillings.** Every edge off the rim is stretched by 2.7–6.2%, because flat triangles bend the rim inwards. For every rim corner, a
  1-Lipschitz function then shows that it has no shortcut to any rim point, up to a relative error of 2·10⁻⁵. Two points
  that both lie inside rim edges are not covered. The stretch also makes areas larger than on the smooth model.
- **Bounds.** For each surface the functions are checked face by face and scaled to slope at most 1, and the integral is
  computed twice. This is floating point, not interval arithmetic. Better twists may exist, since the pairing is
  maximised by a local search.
- **Mesh.** For ρ = 0.45 the best gain is 2.39, 2.27, 2.19 (48, 96 and 128 rim corners; the stretch differs too).
- **Orientation.** The bound needs an oriented surface.
- **Lean.** The algebra, the last step of the bound and the square theorem are proved. That Ш(M) is ℝ²ᵍ, the Stokes identity and the
  limit in section 4 are proved on paper only.

## Reproduce

```bash
.venv/bin/python3 scripts/tate_shafarevich/arithmetic.py
```

```bash
python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/tate_shafarevich/run.py
```

The sweep takes about 25 minutes with two workers. Models, then figures (3D figures need OSMesa or a display):

```bash
for g in 1 3; do .venv/bin/python3 scripts/tate_shafarevich/models.py $g; done
```

```bash
for j in hero density spin models; do .venv/bin/python3 scripts/tate_shafarevich/render.py $j; done
```

```bash
.venv/bin/python3 scripts/tate_shafarevich/charts.py dictionary bodies bounds
```

## References

- E. S. Selmer, *The Diophantine equation ax³ + by³ + cz³ = 0*, Acta Math. 85 (1951).
- J. W. S. Cassels, *Arithmetic on curves of genus 1, IV. Proof of the Hauptvermutung*, J. reine angew. Math. 211 (1962).
- M. Gromov, *Filling Riemannian manifolds*, J. Differential Geom. 18 (1983).
- P. M. Pu, *Some inequalities in certain nonorientable Riemannian manifolds*, Pacific J. Math. 2 (1952).
