# Curvature in throats: does pinching lower the filling area?

**Outcome: no.** Pinching forces the area back up to 2π. The conjecture stays open for genus ≥ 2,
and any counterexample has to live where the collars are short.

The strategy tested: Gauss–Bonnet makes the total curvature 2π(1 − 2g), so put the negative part
into thin throats or small handles, vary their conformal moduli, and see whether the area needed to
avoid shortcuts drops below 2π.

## 1. A lower bound that becomes sharp under pinching

**Statement.** Let M be a compact orientable Riemannian surface of genus g that fills the circle of
length 2π without shortcuts. Suppose M contains disjoint annuli of conformal modulus at least m
(height / circumference) around g − 1 closed curves that together do not separate M. Then

> **Area(M) ≥ 2π (1 − e^(−πm)).**

If instead one side of each annulus is thrown away whole (a *throat* with all but at most one
handle behind it), the bound is 2π (1 − e^(−2πm)). Neither bound depends on g.

![Bound](01_pinching_bound.png)

**Proof.**

1. *Surgery creates no shortcuts.* Cut M along a closed curve of length L and close each side with
   a round hemisphere of equator L, of area L²/(2π). A path through a cap can be replaced by the
   arc of the cut circle with the same ends, which is no longer. So rim distances do not drop.
2. *Collar area.* In conformal coordinates [−X, X] × S¹ with X = πm, let f(t) be the squared length
   of the level circle. By Cauchy–Schwarz the collar has area at least ∫f / (2π).
3. *Some cut is cheap.* Removing [−s, s] and adding two caps changes the area by at most
   c(s) = (f(s) + f(−s) − ∫₋ₛˢ f) / (2π). Let h(t) = f(t) + f(−t). If every c(s) ≥ V/(2π), then
   h(s) ≥ V + ∫₀ˢ h, so by Grönwall ∫₀^X h ≥ V (e^X − 1). Hence some cut costs at most
   (collar area) / (e^X − 1).
4. *Finish.* Cut all g − 1 annuli at their cheap levels. The result fills the circle with genus 1,
   so its area is at least 2π ([Bangert–Croke–Ivanov–Katz](https://arxiv.org/abs/math/0405583)).
   The collars are disjoint, so the added area is at most Area(M) / (e^X − 1). Therefore
   2π ≤ Area(M) · e^X / (e^X − 1). ∎

**Checked in Lean.** [`ThroatSurgery`](../../GromovFillingArea/ThroatSurgery.lean) proves step 3
(`gronwall_collar`, `exists_cheap_cut`, `exists_cheap_cap`) and the bookkeeping of step 4
(`area_ge_of_cuts`), with only the three standard axioms. Steps 1 and 2 and the genus-1 theorem
are **not** formalised; in Lean they are hypotheses. The capped surface has seams, so the proof
also uses the usual smoothing argument. Nothing here is refereed.

**Novelty.** A short web search found no statement of this bound. Surgery along short curves is a
standard idea, and the papers closest to it could not be opened from the working environment, so
treat priority as unknown.

**In Teichmüller terms.** Take the hyperbolic metric with geodesic boundary in the conformal class
of M. If the g − 1 curves have geodesic length at most ℓ, the collar lemma gives disjoint collars
of modulus m(ℓ) = (2/ℓ) arctan(1/sinh(ℓ/2)). So ℓ = 1 already gives 99.89% of 2π. Below ℓ = 1.748
the bound beats this repository's [every-surface bound of 94.17%](../directions/README.md).

**What it rules out.** A filling with area (1 − δ)·2π cannot have such annuli of modulus above
ln(1/δ)/π. Degenerating moduli is therefore not a route to a counterexample with a fixed gap.

## 2. The worst possible collar

![Worst collar](02_worst_collar.png)

A linear program that knows nothing of Grönwall recovers the constants e^(πm) − 1 and
e^(2πm) − 1. The extremal profile f = ½ e^|t| is two flat cones of angle π joined at the waist.
This shows step 3 is sharp. It does not show that the area bound is attained by a surface.

## 3. Concentrated curvature, built explicitly

Small arch handles on the hemisphere, obtained as a smooth union of the unit ball and half-buried
tori. The surface stays outside the open ball, so radial projection is 1-Lipschitz: each one is a
genuine filling.

![Surfaces](03_concentrated_curvature.png)

![Gauss-Bonnet](04_gauss_bonnet.png)

The computed total curvature equals 2π(1 − 2g) while the area above 2π falls like s². So
Gauss–Bonnet puts no lower bound on the extra area: any amount of negative curvature fits in a
region of area close to zero. These surfaces approach 2π from above.

## 4. Throats that remove area

Cut 2g discs of radius ε from the hemisphere and join them by flat necks of length h. Then glue a
flat collar to the rim, just tall enough to remove every shortcut, and minimise the total area
over positions, neck lengths and twists (differential evolution).

![Search](05_shortcut_search.png)

| mouth radius ε | genus 1 | genus 2 | genus 3 |
| :-: | :-: | :-: | :-: |
| 0.05 | +0.59% | | |
| 0.10 | +2.4% | +5.4% | +8.5% |
| 0.20 | +9.3% | +19% | +37% |
| 0.30 | +21% | | |

Area above 2π of the best filling found. In every run the area saved by the discs is smaller than
the cost of removing the shortcuts, and zero-length necks are far worse than necks just long
enough to be harmless. The dashed floors are 2π − g(2π sin ε)²/π, from cutting every neck.

**Limits.** Distances come from a visibility graph sampled on the rim and the mouths, which can
underestimate the repair needed. The search is small and covers one family: round mouths, flat
necks, and a uniform rim collar. It is evidence, not a proof.

## What is left

A counterexample with genus g ≥ 2 has to keep its conformal type away from the pinched part of
moduli space. The natural next targets are thick surfaces (no short curves), and a version of
step 3 for Y-shaped throats, where no annulus is available.

## Reproduce

```bash
python3 scripts/memguard.py --max-gb 3 -- python3 scripts/throats/t01_collar_profile.py
python3 scripts/memguard.py --max-gb 3 -- python3 scripts/throats/t02_concentrated_handles.py
python3 scripts/memguard.py --max-gb 3 -- python3 scripts/throats/t03_shortcut_search.py --iters 60
python3 scripts/throats/render.py
```

Needs numpy, scipy, matplotlib and scikit-image. Raw data is in
[`results/throats`](../../results/throats).
