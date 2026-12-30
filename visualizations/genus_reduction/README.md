# Strategy D: removing handles by surgery and minimisation

**Outcome: the conjecture stays open for genus ≥ 2.** The blueprint has four steps. The first three hold once
repaired. The fourth, "an extremal metric has negative second variation", is, given the first three, equivalent to the open problem itself
(relative Pu, which implies the conjecture), and the reasons offered for it fail in examples.

| Result | Kind of evidence |
| :-- | :-- |
| If handles ever help, then in the first such genus no essential loop is short (Theorem 1) | proof below; arithmetic in Lean |
| In that genus the least area is attained, by a square-integrable density (Theorem 2) | proof below; uniqueness step in Lean |
| Step 4 is equivalent to the conclusion it is meant to prove (section 4) | proof below; order theory in Lean |
| For some other rims a handle does lower the area (Theorem 3) | proof below; final inequality in Lean |

Lean file: [`GenusReductionFloor`](../../GromovFillingArea/GenusReductionFloor.lean), standard axioms only. The geometry
is on paper, not in Lean. Nothing here is refereed, and no literature search for Theorems 1–3 was made, so we claim no novelty.

![Status of the four steps](01_blueprint.png)

## 1. Setup

The rim has length 2π and the hemisphere has area 2π. Glue opposite rim points of a genus g filling M. The result is a
closed surface Σ with χ(Σ) = 1 − 2g. Call a loop of Σ *odd* if it reverses orientation. Every odd loop has
length ≥ π ([proof](../../results/brill_noether/README.md)). Let

> A(g) = least area (infimum) of a genus g filling, B(g) = least area of a metric on Σ with all odd loops ≥ π.

Then B(g) ≤ A(g). We use B because surgery and limits stay inside its class. Known facts:

* B(0) = 2π (Pu) and **B(1) = 2π**. Bangert, Croke, Ivanov and Katz prove the second in exactly this form, as a
  relative Pu inequality for 3RP² ([arXiv:math/0405583](https://arxiv.org/abs/math/0405583)).
* B(g) ≤ B(g − 1), because a thin handle costs almost nothing.

So if the conjecture fails, there is a first genus g ≥ 2 with B(g) < B(g − 1) = 2π (Lean: `exists_first_drop`).
We do not know whether A = B in general: a counterexample for B need not come from a filling.

## 2. Short loops

![Cut and cap](00_surgery.png)

**Theorem 1.** Let Σ have genus parameter g, area a, and all odd loops ≥ π. Then every non-contractible loop of Σ has
length at least min(π, √(π (B(g − 1) − a))).

*Proof.* A shortest non-contractible loop c is simple, since otherwise it splits into two shorter loops. If c is one-sided it
is odd, so ℓ ≥ π. Otherwise cut along c and close both sides with round hemispheres of equator ℓ, each of area ℓ²/2π.

1. *Odd loops stay ≥ π.* Points of the equator are as far apart in the hemisphere as along the equator. So
   a loop through a cap can be moved to the equator without getting longer.
2. *The genus drops.* The Euler characteristics after the cut add up to 3 − 2g. If c does not separate, the new surface has
   g − 1. If c separates, exactly one piece has odd χ = 1 − 2g′. The other has even χ ≤ 0, because c bounds no disc.
   Hence g′ ≤ g − 1 (Lean: `odd_piece_genus_lt`). Keep that piece.

So B(g − 1) ≤ a + ℓ²/π (Lean: `loop_floor`). The seams need the usual smoothing. ∎

Three remarks on the blueprint:

* It rejects flat caps for the right reason: they shorten arcs by up to 36% (Lean: `flat_cap_chord_lt`).
* The threshold is *sufficient* for a contradiction, not "if and only if".
* The threshold is small. Oriented fillings have area ≥ [6.0289](../polyhedral/README.md), so for a filling it is at most **0.894**, and it tends to
  0 as the area approaches 2π.

![Threshold](02_threshold.png)

## 3. An optimal surface exists

**Theorem 2.** If B(g) < B(g − 1), then B(g) is attained: some conformal class on Σ carries an L² density ρ with ∫ρ² = B(g)
and ∫_γ ρ ≥ π for all odd loops γ outside a family of modulus zero. In its conformal class ρ is unique.

*Proof.*

1. *No pinching.* Put δ = B(g − 1) − B(g). Along a minimising sequence Theorem 1 bounds all non-contractible loops below by some
   s > 0. An annulus round such a loop has modulus at most area/s². The collar lemma then bounds all
   hyperbolic lengths below, on Σ and on its orientation double cover. By Mumford's criterion the conformal classes stay in a compact
   part of moduli space. The [throat estimate](../throats/README.md) gives the better bound: modulus ≤ ln(B(g − 1)/δ)/π.
2. *One conformal class.* Pass to a convergent subsequence and pull the densities back by diffeomorphisms of dilatation
   K → 1, stretching each density by the norm of the derivative. Lengths do not drop and areas grow by at most the factor K.
3. *Limit.* Take a weak L² limit. By Mazur's lemma, convex combinations converge strongly. By Fuglede's lemma, a subsequence of their
   integrals converges along all curves outside a family of modulus zero. So the limit ρ is admissible and ∫ρ² ≤ B(g).
4. *No loss.* Conversely let ρ be admissible in this weak sense, and ε > 0. Add a small L² function that is infinite on the exceptional
   family, add ε, and pass to a lower semicontinuous majorant (Vitali–Carathéodory). This is an increasing limit of continuous densities.
   Their shortest odd loops have bounded length, so by Arzelà–Ascoli the least length tends to at least π. So ∫ρ² ≥ B(g).
5. *Uniqueness.* A closed convex set in a Hilbert space has one element of least norm (Lean: `exists_unique_least_density`). ∎

What the blueprint claims beyond this is not established:

| Claim | Verdict |
| :-- | :-- |
| The double cover has systole π | **False.** Only odd loops are ≥ π. Handle loops can be [arbitrarily short](../../results/brill_noether/README.md) |
| The extremal metric is smooth | **Not proved.** We get an L² density |
| Every point lies on a shortest loop, and the directions balance | Correct *if* the metric is smooth: otherwise a small change lowers the area |
| By Calabi, an extremal metric is flat with cone points, made of strips | **False.** The round hemisphere is extremal in genus 0 and has curvature 1 |
| The distance map to ℓ∞ᴺ sends a minimiser to an area-minimising surface | **Fails numerically for the hemisphere**: with six points its image has area 4.7294, but a surface of area 4.7075 has [the same boundary](../tight_span/README.md) |

## 4. Why the last step is the whole problem

Step 4 says: if all essential loops are longer than the threshold, then some change of conformal class lowers the area.

* **Its hypothesis is empty.** By Theorem 1 it holds for every surface with area below B(g − 1).
* **Its conclusion contradicts minimality.** At the optimal class of Theorem 2 no direction lowers the area. So Step 4 can
  only mean that no such class exists, and by Theorem 2 this is the statement B(g) = B(g − 1).

So for all g ≥ 2, Step 4 is equivalent to "B(g) = 2π for every g" (Lean: `no_drop_iff_const`). It needs an independent
computation of the second variation, and the blueprint gives none. Two examples show that its ingredients do not suffice.

**Flat strips can be stable.** The least area of a torus with shortest loop 1, as a function of the conformal class, has a strict minimum √3/2 at the
hexagonal torus (Loewner; Lean: `loewner_strip`). That torus consists of three flat bands with balanced
directions. Sliding or twisting them raises the area in every direction, with slope at least 0.5.

![Webs](04_webs.png)

**For another rim, handles do help.** Let T_ε be the unit flat torus minus an open square of side 1 − ε, with its rim and its own
rim distances. It has genus 1 and area 2ε − ε².

**Theorem 3.** Every disc whose rim distances are at least those of T_ε has area at least (1 − ε)²/36. So for ε < 0.0136 the genus 1
filling is cheaper than every disc.

![A handle that helps](03_handle_helps.png)

*Proof.*

1. Collapse T_ε across its two strips to a figure eight G with loops of length L = 1 − ε. This is 1-Lipschitz, and the rim goes to
   the commutator aba⁻¹b⁻¹, which is not trivial in π₁(G).
2. Let D be such a disc. The rim map ∂D → G is 1-Lipschitz. Embed G in ℓ∞(G) and extend to a 1-Lipschitz map F: D → ℓ∞(G)
   (McShane, coordinate by coordinate).
3. Let r = L/6. *The commutator is not trivial in the r-neighbourhood N of G.* Balls in ℓ∞ have a common point as soon as they
   meet in pairs, and their intersections are convex. So N has the homotopy type of the complex whose simplices are the finite sets in G with
   mutual distances below 2r = L/3. A triangle of such points has perimeter below L, so it is contractible in G. Hence
   π₁(N) maps to π₁(G), and the commutator survives.
4. Let u be the distance from F to G; it vanishes on the rim. For t < r suppose the curves of {u = t} have total length below 2(r − t). Each image loop
   lies in a ball of radius r − t round one of its points, which has distance t from G. So it can be coned off inside
   N, and the rim would be trivial in N. This contradicts step 3.
5. By the coarea inequality, area(D) ≥ ∫₀ʳ 2(r − t) dt = r² = (1 − ε)²/36 (Lean: `coarea_floor`, `one_holed_torus_beats_disc`). ∎

Induction, surgery and the threshold work for this rim too, yet the genus cannot be reduced for free. So a proof of Step 4
must use that the rim is a round circle beyond the value B(g − 1) = 2π.

**Parity matters as well.** For Klein bottles, where χ is even, the analogue is false. A flat one of size π × ε has all odd loops
≥ π and area πε. BCIK note that their conjecture fails in odd genus. Here parity enters only through the surgery in Theorem 1.

## What is left

A counterexample can be assumed optimal, with its conformal class in a known compact set depending on δ. Two targets follow:

* *Regularity.* Show that ρ is continuous. Then shortest loops through every point, with balanced directions, become available.
* *Use of the round rim.* Find an inequality for balanced webs of odd loops that fails for the rim of Theorem 3.

## Reproduce

```bash
python3 scripts/genus_reduction/model.py                # results/genus_reduction/claims.json
python3 -m pytest tests/test_genus_reduction.py
python3 scripts/genus_reduction/render_charts.py        # charts, 7680 x 4320
python3 scripts/genus_reduction/render_surgery.py       # 3D picture; needs pyvista and libosmesa6
```

The tests check the closed formulas and the example surfaces numerically. They do not test Theorems 1–3 themselves.
