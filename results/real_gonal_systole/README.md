# Real-gonal conformal systole attack on the filling area conjecture

**Status: numerical evidence plus two elementary propositions. Not a proof of the conjecture.
Nothing here is formalised in Lean.**

## The reformulation
Glue the boundary of a genus-g orientable filling M of the circle of length 2π to itself by the
antipodal map and take the orientation double cover X. Then X is a closed Riemann surface of genus
2g with a fixed-point-free anti-conformal involution τ (an *ovalless real curve*),
Area(X) = 2 Area(M), and d(x, τx) ≥ π for all x. So the conjecture for M follows from

    Area(X) ≥ (4/π) · (min_x d(x, τx))²          (equality on the round sphere).

Pu's inequality is the case g = 0. Bangert, Croke, Ivanov and Katz (GAFA 2005) treat hyperelliptic
X, which covers g = 1. The curves here of genus 4 and 6 are three-sheeted covers of the sphere with
a base-point-free g¹₃, hence **not hyperelliptic**.

With the complex structure fixed, minimising area is a convex (extremal length) problem.
R = minimal area / minimal area of the sphere on the same mesh. The conjecture needs R ≥ 1.

## Two propositions (paper proofs)
**1. Real-gonal Pu inequality.** Let f: X → S² be holomorphic of odd degree d with f∘τ = A∘f,
A antipodal. For a τ-invariant conformal ρ let σ be the sum of ρ over the sheets and
κ = Area(σ)/Area(ρ) ∈ [1, d]. Then Area(X) ≥ (4/π) disp²/κ.
*Proof.* The d lifts of a path w → Aw define a permutation of the fibre over w. As d is odd it has
an odd cycle; chaining the lifts of that cycle, alternately moved by τ, joins some z to τz. So
disp ≤ L_σ(path). Average over great circles as in Pu's proof: Area(σ) ≥ (4/π) disp². κ ≤ d is
Cauchy–Schwarz. ∎
For d = 3 this only gives Area(M) ≥ 2π/3, weaker than the coarea bound π²/2.

**2. The constant is approached when τ swaps two sheets.** For the swapped families,
inf R over the moduli is ≤ 1, in each genus.
*Proof sketch.* Shrink all branch cuts to size ε at fixed centres. Put the round metric on sheet 0.
On sheets 1 and 2 put a logarithmic annulus of width π, ρ = π/(r log(δ/ε)), around every cut mouth;
each costs area 2π³/log(δ/ε). A path x → τx either crosses an annulus (length ≥ π), or uses sheet 0
between antipodal points or antipodal mouths (length ≥ π − O(ε)). Total area → 4π. ∎
The decay is only logarithmic, so no mesh used here gets close to 1.

Whether or not τ keeps the sheets, the pulled-back round metric always gives R ≤ 3.

## Results
Mesh level 3 (642 points per sheet); optimum bracketed to 0.4 % by a feasible metric and a dual bound.

| X genus (filling genus) | τ | curves | R lowest | R highest | κ range |
|---|---|---|---|---|---|
| 2 (1) | keeps sheets | 6 | 2.894 | 2.992 | 2.98–3.00 |
| 4 (2) | keeps sheets | 6 | 2.884 | 2.987 | 2.98–3.00 |
| 6 (3) | keeps sheets | 6 | 2.871 | 2.984 | 2.98–3.00 |
| 2 (1) | swaps two sheets | 6 | 1.816 | 2.452 | 2.37–2.83 |
| 4 (2) | swaps two sheets | 40 | 1.861 | 2.663 | 2.42–2.90 |
| 6 (3) | swaps two sheets | 6 | 2.290 | 2.861 | 2.73–2.97 |


- No curve falls below R = 1; the smallest level-3 value is 1.816 (g2tw_s00, genus 2).
- τ keeping sheets: R stays between 2.86 and 3, i.e. the round pull-back is nearly optimal.
- τ swapping two sheets: R falls steadily as branch points pinch (2.52 → 1.86 in fig. 5), as
  proposition 2 predicts. The metric piles up around the cut joining the swapped sheets (fig. 1).

### Mesh check (level 4, 2562 points per sheet)
| curve | R, level 3 | R, level 4 (lower–upper) |
|---|---|---|
| g4tw_degen_L01 | 1.861 | 1.927–1.941 |
| g2tw_s00 | 1.816 | 1.867–1.878 |
| g4_s00 | 2.987 | 2.971–3.033 |
| tightest pinch on level 4 (genus 4, new positions) | – | 1.778–1.789 |

Refining moves R by about 2–4 %, upwards. The `g4_s00` run stopped at its iteration cap (2 % gap).


## Limits
- The brackets are for the *discrete* problem; they are not certified bounds for smooth metrics.
- Branch points sit at face centres, so the shortest cuts (1–2 faces) are poorly resolved.
- 9 real moduli in genus 4 were sampled by a few dozen curves; the descent was 24 steps.
- R ≥ 1 for a filling's double implies the conjecture for it; the converse is not claimed.
- Curves whose g¹₃ are exchanged by τ are not covered.

## Figures (300 dpi)
1. `fig1_extremal_swapped.png`: optimal density, τ swapping sheets 1 and 2
2. `fig2_extremal_kept.png`: optimal density, τ keeping every sheet
3. `fig3_systolic_paths.png`: paths x → τx carrying the lower bound
4. `fig4_moduli.png`: R by family, and against κ
5. `fig5_search.png`: pinching, and the counterexample search
6. `fig6_brackets.png`: convergence of the bounds

Reproduce: `scripts/real_gonal_systole.py --mode calib|sweep|degen|adversary|refine`, then
`scripts/real_gonal_systole_viz.py`.
