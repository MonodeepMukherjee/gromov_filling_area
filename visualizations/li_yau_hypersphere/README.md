# Li–Yau conformal volume and fillings inside hyperspheres

**Question.** Li and Yau bound λ₁ · area of a surface by optimising over the Möbius maps of a round
hypersphere Sⁿ. What does that optimisation give numerically, and what do hyperspheres say about
Gromov's filling area conjecture?

**Answer.**

- Every filling that lies in a round Sⁿ with a great circle as boundary has area ≥ 2π, **for every
  genus and every n**. This is proved in Lean 4 (section 1), and 42 descents agree with it.
- This does **not** settle the conjecture: a general filling need not map to a sphere this way.
- For the conformal classes of the Lawson surfaces, the Li–Yau bound on λ₁ · area is below 16π,
  while the bound for a general surface grows linearly with the genus.
- Li–Yau bounds area from **above** when λ₁ is known, so it gives no lower bound on filling area.

![Great circles piercing a genus-3 filling](04_crofton_linking.png)

## 1. Fillings inside a hypersphere

**Statement.** Let M be a compact surface in the round Sⁿ, or more generally a 1-Lipschitz map
M → Sⁿ, whose boundary goes once around a great circle C. Then area(M) ≥ 2π.

Such an M in Sⁿ is one of Gromov's fillings: distances in M are at least distances in Sⁿ, and those
equal arc length along C. So the boundary has no shortcut.

**Proof.** Write a point of Sⁿ as (u, w), with u in the plane of C and w orthogonal to it.

1. The folding map (u, w) ↦ (u, |w|) goes to the upper hemisphere of S². It is 1-Lipschitz because
   ||w| − |w′|| ≤ |w − w′|, and it fixes C.
2. M cannot be retracted to its boundary, so the image of M must cover the whole hemisphere. If a
   point were missing, pushing away from it would give a retraction.
3. 1-Lipschitz maps do not increase area, and the hemisphere has area 2π. ∎

**Lean.** The statement and this proof are formalised in
[`SphericalFilling.lean`](../../GromovFillingArea/SphericalFilling.lean), with only the three
standard axioms.

| Theorem | Content |
| :--- | :--- |
| `eight_le_muH_of_sphere_map` | `8 ≤ μH[2] M` (area ≥ 2π) for a filling with such a map to the unit sphere of any real inner product space, infinite dimension included |
| `ofSphereMap` | surfaces in a sphere spanning a great circle are fillings: no boundary shortcut |
| `eight_le_muH_of_mem_squares` | the bound when ∂M is a product of squares in π₁(M), the relation satisfied by compact surfaces of every genus |
| `eight_le_muH_hemi` | the bound for the round hemisphere itself |

The Lean theorems assume that relation (or the absence of a retraction) as a hypothesis; they do not
derive it from the classification of surfaces.

**Crofton view.** The picture and the crossing counts below use a second argument, not formalised: a
random great (n−2)-sphere G almost surely links C, so it meets M an odd number of times, and
area(M) = 2π · E[number of points of M ∩ G] ≥ 2π.

I make no claim of novelty for the statement.

**Experiment.** Hemispheres with 0 to 6 handles, randomly deformed in S³, S⁴ and S⁶, then area
descent with the boundary fixed. All triangles are geodesic, so each step is an exact filling.

| Check | Result over 42 runs |
| :--- | :--- |
| Starting area | 1.09 to 3.75 times 2π |
| Final area, genus 0 | 2π to 8 decimal places |
| Final area, genus 1 to 6 | 1.001 to 1.153 times 2π; handles shrink to thin threads |
| Smallest area at any stored step | never below 2π |
| Crossing number with random G | odd in all 252,000 samples |
| 2π × mean crossing number against area | within 2.2 standard errors in every run |

Descents stop at an iteration limit, so final values above 1 are not local minima.

![Descent of fillings](03_filling_descent.png)
![Area against descent step](08_filling_descent_chart.png)
![Animated descent](filling_descent_genus3.gif)

## 2. Lawson surfaces

The conformal volume of a map φ: M → Sⁿ is the largest area of γ∘φ over all Möbius maps γ, which form
a ball |a| < 1. Li–Yau: λ₁ · area ≤ 2 · (conformal volume), for every metric in the conformal class.
For a minimal surface the maximum is at a = 0, so its area bounds the conformal volume of its class.

The surfaces ξ(g,1) are computed by minimising area over one patch and rotating it 4(g+1) times.

| g | area of ξ(g,1) | bound on λ₁ · area in its class | general bound 8π⌊(g+3)/2⌋ | λ₁ on the mesh (expected 2) |
| :-: | :-: | :-: | :-: | :-: |
| 1 | 19.739 (exact: 2π² = 19.739) | 39.48 | 50.27 | 1.9999 |
| 2 | 21.909 | 43.82 | 50.27 | 1.9989 |
| 3 | 22.821 | 45.64 | 75.40 | 1.9974 |
| 4 | 23.324 | 46.65 | 75.40 | 1.9952 |
| 6 | 23.868 | 47.74 | 100.53 | 1.9887 |
| 10 | 24.339 | 48.68 | 150.80 | 1.9681 |
| 20 | 24.74 | 49.5 | 276.46 | 1.8765 |

- From each of 6 starting points per genus, 13 genera, the Möbius search returned to the centre
  (searched up to |a| = 0.8).
- Areas are extrapolated from two meshes. Expect fewer correct digits as g grows: at g = 16 and 20
  the value lies about 0.01 to 0.02 above the known large-g expansion, and the mesh λ₁ drifts below 2.
- These surfaces are hyperelliptic, so a degree-2 map to S² already gives 16π = 50.27 for each class.
  The gain over that is the factor 0.785 (g = 1) to about 0.98 (g = 20).

![Lawson surfaces](01_lawson_gallery.png)
![Möbius images](02_moebius_orbit.png)
![Area landscapes](05_moebius_landscape.png)
![Bounds by genus](07_lawson_bounds.png)
![Rotating genus-4 surface](lawson_genus4_spin.gif)

## 3. Flat tori

Each flat torus has a conformal map to S⁵ built from its three shortest dual vectors. Its largest
Möbius image bounds the conformal volume from above.

- In the region of Montiel and Ros, (x − ½)² + (y − 1)² ≤ ¼, the result matches their formula
  4π²y / (1 + y² + x² − x) to 13 digits.
- For long tori the best Möbius map is off-centre. For rectangular tori this starts between y = 1.38
  and 1.43. There the plain area is no longer a valid bound and the optimised one is needed.
- The Li–Yau inequality holds at every grid point.

![Torus moduli](06_torus_moduli.png)

## 4. 3D models

In [`models/`](models). GitHub shows the `.stl` files as interactive 3D previews. The `.glb` files
carry the colours and open in Blender, Windows 3D Viewer or any glTF viewer.

| Files | Content |
| :--- | :--- |
| `lawson_genus{1,2,3,4,6,9}.glb` | Lawson surfaces, watertight |
| `lawson_genus2.stl`, `lawson_genus4.stl` | the same, for preview or printing |
| `filling_genus{1..4}_start.glb`, `_descending.glb` | fillings before and during descent |
| `filling_genus3_start.stl` | preview; open surface with one boundary circle |

All pictures and models of surfaces in S³ use stereographic projection: angles are true, sizes are not.

## Reproduce

```bash
pip install -r requirements.txt pyvista trimesh
python3 scripts/memguard.py --max-gb 3 -- python3 scripts/li_yau_hypersphere/run.py
python3 scripts/li_yau_hypersphere/charts.py
python3 scripts/li_yau_hypersphere/render.py
python3 -m pytest tests/test_li_yau_hypersphere.py
```

Data: [`results/li_yau_hypersphere/`](../../results/li_yau_hypersphere).

## References

- P. Li, S.-T. Yau, *A new conformal invariant and its applications to the Willmore conjecture and the
  first eigenvalue of compact surfaces*, Invent. Math. 69 (1982).
- S. Montiel, A. Ros, *Minimal immersions of surfaces by the first eigenfunctions and conformal area*,
  Invent. Math. 83 (1986).
- H. B. Lawson, *Complete minimal surfaces in S³*, Ann. of Math. 92 (1970).
- L. Heller, S. Heller, M. Traizet, *Area estimates for high genus Lawson surfaces via DPW* (large-g
  expansion of the area).
