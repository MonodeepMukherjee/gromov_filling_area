# Fox–Artin horn against Gromov's 2π

**Outcome: neutral.** Wild embedding gives neither a counterexample nor a better lower bound.
The filling area conjecture stays open for genus ≥ 2. Nothing here is formalised in Lean.

![Wild filling](01_fox_artin_filling.png)
![Analysis](02_fox_artin_analysis.png)

## Construction

The one-ended Fox–Artin arc is an infinite chain stitch shrinking to a point `p` (factor 0.74
per stitch). Its tapered tube, closed by `p`, is a disc. Cut a cap of angular radius ρ at the
pole of the unit hemisphere, with sin ρ = tube radius, and glue the tube in, with a straight
round collar of length at least ρ first. The result `W_s` (s = horn scale) is a disc in R³.

## What is proved (by hand)

1. **`W_s` is an isometric filling and Area(W_s) ≥ 2π.** Send the collar to the cap by
   (θ, t) ↦ (θ, polar angle max(ρ − t, 0)) and the rest of the horn to the pole. The collar metric
   dt² + sin²ρ dθ² dominates dt² + sin²(ρ − t) dθ², so the map `W_s → hemisphere` is 1-Lipschitz,
   onto, and the identity on the boundary. So no boundary shortcut appears and area cannot drop.
2. **Area(W_s) → 2π.** The excess scales like s².
3. **Same for every genus.** Near an interior point of any Riemannian filling `M`, polar circles
   grow with the radius, so the same collapse works on a small disc. Grafting horns onto `M`
   gives areas ≥ Area(M) that tend to Area(M).
4. **The general reason.** Area and boundary distances depend only on the metric of the abstract
   surface. Any metric can be carried by a wild embedding, so the infimum over wildly
   embedded fillings equals the infimum over all fillings of that genus.

## What is computed

| Check | Value |
| :--- | :--- |
| Tube embedded: min distance / sum of radii (sampled) | 1.187 (> 1) |
| Max curvature × tube radius (sampled) | 0.674 (< 1) |
| Horn area at s = 1 | 0.394 |
| Excess area | ≈ 0.396 s² |
| Area at s = 1, as drawn | 1.063 × 2π |
| Area at s = 0.001 | 2π + 4.0 × 10⁻⁷ |

**Wildness certificate.** The crossings of the constructed curve give Wirtinger relations. The
script finds meridian images among the 5-cycles of A₅ that satisfy all of them, repeat every 3
stitches, do not commute, and send the loop around the whole horn to 1 (it contracts past `p`).
So every neighbourhood of `p` has loops with non-commuting images. For a tame end, loops close
enough to `p` have cyclic image, so the arc is wild at `p`. The disc is then wild too: a tame disc
would make the core arc of the horn tame. The crossings are read off numerically. As a control,
the same diagram with the loops unhooked yields no such representation.

## Reproduce

```bash
python3 scripts/fox_artin/fox_artin.py
python3 scripts/fox_artin/fig_fox_artin.py
python3 -m pytest tests/test_fox_artin.py
```

Sources: R. Fox, E. Artin, *Some wild cells and spheres in three-dimensional space*, Ann. of
Math. 49 (1948). The 1.36π bound in the figure is Briggs–Wells, arXiv:2602.17859, as already
quoted in `experiments/render_2026_filling_area_bounds_8k.py`.
