# Category theory of isometric fillings

A metric space is a category enriched over `([0,∞], ≥, +)`. There a 1-Lipschitz map is a
functor, `x ↦ d(x, ·)` on the boundary is the Yoneda embedding, and McShane–Whitney extension is
Kan extension. The Lean file is
[`CategoricalFilling.lean`](../../GromovFillingArea/CategoricalFilling.lean).

**This does not prove the conjecture or raise any lower bound.**

## What is kernel-checked

| Theorem | Statement |
| :-- | :-- |
| `Category FillObj` | fillings and boundary-fixing 1-Lipschitz maps form a category |
| `area_le_of_surjective` | a surjective morphism `X → Y` gives `area Y ≤ area X` |
| `dist_toYoneda_boundary` | Yoneda lemma: `d(y x, y ι θ) = d(x, ι θ)` |
| `kuratowski_yonedaImage`, `yonedaReduced_yonedaImage` | `y` is idempotent |
| `gromov_iff_yonedaReduced` | the conjecture holds iff it holds on all Yoneda images |
| `lan_le_iff`, `le_ran_iff` | the Kan extension adjunctions |

## Limits

* The reduction is for `GromovFillingAreaConjecture` as stated in `Basic.lean`. That statement
  ranges over all compact metric fillings, so it asks for more than Gromov's surface conjecture.
  A Yoneda image of a surface need not be a surface.
* `y` is not a functor on this category, so it is not a reflection.
* The mathematics is classical (Lawvere, Isbell, Kuratowski, McShane).

## Figures

Regenerate with `python3 scripts/categorical_figures.py`. Figures 2–5 are numerical
illustrations, not proofs.

![The category of fillings](01_category.png)
![Yoneda embedding](02_yoneda_embedding.png)
![Yoneda defect](03_yoneda_defect.png)
![Anchor shadows](04_anchor_shadows.png)
![Kan extensions](05_kan_extensions.png)
![Bounds](06_bounds.png)
