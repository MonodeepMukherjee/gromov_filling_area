# Does systolic geometry rule out a genus-3 handle core?

**Verdict: no, not by the argument tested here.** Its arithmetic is right, but several of its
premises are not, and once they are repaired the area bound no longer exceeds the budget.
A different, elementary fact does kill the *flat-collar* design, with no systolic input.

Nothing here is a Lean theorem, and nothing here moves the status of Gromov's conjecture.
Normalisation: the rim has length 2π, and the hemisphere has area 2π.

![Genus-3 filling](00_genus3_model.png)

## 1. The claims, one by one

| Claim tested | Verdict |
| :--- | :--- |
| Loewner: torus has σ = Area/sys² ≥ √3/2, equality for the hexagonal torus | **Correct** |
| Bavard: Klein bottle has σ ≥ 2√2/π | **Correct**, but it concerns a non-orientable surface |
| Loewner / Bavard–Pansu prove σ ≥ √3/2 for any genus-3 core | **Not a theorem.** For arbitrary metrics in genus 3 we know of no proof |
| Nonpositively curved surfaces satisfy σ ≥ 1 (Katz–Sabourau) | **False.** The flat hexagonal torus has σ = 0.866. Their theorem is σ ≥ √3/2 |
| M(3) has sys = 2 arcosh(2+√3), σ = 1.584 | Arithmetic correct. Maximality is Schmutz Schaller's conjecture; Badalov posted a proof as an unrefereed preprint (Dec 2026) |
| σ = 1.584 bounds the core's area | **No.** It is the smallest σ among *hyperbolic* metrics. A core need not be hyperbolic |
| Flat-disk capping keeps the systole | **No.** A chord of the cap can be shorter than the rim arc, by up to 2/π |
| Under σ = √3/2 the core breaks the 2.789 budget | **No.** The bound is 1.578, which is *below* 2.789. Exceeding it needs σ > 1.286 |
| Rays at intermediate angles cut across the collar | True for a flat collar, harmless for a spherical one (§3) |
| A tiny core has a tiny systole | **Correct** (σ is bounded below, so Area → 0 forces nothing large) |

![Systolic ratios](01_systolic_ratios.png)

## 2. The area bound, repaired

Cap the core's boundary (length L) and apply `Area(capped) ≥ σ · sys(capped)²`, with
`sys(core) ≥ c·L`.

* **Flat cap**, area L²/4π. Replacing a chord of the disk by the rim arc stretches it by at
  most π/2, so only `sys(capped) ≥ (2/π) c L` follows.
* **Hemisphere cap**, area L²/2π. It creates no shortcuts, so `sys(capped) ≥ c L`. This gives
  `Area(core) ≥ (σc² − 1/2π) L²`.

At L = 2π cos 1 = 3.395 and c = ½:

| σ used | Valid for the capped surface? | As pasted | Flat cap, correct | Hemisphere cap |
| :--- | :--- | :-: | :-: | :-: |
| ½ (Hebda, Burago–Zalgaller) | always | 0.523 | 0 | 0 |
| ¾ (Gromov, aspherical; quoted from memory) | always | 1.244 | 0 | 0.327 |
| √3/2 (Loewner) | only if nonpositively curved | 1.578 | 0.094 | 0.661 |
| 1.584 (M(3)) | hyperbolic only | 3.647 | 0.933 | 2.730 |

A cap generally introduces curvature along the seam (the hemisphere always introduces positive
curvature), so the Loewner row is an assumption, not a consequence. The last row is an example,
not a bound.

![Area budget](02_area_budget.png)

The 0.996 line is the budget under a spherical collar (below).

The conclusion is very sensitive to c, which is a heuristic: no theorem says a blocking core
needs `sys ≥ L/2`.

![c–σ map](03_c_sigma_map.png)

### The budget itself

The figures 2.789 and r₀ = (π/2) cos 1 were quoted without the construction behind them, and we
could not reproduce them as stated:

* L = 3.395 equals 2π cos 1, a circle of radius cos 1. A flat circle of radius
  r₀ = (π/2) cos 1 has length 5.33.
* If the collar is the spherical band from the rim down to radius cos 1, it uses 2π sin 1, and
  the core gets only **2π(1 − sin 1) = 0.996**. With this budget the pasted bound (1.578) would
  exceed it, while the repaired bound (0.661, even granting Loewner) does not.

## 3. What really decides it: the collar's curvature

On the unit flat disk, a ray entering at angle α from the inward normal reaches radius sin α.
A core of radius cos 1 therefore meets only rays with α ≤ arcsin(cos 1) = 32.7°. Any other ray
is an untouched chord of length 2 cos α, while its ends are π − 2α apart along the rim.
With β = π/2 − α:

> **2 sin β < 2β for every β > 0.** So a flat collar around a core of any radius below 1 has
> shortcuts, whatever the core is: genus, systole and area play no part.

The worst unblocked one saves 2 − 2 sin 1 = 0.317.

![Rays](04_collar_rays.png)
![Shortcut defect](05_shortcut_defect.png)

On a **spherical** collar the rays that miss the core are great semicircles of length exactly π,
so they are not shortcuts, and intermediate angles need no blocking. Since removing the cap can
only lengthen paths inside the collar, a sufficient condition for a counterexample is:

> a genus-3 surface with boundary length 2π cos 1, boundary distances at least those of the
> spherical cap it replaces, and area below 0.996.

This is the original problem again at cap scale. The systolic inequalities above do not exclude
it, and we have not constructed it.

## 4. The model and the counterexample to σ ≥ 1

`models/genus3_filling.ply` (coloured) and `.stl` are a unit hemisphere with three handle
arches. The mesh is checked to have genus 3, one boundary loop, rim length 6.283 and area 7.12,
which is **above** 2π. It illustrates the topology; it is not a candidate counterexample.
Colours: magenta rim, blue collar, green cap, orange handles.

![Hexagonal torus](06_hexagonal_torus.png)

## Sources

* Katz, Sabourau, [Hyperelliptic surfaces are Loewner](https://www.ams.org/proc/2006-134-04/S0002-9939-05-08057-3/)
* Katz, Sabourau, [Nonpositively curved surfaces are Loewner](https://arxiv.org/html/2404.00757v2)
* [Stability of systolic inequalities for the Möbius strip and Klein bottle](https://arxiv.org/html/2502.13715v2) (statement of Bavard's bound)
* Badalov, *Proof of Schmutz Schaller's genus-three systole conjecture*, Figshare preprint,
  doi:10.6084/m9.figshare.35206927

The paper pages could not be opened from the build machine; the statements above rest on search
summaries and standard literature. The values ½ and ¾ were not re-checked.

## Reproduce

```bash
pip install numpy matplotlib scikit-image
python3 scripts/memguard.py --max-gb 3 -- python3 scripts/systolic_core/render.py
```
