# Multi-anchor L^inf_N dual attack, genus 0 vs genus 2 (2026-12-22)

Script: `scripts/linf_anchor_dual_genus2.py` (data: `results/linf_anchor_dual_genus2/`).
Figures: `visualizations/linf_anchor_dual/` (400 dpi PNG and PDF).
Setup: N equally spaced anchors, 128 boundary samples, 10 rings, L-BFGS-B, 4000 iterations.
Genus 2 is the disk with 4 holes glued in pairs by tubes (Euler characteristic -3, checked).

| N | min ‖γ(s)-γ(t)‖∞/d | μ disk | μ genus 2 | tube μ | lift/2π | ∂ g-length/2π | ρ (upper bound) | non-shrinking lift/2π, g0 / g2 |
|---|---|---|---|---|---|---|---|---|
| 8 | 0.750 | 6.522 | 6.529 | 0.000 | 0.909 | 1.414 | 0.870 | 1.201 / 1.207 |
| 12 | 0.833 | 7.038 | 7.037 | 0.000 | 0.951 | 1.414 | 0.906 | 1.159 / 1.159 |
| 16 | 0.877 | 7.299 | 7.301 | 0.000 | 0.976 | 1.414 | 0.926 | 1.138 / 1.140 |
| 24 | 0.917 | 7.571 | 7.576 | 0.001 | 1.007 | 1.414 | 0.947 | 1.123 / 1.122 |
| 32 | 0.939 | 7.714 | 7.713 | 0.000 | 1.026 | 1.414 | 0.956 | 1.122 / 1.120 |

## Findings
1. **An area below 8 is automatic and says nothing about M.** For every finite N the curve
   γ_N is not isometric in ℓ∞_N: chords are shorter than arcs, by up to 25% at N = 8.
   Fillings can use these shortcuts, so every surface we found has μ_H² < 8.
   Distance maps are 1-Lipschitz, so the image area of a filling is at most its own area.
   A small area in ℓ∞_N is therefore only an upper-bound ceiling and implies nothing about
   a Riemannian filling. These are the `a + b/N → 8` ceilings already in REPORT §4.3.
2. **Genus does not help.** The optimiser collapses both handles to zero area
   (tube μ ≈ 0). Genus-2 values match the disk values to within 0.01 at every N.
   There are no double points left to resolve.
3. **The lift back to a Riemannian surface fails.**
   - The cheapest Riemannian metric that dominates the face norms (the John ellipse)
     costs 1 to 4/π times the Hausdorff area per face (fig4).
   - It stretches the boundary by a factor of √2, because the ℓ∞ unit circle is a
     square in the boundary directions.
   - It has boundary shortcuts: ρ = min d_g/d_S¹ < 1.
   - Rescaling to a non-shrinking metric gives area ≥ 1.12·2π at every N.
     This is a lower bound, since ρ is computed from graph distances.
   - The values decrease toward a limit near 1.12, not below 1.
   The raw lift goes below 2π for N ≤ 16 only because its boundary is not isometric,
   so it is not a filling.

**Verdict.** Moving the problem into ℓ∞_N and adding genus produced no candidate below 2π.
The obstruction is the Finsler-to-Riemannian lift and the non-isometry of γ_N, not the
topology.
