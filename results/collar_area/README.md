# The sharp collar bound near the rim

**Result: every smooth filling, of any genus, satisfies the hemisphere's collar bound 2π sin r for small r,
unless its rim agrees with the hemisphere to infinite order.** How small r must be depends on the
surface. The filling area conjecture for genus ≥ 2 stays open.

This continues [the Voronoi study](../voronoi_ribbon/README.md), which left this bound as the next step.

## Statement

Let M be a compact surface with a smooth Riemannian metric that fills the circle of length 2π without
shortcuts, and A(r) the area within distance r of the rim. Near the rim the metric is
ds² + f(s,θ)² dθ² with s the distance to the rim and f(0,θ) = 1. On the round hemisphere f = cos s.

> **Theorem.** If f(s,θ) − cos s does not vanish to infinite order at s = 0, there is r₀(M) > 0 with
> **A(r) > 2π sin r for 0 < r < r₀.**
>
> If the metric is real-analytic up to the rim, then A(r) ≥ 2π sin r for all small r, and equality means that the
> collar is round.

## Proof

Write f = cos s + u(s) + v(s,θ), where v has mean zero in θ. Let u start at order j with coefficient a,
and v at order k with coefficient g(θ), not constant (j or k may be ∞, not both). Then
A(r) − 2π sin r = 2π ∫₀^r u, so if j is finite and a > 0 the theorem holds
(Lean: `eventually_pos_of_leading`). It remains to exclude a < 0, and j = ∞.

1. *Order 1.* f_s(0,θ) ≥ 0 for all θ, since otherwise pushing a short rim arc inwards shortens it. So if f_s(0,·)
   is not zero, then j = 1 and a > 0. From now on j, k ≥ 2.
2. *Test paths.* On the hemisphere let γ_β be the great semicircle between opposite rim points that reaches depth
   β, given by tan s = tan β sin t, 0 ≤ t ≤ π. Draw it in M starting at the rim point θ₀. Its ends are opposite, so its length is
   at least π for every θ₀. Average over θ₀.
3. *Averaging loss.* The length element √(s'² + f²) exceeds its tangent at f = cos s by at most
   (u+v)²/(2√(s'² + cos² s)) (Lean: `length_le_tangent`), and v averages to zero. So the mean length is
   π + aCβʲ + O(β^(j+1)) + O(β^(2k)), with C = ∫₀^π sinʲ t dt > 0. For j = ∞ the terms in β^j are O(β^N) for every N.
4. *Bending.* Replace s by s − εβ^(k−1) χ(t) g(θ₀+t), where χ ≥ 0 is a bump supported inside (0,π). As k ≥ 2 the path stays in M
   for small ε. Average over θ₀ again:
   - the hemisphere part has no first-order term, because γ_β is a geodesic there;
   - the u part has none either, because g has mean zero;
   - the v part gives −ε k β^(2k−2) ∫ χ sin^(k−1) t dt · mean(g²) to leading order;
   - all second-order terms are at most B ε² β^(2k−2).

   For a small fixed ε this lowers the mean length by cβ^(2k−2), c > 0 (Lean: `exists_bend_gain`). That beats
   the loss O(β^(2k)).
5. *Conclusion.* Suppose a < 0 or j = ∞. If 2k > j, use the paths of step 3: the mean length is
   π − |a|Cβʲ + smaller terms < π. If 2k ≤ j (this includes j = ∞, where k is finite), use the bent paths: the mean length is at most
   π − cβ^(2k−2) + O(β^(2k)) < π. Both contradict step 2 (compare Lean: `leading_coeff_nonneg`). ∎

For an analytic metric, agreement to infinite order means f = cos s near the rim, which is the equality case.

**What the proof does not give.** r₀ depends on M, so there is no bound at a fixed depth for all fillings. At depth π/2 a
uniform bound would be the conjecture itself.

**Status of the evidence.** Lean ([`CollarAsymptotics`](../../GromovFillingArea/CollarAsymptotics.lean), standard axioms only) checks the four
inequalities named above. The coordinates, the averaging and the Taylor expansions are on paper only. Not
refereed; no literature search for priority was made.

## Is a uniform depth plausible? A second-order test

Perturb the hemisphere itself: f = cos s + εg + ε²h. The dangerous g are those that change no semicircle at first
order. They exist: g = cos s · tanᵏ s · cos mθ with k < m and k ≡ m mod 2. For these the second order decides, and avoiding
shortcuts forces the mean of h to repay the shortening. The least cost in collar area is computed for
m = 4, …, 20 waves and seven depths from 0.1 to 1.45, using up to four values of k together.

![Second-order test](../../visualizations/collar_area/01_second_order.png)

- **All 119 cases have positive cost.** The bound is not broken near the hemisphere by any of these bumps.
- Near the rim the gain grows like β² and the averaging loss like β⁶ (left, m = 4, k = 2).
- For m = 4, k = 2 a hand calculation with Hill's equation gives cost × r² → 10/36 as r → 0. The code agrees to 0.2%.
- The cost falls as the number of waves grows, so these numbers give no uniform constant.

This is numerical evidence near one surface, not a proof. It says nothing about fillings far from the hemisphere.

## Reproduce

```
python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/collar_second_order.py   # 10 s
.venv/bin/python3 scripts/collar_second_order_viz.py
.venv/bin/python3 -m pytest tests/test_collar_second_order.py
python3 scripts/verify_and_log.py GromovFillingArea.CollarAsymptotics \
  GromovFillingArea/CollarAsymptotics.lean claude-app
```
