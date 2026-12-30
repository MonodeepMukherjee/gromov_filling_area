# The sharp collar bound near the rim

**Result: every smooth filling, of any genus, satisfies the hemisphere's collar bound 2π sin r for small r,
unless its rim agrees with the hemisphere to infinite order.** How small r must be depends on the
surface. For deformations of the hemisphere itself one depth, 0.119, works at second order for all of them
(section "A universal depth"). Among collars with a bounded number of waves this gives a true neighbourhood of
the hemisphere (section "A neighbourhood"). The filling area conjecture for genus ≥ 2 stays open.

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
- The cost falls as the number of waves grows, so these numbers alone give no uniform depth. The next section does.

This is numerical evidence near one surface, not a proof. It says nothing about fillings far from the hemisphere.

## A universal depth for deformations of the hemisphere

> **Theorem 2.** Let r ≤ arctan 0.12 ≈ 0.119. Let f_ε = cos s + εg + ε²h + … be a smooth family of collars of
> depth more than r, all belonging to fillings, with g not identically 0 on s ≤ r. Then A_ε(r) > 2π sin r for all small ε > 0.

The depth is the same for every direction g. How small ε must be depends on the family, so this is
not yet a statement about a neighbourhood of the hemisphere; see the next section.

**Proof.**

1. *First order.* Along the semicircle of tilt β starting at θ₀, lengths change by εI(β,θ₀) ≥ 0. The mean of I over θ₀ depends only on
   the mean of g, and the Abel weights of the [symmetric case](../voronoi_ribbon/README.md) are positive. So either the
   collar area grows at first order, or I = 0 for all β ≤ r. In the second case the mean of g is 0, and each Fourier
   mode is g = cos s · ψ(tan s) e^{imθ}, where ψ is a polynomial with powers k < m, k ≡ m mod 2, k ≥ 1. (This is the known null space of
   the exterior Radon transform; k = 0 is excluded by f = 1 on the rim.)
2. *Second order, exactly.* Put x = tan s. The semicircle is x = B sin t with B = tan β, and s-paths have length element
   √(x'² + (1+x²)(1+εψ)²)/(1+x²). For the bent path x + εξ the ε² term is, with w = ψ(x)cos m(θ₀+t),

   (1+B²)^(−3/2) ∫₀^π [ ½ξ'² − ½ξ² − x'wξ' + ((1+B²)w_x − xw)ξ + ½x'²w² ] dt.

   The terms ½ξ'² − x'wξ' + ½x'²w² form a square, so the averaging loss is absorbed (Lean: `second_variation_square`). Drop −½ξ².
3. *Best bend.* Write φ(sin t) = ψ(B sin t) and let A = cos t · φ e^{imt}, G' = φ'(sin t)e^{imt}, Y' = sin t · φ e^{imt}. Minimising over ξ' with
   mean zero, the mean ε² term is at most a negative multiple of
   E = ‖P(αG + B(A − Y))‖² − B²‖A‖², with α = (1+B²)/B and P the projection off constants. We need E > 0.
4. *Orthogonality.* φ' has degree ≤ m − 3, so A, G and Y are combinations of e^{int} with n odd and positive. These are orthogonal on [0, π].
   In G only n ≥ 3 occurs, so the constants take at most the fraction (4/π²)(π²/8 − 1) < 0.095 of ‖G‖².
5. *Error terms.* Let b_l (|l| ≤ m−3) be the coefficients of φ'(sin t). Then ‖G‖² = πΣ|b_l|²/(m+l)². Those of φ are
   smaller by a factor of about 1/|l|, as cos t · φ' = dφ/dt, and φ(0) = 0 fixes the constant one. In Re⟨G,A⟩ and Re⟨A,Y⟩ the frequencies
   m ± l cancel up to a factor l/m (Lean: `pair_cancel`), which makes up for the missing decay. Cauchy–Schwarz gives, in units of ‖G‖²
   and for every m:

   | term | bound in the proof | largest value found, m ≤ 200 |
   | :-- | :-: | :-: |
   | Re⟨G,A⟩ | 15.3 | 1.001 |
   | Re⟨G,Y⟩ | 8.6 | 0.512 |
   | means of G and A − Y | 4.1 | 0.042 |
   | Re⟨A,Y⟩ | 93 | 0.450 |
   | mean of A − Y, squared | 171 | 0.025 |

6. *Conclusion.* E/‖G‖² ≥ 0.905α² − 56(1+B²) − 357B² > 0 for 0 < B ≤ 0.12 (Lean: `depth_constant`). So mean lengths drop
   at order ε² for every β ≤ r. To avoid shortcuts the mean of h must repay this, and the positive Abel weights
   turn that into extra collar area. ∎

<details><summary>Derivation of the constants in step 5</summary>

Put M = m − |l|, γ² = ‖G‖²/π, c_l = |b_l|/M, N² = Σc_l² ≤ 2γ², and e_l = (c_{l−1}+c_{l+1})/2.

- For l ≠ 0, |φ_l| ≤ 1.5 M e_l/|l|. When φ₀ occurs, l is even and |φ₀| ≤ 1.5 m N (π²/12)^{1/2} ≤ 1.361 m N.
- The coefficients of cos t · φ and sin t · φ are at most M w_l, with w_l = 1.5(e_{l−1}/|l−1| + e_{l+1}/|l+1|), terms with a zero
  denominator omitted, plus 0.907N at l = ±1. Hence ‖w‖ ≤ 4.29N, and ‖l w_l‖ over l > 0 is at most 5.41N.
- Re⟨G,A⟩/π ≤ Σ_{l>0} 2l w_l c_l ≤ 2·5.41·N·N/√2 ≤ 15.3γ².
- Re⟨G,Y⟩/π ≤ Σ c_l w_l ≤ 4.29N² ≤ 8.6γ².
- Re⟨A,Y⟩/π ≤ 2Σ_{l>0} l w_l² ≤ 2·5.41·4.29N² ≤ 93γ².
- |∫(A−Y)| ≤ 4Σ w_l ≤ 29N, since Σ_{l≠0} e_l/|l| ≤ (π²/3)^{1/2}N. Squared and divided by π²: at most 171γ².
- The product of the means of G and A − Y: at most √0.095 · √171 γ² ≤ 4.1γ².
</details>

![Reach of the criterion](../../visualizations/collar_area/02_uniform.png)

The computed reach, taking all bumps with m waves together, falls to about 0.78 at m = 200, far above the proved 0.119. The criterion
ignores −½ξ², so 0.78 is a limit of this argument, not of the collar bound: the test above is positive up to 1.45. The
criterion was checked against the separate finite-element code of that test.

**Status.** Lean ([`CollarUniform`](../../GromovFillingArea/CollarUniform.lean)) checks the three algebraic steps named above. The estimates of steps 1, 4 and 5 are on
paper, not refereed.

## A neighbourhood, for boundedly many waves

> **Theorem 3.** Fix r < arctan 0.12, a depth r₁ > r and a number m₀. There is ε₀ > 0 such that every filling whose collar is
> f = cos s (1 + w) on s ≤ r₁, where w has only θ-frequencies ≤ m₀ and C²-size at most ε₀, satisfies
> **A(r) ≥ 2π sin r**, with equality only if the collar is round up to depth r.

One size ε₀ serves all directions, and the dependence of w on s is arbitrary. ε₀ depends on m₀, r and r₁ and is not computed. A
neighbourhood with no limit on the number of waves is **open**: the gain falls as m grows, and the error estimates below do not keep up.

**Proof.** C denotes constants depending on m₀, r, r₁ only; ε is the C²-size of w; T = ∫₀^r cos s · mean(w) ds, so A(r) − 2π sin r = 2πT.
Only one property of fillings is used: opposite rim points are π apart.

1. *Constant bumps are changes of the angle.* A bump w = g(θ), constant in s and with g(θ+π) = g(θ), disappears under the new angle y with
   dy = (1+g)dθ. The new angle still sends opposite points to opposite points. Choose y so that, for even m ≤ m₀, the
   m-wave part of the new w has no constant term in the splitting of step 2. Areas do not change. Waves above m₀ now appear, but with
   L²-size at most Cε times the rest of w, since the pure g part cancels exactly.
2. *Splitting.* Write the new w as u(s) + q + z + h: the mean; the invisible polynomials of Theorem 2 with powers k ≥ 1; the L²-orthogonal rest
   in frequencies ≤ m₀; the higher waves. Let I denote first-order length changes along semicircles, so I(q) = 0. Let μ > 0 be the Abel weight,
   ∫₀^r μ(β)I_u(β)dβ = T, and put U = ∫u², Z = ∫z², J = ∫μ|I_u|.
3. *Straight paths, each start separately.* I_u(β) + I_{z+h}(β,θ₀) + C∫w² ≥ 0 for all θ₀, where ∫w² is along the path. As I_{z+h} has mean zero in θ₀, this
   bounds the negative part of I_u and the mean of |I_{z+h}|, and so every Fourier coefficient I_m of z:
   J ≤ T + C(U + Z + |q|²) and ∫μ|I_m| ≤ C(J + U + Z + |q|²).
4. *Visible parts pay linearly.* Z ≤ Cε(J + U + Z + |q|²) and U ≤ CεJ. The full proof is in the box below. It uses that u, and the
   odd-m part of z, vanish on the rim. They do: f = 1 on the rim, so there the new w is dθ/dy − 1, which has period π and mean zero.
5. *Bent paths, averaged.* Bend for q as in Theorem 2, but only for β away from 0 and r. Averaging gives T ≥ c|q|² − Cε|q|² − C(U + Z).
   The full proof is in the second box below.
6. *Closing.* The four estimates of steps 3–5 give T ≥ c|q|²/4 and U + Z ≤ T + |q|² for ε ≤ ε₀ (Lean: `absorb`). If T = 0, then q, u and z
   vanish, hence h too, and the collar is round. ∎

<details><summary>Proof of step 4</summary>

Let x = tan s, X = tan r, and I_m(B) = ∫₀^π V(B sin t)e^{imt} dt for a function V on [0, X]. Up to a factor of modulus 2 this is
∫₀^B V(x)T_m(x/B)(B²−x²)^(−1/2) dx. So ∫VG dx = ∫ν I_m dB (up to that factor) if

∫_x^X ν(B) T_m(x/B)(B²−x²)^(−1/2) dB = G(x).

*Explicit solution.* This is the equation of Cormack's inversion of the Radon transform. Put p = r cosh u and X = r cosh a. His solution has the growing
kernel cosh(mu)/sinh u = e^(−mu)/sinh u + U_{m−1}(p/r) (Lean: `kernel_split`). The derivative of the polynomial U_{m−1} has exactly the invisible powers. If G is orthogonal to these on
[0, X], the growing part can be moved to [0, r]:

(π/2) ν(r) = G(X)e^(−ma)/sinh a + mG(r) − ∫₀¹ G(ry)U′_{m−1}(y) dy − ∫_r^X G′(p)e^(−mu)/sinh u dp.

*m ≥ 1.* Compare with μ(r), which lies between multiples of r(X²−r²)^(−1/2). The first term is at most |G(X)| r(X²−r²)^(−1/2). In the last, e^(−mu)/sinh u ≤ C(r/p)^(m+1)
away from p = r, with an integrable singularity there, so it is O(r)‖G′‖. The middle two give O(r)‖G′‖ + G(0)(m − U_{m−1}(1) + U_{m−1}(0)) = O(r)‖G′‖ + G(0)U_{m−1}(0).
Now U_{m−1}(0) is 0 for even m and ±1 for odd m. So **|ν| ≤ Cμ‖G‖_{C¹}, provided G(0) = 0 when m is odd.** Taking G = z gives the claim for Z.

*m = 0.* Here the last term is only O(r log(X/r)). For G = u the logarithm can be removed. Let a_i be the largest value of |u|/x at scale x ~ 2⁻ⁱ.
Integration by parts gives |ν(r)| ≤ Cμ(r)(ε + Σ a_i), summed over the scales above r. Let J_i be the part of J at depths below
scale i. Since u(0) = 0 we have |I_u(β)| ≤ Cεβ, so J_i ≤ min(J, Cε2^(−3i)), and

U ≤ CεJ + C Σ_i a_i min(J, ε2^(−3i)).

As |u′| ≤ ε, a value a_i forces U ≥ c a_i³ 2^(−3i)/ε. So a_i ≤ C(εU)^(1/3) 2ⁱ, the sum is geometric on both sides of 2^(−3i) = J/ε,
and U ≤ CεJ + CU^(1/3)(εJ)^(2/3). Hence U ≤ C′εJ (Lean: `cube_absorb`). ∎

![Where the bound holds](../../visualizations/collar_area/04_inversion.png)

The formula solves the equation to 10⁻¹² in 32 random cases. For odd m without G(0) = 0 the ratio |ν|/μ blows up, so the condition is needed. In 400 random
symmetric profiles over many scales the constant in U ≤ CεJ was at most 0.033 (in units where X = 1).
</details>

<details><summary>Proof of step 5, with the details of step 1 it needs</summary>

*Notation.* x = tan s, B = tan β, D² = 1+B², X = tan r, and paths x = B sin t + ζ(t), θ = y₀ + t. "Mean" is over y₀. The length element is
Λ(x, x′, w) = √(x′² + (1+x²)(1+w)²)/(1+x²), a smooth function near the paths used.

**Step 1 in detail.** Let g be a trigonometric polynomial of degree ≤ m₀ with period π and mean zero. Write w = g + v′ and dy = (1+g)dθ. The total angle
stays 2π. The new w equals (v′/(1+g)) at the old angle. The invisible constant terms of the new w for even m ≤ m₀ are, up to second order, those of w minus
g, so by the implicit function theorem there is one small g that makes them all zero. As v′ has only waves ≤ m₀, the waves
above m₀ of the new w come only from the change of angle and the factor 1/(1+g). Hence ‖h‖ ≤ Cε‖v′‖ ≤ C′ε(‖u‖ + |q| + ‖z‖) in L², for small ε. The C²-size of the
new w is at most Cε.

**The bend.** For τ ≤ B ≤ X − τ let ζ* be the best bend for q in Theorem 2. It is linear in q, a trigonometric polynomial in t and y₀ with waves ≤ m₀ in y₀
and mean zero, smooth in B, and zero at t = 0, π. Take ζ = χ(B)ζ*, with a smooth cut-off χ that is 1 on [2τ, X−2τ] and 0 outside [τ, X−τ].
Then |ζ| ≤ C_τ|q| sin t with |q| ≤ Cε, so for small ε the path stays in the collar, between depth 0 and r₁.

**Expansion.** Along the path w(x) = w(x₀) + w_x(x₀)ζ + O(εζ²), where x₀ = B sin t. Expand Λ to second order. The third-order rest is at most
Cε(|q|² + w(x₀)²), as every variable is O(ε). The terms linear in ζ alone vanish, because x₀ is a geodesic. Up to such errors, length − π is

D⁻¹∫w dt + D⁻³∫[ D²w_xζ + ½ζ′² − ½ζ² − x₀′wζ′ − x₀wζ + ½x₀′²w² ] dt.

**Averaging.** Insert w = u + q + z + h.

- D⁻¹∫w has mean I_u(β).
- Products of ζ with u vanish, as ζ has mean zero. Products of ζ with h vanish, as their waves differ.
- The terms with q and ζ only are the form of Theorem 2. It is convex in ζ, since ∫(ζ′² − ζ²) ≥ 0 for ζ(0) = ζ(π) = 0. So the bend χζ* gives
  at most (1−χ)·(loss without bend) + χ·(value at ζ*) ≤ (1−χ)CB²|q|² − χc_τ|q|² (Lean: `cutoff_convex`).
- ½x₀′²w² adds at most C(u² + z² + h²) and the mixed term qz. With ζz and ζ′z, all mixed terms are at most δ|q|² + C_δz² (Lean: `cross_absorb`).
- One term is left: D⁻¹∫z_xζ. It contains a derivative of z.

**The term with z_x.** Integrate it against μ(B)dB first. In polar coordinates x = B sin t, ρ = B cos t, dB dt = dx dρ/B, it becomes
∫₀^X z_x(x)H(x)dx with

H(x) = ∫ Φ(x,ρ) dρ, Φ = μχζ*/(DB).

The cut-off keeps B ≥ τ, where polar coordinates are smooth. So Φ is smooth with compact support, and |H′| ≤ C_τ|q|. Moreover H(0) = 0,
because ζ* = 0 at t = 0, π, and H(X) = 0, because χ = 0 there. Hence the term is −∫zH′dx, at most C_τ|q|‖z‖ ≤ δ|q|² + C Z. Without the cut-off at
X there would be a boundary term z(X)H(X), which Z does not control.

**Adding up.** Since ends are opposite, the mean of length − π is ≥ 0. Integrate against μ. For functions F of depth,
∫μ(B)∫₀^π F(B sin t)dt dB = ∫F(x)W(x)dx with W bounded: this is the equation that defines μ. So

0 ≤ T − c_τ|q|²∫μχ + C|q|²∫μ(1−χ)B² + δ|q|² + C_δ(U + Z + ‖h‖²) + Cε(|q|² + U + Z + ‖h‖²).

Choose τ small, but not depending on ε: ∫μ(1−χ)B² is O(√τ), and the gain c on the fixed middle range does not get smaller, because the unbent
range [0, τ] ∪ [X−τ, X] only shrinks. Then choose δ small. With ‖h‖² ≤ Cε²(U + |q|² + Z) this is T ≥ c|q|² − Cε|q|² − C(U + Z). ∎

![Remainder](../../visualizations/collar_area/05_step5.png)

For 12 random collars with all four parts, and random bends, the difference between the true mean length and this expansion is of order 2.9–3.4 in the size. The integration by
parts agrees with the direct integral to 5·10⁻⁷ of the size of the integrand.
</details>

> **Correction.** The first version of step 4 claimed |ν| ≤ Cμ‖G‖_{C¹} for every m with no condition on the rim. That is false for odd m, and for m = 0 it misses a
> logarithm. The theorem is unchanged.

**Test at finite size.** Shortest paths were computed for actual bumps of size 0.01 to 0.16, not for expansions. The measured shortening agrees with
the prediction to 2.6% in all 40 cases.

![Finite size](../../visualizations/collar_area/03_finite.png)

A bump of size 0.05 with four waves that is constant in depth leaves the shortest length at π up to 4·10⁻⁷, as step 1 says, while unbent
semicircles get longer by 1.4·10⁻⁴ on average.

**Status.** Lean ([`CollarNeighbourhood`](../../GromovFillingArea/CollarNeighbourhood.lean)) checks step 6 and the algebraic points named in steps 4 and 5. The
rest is on paper, now written out in full, and not refereed. Theorem 3 uses Theorem 2 for c_τ > 0.

## Reproduce

```
python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/collar_second_order.py   # 10 s
.venv/bin/python3 scripts/collar_second_order_viz.py
.venv/bin/python3 scripts/collar_uniform.py                                                  # 2 s
.venv/bin/python3 scripts/collar_finite.py                                                   # 4 s
.venv/bin/python3 scripts/collar_inversion.py                                                # 5 s
.venv/bin/python3 scripts/collar_step5.py                                                    # 3 s
.venv/bin/python3 -m pytest tests/test_collar_second_order.py tests/test_collar_uniform.py tests/test_collar_finite.py \
  tests/test_collar_inversion.py tests/test_collar_step5.py
python3 scripts/verify_and_log.py GromovFillingArea.CollarAsymptotics \
  GromovFillingArea/CollarAsymptotics.lean claude-app
```
