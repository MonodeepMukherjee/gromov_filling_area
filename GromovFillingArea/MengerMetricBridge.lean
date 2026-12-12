/-
Copyright (c) 2026 Monodeep. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monodeep
-/
module

public import GromovFillingArea.MengerDiscreteFAC
public import GromovFillingArea.AntipodalRadius

/-!
# From an isometric filling to an `ε`-net graph

Given a compact isometric filling `F : IsometricFilling M` and a finite set `N ⊆ M`, the
`ε`-net graph has vertex set `N` and a dart `x → y` whenever `dist x y ≤ ε`. This file proves
the metric half of the bridge to `MengerDiscreteFAC`:

* `hopBall_real_lipschitz`: a real potential growing by at most `c` per dart grows by at most
  `k c` within `k` hops.
* `dist_le_hops`: within `k` hops of `a` in the `ε`-net graph, `dist a v ≤ k ε`.
* `netGraph_isometric_boundary`: if boundary net points `pᵢ = F.ι θᵢ` are used, then
  `pⱼ ∈ hopBall pᵢ k → dist(θᵢ, θⱼ) ≤ k ε`: the net graph inherits the isometric boundary
  condition at scale `ε`. Every `ε`-chain between antipodal boundary points has at least
  `π / ε` steps.

## Not formalized

The ε-net version of `n(n-1)/2` crossings ⇒ area `≥ 2π` (in `μH[2]` units: `8`) is **open**.
It would need (1) a cut lower bound of `n` across half-circles, which by the `6`-cycle
counterexample in `MengerDiscreteFAC` must use the surface topology of `M` and not only
distances; (2) the Jordan-curve crossing argument; (3) a packing estimate turning `ε`-close
crossings into disjoint area. None of the three is proved here.
-/

open Finset MengerEdgeDisjoint MengerDiscreteFAC

@[expose] public section

noncomputable section

namespace MengerMetricBridge

/-- **Real Lipschitz potentials grow by at most `k c` within `k` hops.** -/
theorem hopBall_real_lipschitz {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V)
    (φ : V → ℝ) {c : ℝ} (hc : 0 ≤ c) (hφ : ∀ e, φ (tgt e) ≤ φ (src e) + c) (a : V) :
    ∀ k : ℕ, ∀ v ∈ hopBall src tgt a k, φ v ≤ φ a + k * c := by
  intro k
  induction k with
  | zero => intro v hv; simp [hopBall] at hv; simp [hv]
  | succ k ih =>
    intro v hv
    simp only [hopBall, mem_union, mem_filter, mem_univ, true_and] at hv
    rcases hv with hv | ⟨u, hu, e, rfl, rfl⟩
    · have := ih v hv
      push_cast; nlinarith
    · have := ih _ hu
      have := hφ e
      push_cast; linarith

variable {M : Type*} [MetricSpace M] [DecidableEq M]

/-- Vertices of the `ε`-net graph: the points of `N`. -/
abbrev NetV (N : Finset M) := ↥N

/-- Darts of the `ε`-net graph: ordered pairs of net points at distance at most `ε`. -/
abbrev NetE (N : Finset M) (ε : ℝ) := {p : NetV N × NetV N // dist (p.1 : M) p.2 ≤ ε}

/-- Tail of a dart. -/
def netSrc (N : Finset M) (ε : ℝ) (e : NetE N ε) : NetV N := e.1.1

/-- Head of a dart. -/
def netTgt (N : Finset M) (ε : ℝ) (e : NetE N ε) : NetV N := e.1.2

/-- **Hop distance bounds metric distance** in the `ε`-net graph. -/
theorem dist_le_hops (N : Finset M) {ε : ℝ} (hε : 0 ≤ ε) (a : NetV N) (k : ℕ) (v : NetV N)
    (hv : v ∈ hopBall (netSrc N ε) (netTgt N ε) a k) : dist (a : M) v ≤ k * ε := by
  have h := hopBall_real_lipschitz (netSrc N ε) (netTgt N ε) (fun x => dist (a : M) x) hε
    (fun e => (dist_triangle (a : M) (netSrc N ε e : M) _).trans (by
      have := e.2; simp only [netSrc, netTgt]; linarith)) a k v hv
  simpa using h

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The `ε`-net graph inherits the isometric boundary condition.** If `pᵢ, pⱼ` are net
points at `F.ι θᵢ, F.ι θⱼ` and `pⱼ` is within `k` hops of `pᵢ`, then `dist(θᵢ, θⱼ) ≤ k ε`. -/
theorem netGraph_isometric_boundary (F : IsometricFilling M) (N : Finset M) {ε : ℝ} (hε : 0 ≤ ε)
    (θ₁ θ₂ : Circle2Pi) (p q : NetV N) (hp : (p : M) = F.ι θ₁) (hq : (q : M) = F.ι θ₂)
    (k : ℕ) (hk : q ∈ hopBall (netSrc N ε) (netTgt N ε) p k) : dist θ₁ θ₂ ≤ k * ε := by
  have h := dist_le_hops N hε p k q hk
  rwa [hp, hq, F.isometry_ι.dist_eq] at h

/-- **Antipodal `ε`-chains are long:** `π ≤ k ε` for any chain of `k` hops from `F.ι θ` to
`F.ι (θ + π)`. -/
theorem antipodal_chain_long (F : IsometricFilling M) (N : Finset M) {ε : ℝ} (hε : 0 ≤ ε)
    (θ : Circle2Pi)
    (p q : NetV N) (hp : (p : M) = F.ι θ) (hq : (q : M) = F.ι (θ + (Real.pi : Circle2Pi)))
    (k : ℕ) (hk : q ∈ hopBall (netSrc N ε) (netTgt N ε) p k) : Real.pi ≤ k * ε := by
  have h := netGraph_isometric_boundary F N hε _ _ p q hp hq k hk
  rwa [circle2Pi_dist_add_pi] at h

end MengerMetricBridge
