# Ten metric searches (2026-12-24)

**No search found area below 2π.** This is weak evidence and proves nothing.

Script: `scripts/attacks10/run.py <0..9>`. Score is the area after rescaling until no boundary
pair is closer than on the circle of length 2π (2π = 6.283). `k` is the number of Steiner points
per edge. Graph distances over-estimate true ones, so scores rise with `k`; `k=11` is still
a numerical estimate, not a certified bound.

| run | genus | score k=3 | score k=11 | k=11 against 2π |
| :-- | :-: | --: | --: | --: |
| A01_disk_control_conformal | 0 | 6.194 | 6.305 | +0.4% |
| A02_genus1_conformal | 1 | 8.857 | 9.265 | +47.5% |
| A03_genus2_conformal | 2 | 10.262 | 10.542 | +67.8% |
| A04_genus3_conformal | 3 | 9.624 | 10.606 | +68.8% |
| A05_genus1_free_edges | 1 | 10.250 | 12.687 | +101.9% |
| A06_genus2_free_edges | 2 | 9.065 | 9.498 | +51.2% |
| A07_genus1_pinched_necks | 1 | 6.409 | 6.801 | +8.2% |
| A08_genus2_random_start | 2 | 7.754 | 9.262 | +47.4% |
| A09_genus5_free_edges | 5 | 8.940 | 9.944 | +58.3% |
| A10_genus2_wide_necks | 2 | 9.159 | 12.320 | +96.1% |

## How much to trust this

- The disk control (A01) ends 0.4% above 2π, where Pu's theorem says it should not go lower.
  At k=3 it reads 6.194, *below* 2π: that is graph bias, not a counterexample.
- The closest higher-genus run is A07 (genus 1, pinched handle), 8.2% above 2π.
- The other higher-genus runs end 47% to 102% above 2π. That mostly reflects the optimiser
  and the coarse mesh with glued handles, not a property of those genera.
- A09 was first run with vertex (conformal) weights and never moved from its start, because
  each step broke a triangle inequality. It was rerun with free edge lengths.
