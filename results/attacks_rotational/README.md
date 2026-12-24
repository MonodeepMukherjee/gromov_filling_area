# Ten rotationally symmetric attacks

**No attack found area below 2π (6.2832).** This is numerical evidence about ten small families.
It proves nothing.

Run: `python3 scripts/attacks_rotational.py`. The metric is `du² + f(u)² dv²` with the rim at
`u = U`. At `u = 0` the surface either closes up to a disk or is glued to itself by a rotation of
order `k`. Score is the area after rescaling until no rim pair is closer than on the circle.

| attack | k | 4-step paths | 12-step paths |
| :-- | :-: | --: | --: |
| R01 spherical caps | disk | 6.2832 | 6.2832 |
| R02 spheroid caps | disk | 6.2832 | 6.2832 |
| R03 cones | disk | 6.6863 | 6.8000 |
| R04 capped cylinders | disk | 6.2832 | 6.2832 |
| R05 free disk profile | disk | **6.2344** | 6.3068 |
| R06 flat Möbius band | 2 | 9.8696 | 9.8696 |
| R07 curved Möbius band | 2 | 7.5130 | 7.5964 |
| R08 free Möbius profile | 2 | 6.3220 | 6.4022 |
| R09 rim wraps 3 times | 3 | 6.3059 | 6.3689 |
| R10 rim wraps 6 times | 6 | 6.3220 | 6.4022 |

All values are on the 96×720 grid.

## Reading the numbers

- **R05's 6.2344 is not a counterexample.** It is a disk, where Pu's theorem gives at least 2π.
  Grid paths over-estimate distances by an amount that mesh refinement does not remove, and the
  optimiser exploited it. With more path directions it reads 6.3068.
- 12-step distances are still over-estimates, so these scores can still rise slightly.
- The winners were optimised with 4-step paths and only re-measured with 12, so they are not
  optimal for the finer measure.
- R01, R02 and R04 return the hemisphere.
- R06–R10 glue the rim to a core circle. R09 and R10 are not surfaces. They test the broader
  statement in `Basic.lean`, and none of them beat 2π.

![The ten attacks](attacks.png)
