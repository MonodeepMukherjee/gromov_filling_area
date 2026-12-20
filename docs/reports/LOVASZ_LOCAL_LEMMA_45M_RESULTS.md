# Attack #19 — Lovász Local Lemma / Moser–Tardos tube packing (45 min)

5172 instances in 38.3 min (V ≥ 3500, N = 128, genus 0–4, run under `scripts/memguard.py --max-gb 3`, 1 worker).

| g | n | MT terminated | LLL e·p·(d+1) ≤ 1 | mean e·p·(d+1) | mean resamples | mean packed area | max packed area | frac > 2π | max packed/total | min d_g/d_S¹ |
|---|---|---|---|---|---|---|---|---|---|---|
| 0 | 1034 | 230 | 0 | 17.45 | 2046.2 | 0.371 | 0.841 | 0.00 | 0.134 | 1.000 |
| 1 | 1035 | 234 | 0 | 17.33 | 2344.0 | 0.376 | 0.762 | 0.00 | 0.121 | 1.000 |
| 2 | 1035 | 237 | 0 | 17.30 | 2299.6 | 0.379 | 0.770 | 0.00 | 0.123 | 1.000 |
| 3 | 1034 | 260 | 0 | 17.17 | 2597.4 | 0.401 | 0.736 | 0.00 | 0.117 | 1.000 |
| 4 | 1034 | 255 | 0 | 17.12 | 2346.0 | 0.376 | 0.764 | 0.00 | 0.122 | 1.000 |

## Reading

Disjoint tubes cannot carry more area than the triangulation holds (`disjoint_tube_area_le`): packed area ≤ total ≈ 2π, plus nothing from handles here since handle edges add no triangles. So the packed area is an *upper*-bound quantity; this run gives no lower bound on filling area. Rows where e·p·(d+1) > 1 mean the symmetric LLL hypothesis fails for these dependency graphs; Moser–Tardos may still terminate empirically.

Lean: `GromovFillingArea/Combinatorics/LovaszLocalTubePacking.lean`.
