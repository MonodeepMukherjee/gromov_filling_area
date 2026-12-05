# Hypercompute Phase 3: probing the `2π²/3` pair-projection plateau

Generated 2026-12-05T15:26:35Z by `scripts/hypercompute_systolic_breakthrough.py` (workers = 2). Units: Mathlib `μH[2]` (hemisphere = 8).

## Prong A: oriented constant calibrations

| n | family | signed | orbits | LP value | max ratio | verified bound | unsigned closed form | `L^∞_n` ceiling | converged |
|---|---|---|---|---|---|---|---|---|---|
| 3 | windows (1,) | False | 1 | 5.850417 | 1.0003014 | 5.848654 | 5.848654 | 5.9926 | True |
| 3 | windows (1,) | True | 1 | 5.848654 | 1.0000000 | 5.848654 | 5.848654 | 5.9926 | True |
| 3 | windows (1, 2) | True | 5 | 5.848655 | 1.0000001 | 5.848654 | 5.848654 | 5.9926 | True |
| 3 | windows (2,) | True | 1 | 0.000000 | 1.0102130 | 0.000000 | 5.848654 | 5.9926 | True |
| 5 | windows (1,) | False | 2 | 6.316547 | 1.0000000 | 6.316547 | 6.316547 | 6.8079 | True |
| 5 | windows (1,) | True | 2 | 6.463293 | 1.0000000 | 6.459338 | 6.316547 | 6.8079 | True |
| 5 | windows (1, 2) | True | 9 | 6.472852 | 1.0040049 | 6.441924 | 6.316547 | 6.8079 | False |
| 5 | windows (2,) | True | 2 | 3.894214 | 1.0000001 | 3.894214 | 6.316547 | 6.8079 | True |
| 7 | windows (1,) | False | 3 | 6.452466 | 1.0008587 | 6.443971 | 6.445456 | 7.1572 | True |
| 7 | windows (1,) | True | 3 | 6.615827 | 1.0000000 | 6.611526 | 6.445456 | 7.1572 | True |
| 7 | windows (1, 2) | True | 13 | 8.188488 | 1.3119708 | 6.003065 | 6.445456 | 7.1572 | False |
| 7 | windows (2,) | True | 3 | 5.090098 | 1.0014668 | 5.073902 | 6.445456 | 7.1572 | True |
| 9 | windows (1,) | False | 4 | 6.507856 | 1.0009481 | 6.495715 | 6.498505 | 7.3519 | True |
| 9 | windows (1,) | True | 4 | 6.779962 | 1.0122080 | 6.487605 | 6.498505 | 7.3519 | True |
| 9 | windows (2,) | True | 4 | 5.655109 | 1.0000269 | 5.654780 | 6.498505 | 7.3519 | True |

### Strong-oracle re-solve (structured + pooled planes, fresh verification)

| n | signed | planes in pool | rounds | LP value | oracle max ratio | verify max ratio | verified bound | unsigned closed form | converged |
|---|---|---|---|---|---|---|---|---|---|
| 5 | True | 307400 | 3 | 6.463705 | 1.00000000 | 1.00253676 | 6.447349 | 6.316547 | True |
| 7 | False | 500097 | 2 | 6.445456 | 1.00000000 | 1.00000000 | 6.445456 | 6.445456 | True |
| 7 | True | 500104 | 5 | 6.615842 | 1.00000000 | 1.00085057 | 6.610220 | 6.445456 | True |
| 9 | True | 500447 | 6 | 6.690322 | 1.00000001 | 1.00000001 | 6.690322 | 6.498505 | True |

### Fourier-plane relaxation: an upper bound for signed constant calibrations

| n | R_n (upper bound, signed LP) | unsigned closed form |
|---|---|---|
| 3 | 5.848654 | 5.848654 |
| 5 | 6.481403 | 6.316547 |
| 7 | 6.649365 | 6.445456 |
| 9 | 6.697655 | 6.498505 |
| 11 | 6.751686 | 6.525358 |
| 13 | 6.771292 | 6.540803 |
| 15 | 6.771635 | 6.550493 |
| 21 | 6.796192 | 6.564816 |
| 31 | 6.811836 | 6.572890 |
| 51 | 6.816511 | 6.577207 |
| 101 | 6.819643 | 6.579091 |

Extrapolated `R_∞ = 6.8204521456`; closed form `56 ζ(3)/π² = 6.8204543811` (difference 2.2e-06); integer relation with `ζ(3)/π²`: [1, -56].

## Prong B: antipodal quotient on certified meshes

| genus | area/2π | μH² | seam systole/π | local-isometry defect | glued pairs | inradius | χ(M/~) | double-cover genus | Pu ratio |
|---|---|---|---|---|---|---|---|---|---|
| 0 | 1.0124 | 8.0989 | 0.99716 | 0.00e+00 | 37.6% | 1.3608 | 1 | 0 | 1.0181 |
| 1 | 1.0596 | 8.4770 | 1.00000 | 0.00e+00 | 33.2% | 1.5360 | -1 | 2 | 1.0596 |
| 2 | 1.1155 | 8.9243 | 1.00000 | 0.00e+00 | 31.3% | 1.4926 | -3 | 4 | 1.1155 |

Anchor-map image areas (coarse, vertex-interpolated Busemann area):

- genus 0: n=3: 6.084, n=5: 6.888, n=7: 7.224, n=9: 7.428
- genus 1: n=3: 6.505, n=5: 7.367, n=7: 7.800, n=9: 8.062
- genus 2: n=3: 6.992, n=5: 8.007, n=7: 8.544, n=9: 8.792

Single 1-Lipschitz maps into the sup-norm plane (covered area, cap `π²/2 = 4.934802`):

| map | signed area | covered area |
|---|---|---|
| quarter pair (q_0, q_4) | 4.9348 | 4.9411 |
| antipodal pair (q_0, q_8) | 0.0000 | 0.0015 |
| order statistics (x_(0), x_(1)) | -0.0000 | 0.0000 |
| order statistics (x_(0), x_(15)) | 0.0000 | 0.0003 |
| order statistics (x_(1), x_(2)) | -0.0000 | 0.0000 |
| order statistics (x_(3), x_(12)) | 0.0000 | 0.0002 |
| window-2 minima (w_0, w_4) | 4.7806 | 4.7730 |
| window-4 minima (w_0, w_4) | 4.0095 | 4.0037 |
| window-8 minima (w_0, w_4) | 1.5421 | 1.5431 |
| half-circle minima | 0.0000 | 0.0000 |
| min/max of anchor distances | 0.0000 | 0.0003 |
| mean of window-4 coords (1-Lipschitz) | 4.1637 | 4.1615 |

## Prong C: integer relations

- LP value (first pass, n=3 windows=(1,) signed=False) = 5.850417233 ± 1.8e-03: no plausible relation at this precision
- verified bound (first pass, n=3 windows=(1,) signed=False) = 5.848654460 ± 1.8e-03: no plausible relation at this precision
- LP value (first pass, n=5 windows=(1,) signed=False) = 6.316547057 ± 6.3e-07: `x = (16/25)*pi^2` (max coeff 25, lll (mpmath not installed))
- verified bound (first pass, n=5 windows=(1,) signed=False) = 6.316546811 ± 6.3e-07: `x = (16/25)*pi^2` (max coeff 25, lll (mpmath not installed))
- LP value (first pass, n=7 windows=(1,) signed=False) = 6.452465904 ± 8.5e-03: no plausible relation at this precision
- verified bound (first pass, n=7 windows=(1,) signed=False) = 6.443970765 ± 8.5e-03: no plausible relation at this precision
- LP value (first pass, n=3 windows=(1,) signed=True) = 5.848654460 ± 5.8e-07: `x = (16/27)*pi^2` (max coeff 27, lll (mpmath not installed))
- verified bound (first pass, n=3 windows=(1,) signed=True) = 5.848654460 ± 5.8e-07: `x = (16/27)*pi^2` (max coeff 27, lll (mpmath not installed))
- LP value (first pass, n=5 windows=(1,) signed=True) = 6.463293097 ± 4.0e-03: no plausible relation at this precision
- verified bound (first pass, n=5 windows=(1,) signed=True) = 6.459337694 ± 4.0e-03: no plausible relation at this precision
- LP value (first pass, n=7 windows=(1,) signed=True) = 6.615826636 ± 4.3e-03: no plausible relation at this precision
- verified bound (first pass, n=7 windows=(1,) signed=True) = 6.611525800 ± 4.3e-03: no plausible relation at this precision
- LP value (first pass, n=9 windows=(1,) signed=False) = 6.507855670 ± 1.2e-02: no plausible relation at this precision
- verified bound (first pass, n=9 windows=(1,) signed=False) = 6.495715035 ± 1.2e-02: no plausible relation at this precision
- LP value (first pass, n=3 windows=(2,) signed=True) = 0.000000000 ± 1.0e-12: `x = 0` (max coeff 1, lll (mpmath not installed)); `x = 0` (max coeff 1, lll (mpmath not installed)); `x = 0` (max coeff 1, lll (mpmath not installed)); `x = 0` (max coeff 1, lll (mpmath not installed)); `x = 0` (max coeff 1, lll (mpmath not installed))
- verified bound (first pass, n=3 windows=(2,) signed=True) = 0.000000000 ± 1.0e-12: `x = 0` (max coeff 1, lll (mpmath not installed)); `x = 0` (max coeff 1, lll (mpmath not installed)); `x = 0` (max coeff 1, lll (mpmath not installed)); `x = 0` (max coeff 1, lll (mpmath not installed)); `x = 0` (max coeff 1, lll (mpmath not installed))
- LP value (first pass, n=5 windows=(2,) signed=True) = 3.894213902 ± 3.9e-07: no plausible relation at this precision
- verified bound (first pass, n=5 windows=(2,) signed=True) = 3.894213680 ± 3.9e-07: no plausible relation at this precision
- LP value (first pass, n=9 windows=(1,) signed=True) = 6.779962414 ± 3.1e-01: no plausible relation at this precision
- verified bound (first pass, n=9 windows=(1,) signed=True) = 6.487605069 ± 3.1e-01: no plausible relation at this precision
- LP value (first pass, n=7 windows=(2,) signed=True) = 5.090098149 ± 1.6e-02: no plausible relation at this precision
- verified bound (first pass, n=7 windows=(2,) signed=True) = 5.073901531 ± 1.6e-02: no plausible relation at this precision
- LP value (first pass, n=3 windows=(1, 2) signed=True) = 5.848654604 ± 5.8e-07: `x = (16/27)*pi^2` (max coeff 27, lll (mpmath not installed))
- verified bound (first pass, n=3 windows=(1, 2) signed=True) = 5.848654043 ± 5.8e-07: `x = (16/27)*pi^2` (max coeff 27, lll (mpmath not installed))
- LP value (first pass, n=9 windows=(2,) signed=True) = 5.655109424 ± 3.3e-04: no plausible relation at this precision
- verified bound (first pass, n=9 windows=(2,) signed=True) = 5.654780376 ± 3.3e-04: no plausible relation at this precision
- LP value (first pass, n=5 windows=(1, 2) signed=True) = 6.472852477 ± 3.1e-02: no plausible relation at this precision
- verified bound (first pass, n=5 windows=(1, 2) signed=True) = 6.441924253 ± 3.1e-02: no plausible relation at this precision
- LP value (first pass, n=7 windows=(1, 2) signed=True) = 8.188488339 ± 3.0e+00: no plausible relation at this precision
- verified bound (first pass, n=7 windows=(1, 2) signed=True) = 6.003064517 ± 3.0e+00: no plausible relation at this precision
- LP value (strong, n=5 windows=(1,) signed=True) = 6.463704602 ± 1.6e-02: no plausible relation at this precision
- verified bound (strong, n=5 windows=(1,) signed=True) = 6.447349219 ± 1.6e-02: no plausible relation at this precision
- LP value (strong, n=7 windows=(1,) signed=True) = 6.615842379 ± 5.6e-03: no plausible relation at this precision
- verified bound (strong, n=7 windows=(1,) signed=True) = 6.610219933 ± 5.6e-03: no plausible relation at this precision
- LP value (strong, n=9 windows=(1,) signed=True) = 6.690322412 ± 6.7e-07: no plausible relation at this precision
- verified bound (strong, n=9 windows=(1,) signed=True) = 6.690322354 ± 6.7e-07: no plausible relation at this precision
- LP value (strong, n=7 windows=(1,) signed=False) = 6.445455935 ± 6.4e-07: `x = (32/49)*pi^2` (max coeff 49, lll (mpmath not installed))
- verified bound (strong, n=7 windows=(1,) signed=False) = 6.445455935 ± 6.4e-07: `x = (32/49)*pi^2` (max coeff 49, lll (mpmath not installed))

## Verdict

- Strong oracle, n = 5, signed = True: verified bound 6.447349 (LP 6.463705, verify max ratio 1.00253676, converged True); unsigned closed form 6.316547; exceeds 2π²/3: False.
- Strong oracle, n = 7, signed = False: verified bound 6.445456 (LP 6.445456, verify max ratio 1.00000000, converged True); unsigned closed form 6.445456; exceeds 2π²/3: False.
- Strong oracle, n = 7, signed = True: verified bound 6.610220 (LP 6.615842, verify max ratio 1.00085057, converged True); unsigned closed form 6.445456; exceeds 2π²/3: True.
- Strong oracle, n = 9, signed = True: verified bound 6.690322 (LP 6.690322, verify max ratio 1.00000001, converged True); unsigned closed form 6.498505; exceeds 2π²/3: True.
- n = 3: signed 5.848654 vs unsigned 5.848654 (closed form 5.848654); ceiling 5.9926.
- n = 5: signed 6.459338 vs unsigned 6.316547 (closed form 6.316547); ceiling 6.8079.
- n = 7: signed 6.611526 vs unsigned 6.443971 (closed form 6.445456); ceiling 7.1572.
- n = 9: signed 6.487605 vs unsigned 6.495715 (closed form 6.498505); ceiling 7.3519.
- Best verified calibration bound: 6.611526 (n = 7, windows (1,), signed = True); 2π²/3 = 6.579736; exceeds 2π²/3: True.
- 7.5 is unreachable for n <= 11 by any method factoring through the anchor map: the l^inf_n filling-area ceilings are <= 7.4770.
- Single maps into the sup-norm plane cover at most 4.9411 (isoperimetric cap π²/2 = 4.9348).
