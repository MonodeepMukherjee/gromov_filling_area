# Route to `FourierJordanData.shoelace_le` (Green via winding numbers)

Goal: for the closed C^1 curve z(s) = sum a_k e^{i m_k s}, show shoelace area
(1/2) Im int z-bar dz <= Omega := int_C |wind(z, y)| dA(y), with wind(y) = (1/2 pi) Im int z'/(z - y) ds.
Then `coverage` (Lemma 3.4) is stated with this Omega (true: the area formula gives
#preimages >= |degree|; for these curves wind is 0/1).

Key identity (Cauchy transform of a disk): int_{D_R} dA(y)/(z - y) = pi * conj z for |z| < R.
Then for R > max|z|:  int_{D_R} wind dA = (1/2pi) Im int z' (pi z-bar) ds = shoelace.   (Fubini)
And wind = 0 for |y| > R (log primitive), so int_C wind = shoelace <= int_C |wind|.

Stages
A. DONE (`FourierWinding.lean`): int_0^{2pi} d theta/(z - r e^{i theta}) = 2 pi/z (r<|z|), 0 (r>|z|).
B. DONE (`FourierCauchyDisk.lean`, cauchy_transform_disk). Cauchy transform of a disk: polar coordinates (`Complex.integral_comp_polarCoord_symm`) +
   stage A + integrability of 1/|z - y| on a disk (needs a local-integrability lemma for 1/|x| in R^2).
C. Fubini on [0,2pi] x D_R for (s,y) |-> Im(z'(s)/(z(s) - y)): joint measurability and
   integrability (bound |z'|/|z(s) - y|, uniform in s).
D. wind(y) = 0 for |y| > R: primitive Log(1 - z(s)/y) of z'/(z - y), periodic.
E. Define Omega, conclude shoelace_le; restate `FourierJordanData.coverage` with this Omega.

## Status (2026-12-06)
C, D, E DONE: `FourierWindFubini.lean` (`integral_windNumber`, `windInt_eq_zero`,
`shoelace_le_integral_abs_windNumber`); F DONE: `FourierCurveWinding.lean`
(`signedArea_le_curveArea`: shoelace <= Omega := int |wind| for the trig curves).
G DONE (verified [PASS] 2026-12-06 18:40): `FourierJordanData.coverage` is restated with
`curveArea (mixCoeff (U j)) oddFreq (n+1)`; `shoelace_le` is no longer a hypothesis.
Remaining open: `jacobian` (Prop. 2.4) and `coverage` (Lemma 3.4, area formula + mod-2 class).
