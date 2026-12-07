"""Rational weights for the two-orbit projection dual and the exact margin of h*area <= 1."""
import sys, itertools, json
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, str(Path(__file__).resolve().parent))
from strip_area_certificate import area_formula, orbit
from projection_dual_search import W_of
PI = np.pi
dirs = [np.array([-5, 3, 3.]), np.array([-4, -3, -1.])]
orbs = [orbit(c) for c in dirs]
print("orbit sizes", [len(o) for o in orbs])
W = [W_of(c / np.linalg.norm(c), 2500) for c in dirs]
print("W (euclid, unit c)", W)
rng = np.random.default_rng(0)
N = rng.standard_normal((300000, 3)); N /= np.linalg.norm(N, axis=1, keepdims=True)
# also all sign/permutation-dense structured points near boundaries
cols = [np.abs(N @ o.T).sum(1) * area_formula(N) for o in orbs]   # per unit omega
A = np.stack(cols, 1)
# omega_k per integer c; objective: omega_k * |c_k| * W_k * size_k
obj = np.array([np.linalg.norm(c) * Wk * len(o) for c, Wk, o in zip(dirs, W, orbs)])
r = linprog(-obj, A_ub=A, b_ub=np.ones(len(A)), bounds=(0, None), method="highs")
print("LP omega", r.x, "value", -r.fun)
for scale in (1.0, 0.99, 0.985):
    om = r.x * scale
    print(scale, "value", obj @ om, "max h*area", (A @ om).max())
print("---- rational candidates")
for om in ([1/76, 1/38], [1/76, 1/37], [1/77, 1/38], [1/75, 1/38], [1/76, 2/75], [1/80,1/40]):
    om = np.array(om); print(om, "max", (A @ om).max(), "value", obj @ om)
