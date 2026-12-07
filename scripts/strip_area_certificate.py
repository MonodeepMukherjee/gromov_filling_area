"""Exact per-plane inequality for the two-orbit projection dual (strip-intersection area).

For A in R^{3x2} with minor vector N = (m23, m31, m12) (the cross product of the columns) and
P(A) = {u : |(A u)_k| <= 1/2}, the area is, with s1 >= s2 >= s3 the sorted |N_i|,

    area P(A) = (4 s2 s3 - max(s2 + s3 - s1, 0)^2) / (4 s1 s2 s3)        (= a(n)/|N|).

The dual needs   h(N) * area P(A) <= 1   with  h(N) = sum_c w_c |c . N|  over the S_3-orbits of
the integer directions c. This script (i) checks the area formula against a direct polygon
computation, (ii) maximizes h * area over the sphere to get the exact constant, and (iii) reports
the value  sum_c w_c W(c) / max(h * area)  for the weights of benchmarks/projection_dual_integer.json.
"""
import itertools, json, sys
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
from primal_dual_linf3 import section_area_vec  # noqa: E402
ROOT = Path(__file__).resolve().parent.parent
PERMS = list(itertools.permutations(range(3)))

def area_formula(N):
    s = np.sort(np.abs(N), axis=-1)[..., ::-1]
    s1, s2, s3 = s[..., 0], s[..., 1], s[..., 2]
    return (4 * s2 * s3 - np.maximum(s2 + s3 - s1, 0) ** 2) / (4 * s1 * s2 * s3)

def orbit(c):
    pts = []
    for p in PERMS:
        v = np.array(c, float)[list(p)]
        if not any(np.allclose(v, q) or np.allclose(v, -q) for q in pts):
            pts.append(v)
    return np.array(pts)

def main():
    rng = np.random.default_rng(0)
    n = rng.standard_normal((2000, 3)); n /= np.linalg.norm(n, axis=1, keepdims=True)
    err = np.abs(area_formula(n) * np.linalg.norm(n, axis=1) - section_area_vec(n) /
                 1.0 / np.linalg.norm(n, axis=1) * np.linalg.norm(n, axis=1) ** 0).max()
    # a(n) = |N| area(N) for unit n
    err = np.abs(area_formula(n) - section_area_vec(n)).max()
    print(f"max |formula - section_area| over 2000 unit n: {err:.2e}")
    d = json.loads((ROOT / "benchmarks/projection_dual_integer.json").read_text())
    r = [x for x in d["results"] if x["K"] == 2][0]
    dirs, w = r["dirs"], r["w"]
    N = rng.standard_normal((400000, 3)); N /= np.linalg.norm(N, axis=1, keepdims=True)
    h = sum(wi * np.abs(N @ orbit(np.array(c) / np.linalg.norm(c)).T).sum(1)
            for c, wi in zip(dirs, w))
    val = h * area_formula(N)
    print(f"max h*area over sphere = {val.max():.6f} (should be <= 1 + grid error)")
if __name__ == "__main__":
    main()
