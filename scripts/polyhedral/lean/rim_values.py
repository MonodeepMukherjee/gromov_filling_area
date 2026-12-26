"""The boundary sums `fastVal k` of PetrieObjective.lean or Petrie21Objective.lean, and their total.

    python3 scripts/polyhedral/lean/rim_values.py [19 | 21]
"""
import sys

import numpy as np
from packed import KERNELS
from table import ROOT


def main() -> None:
    p = KERNELS[int(sys.argv[1]) if len(sys.argv) > 1 else 19]
    n, c = p.N, p.B // 2
    w = np.load(ROOT / "results/polyhedral" / p.file)["weights"].astype(int).tolist()
    mrg = [a if a < c else c if a <= c + 5 else a - 5 for a in range(n + 1)]

    def u(i, m):
        q = (m - 2 * i) % (4 * n)
        return min(q, 4 * n - q) - n

    def ramp(a, v):
        return max(0, min(2, v - 2 * (a - (n + 1) // 2)))

    total = 0
    for k in range(1, n):
        v = sum(w[k][mrg[a]][mrg[b]] * (ramp(a, u(0, m)) + ramp(a, u(0, m + 1)))
                * (ramp(b, u(k, m + 1)) - ramp(b, u(k, m)))
                for m in range(4 * n) for b in range(n + 1)
                if ramp(b, u(k, m + 1)) != ramp(b, u(k, m)) for a in range(n + 1))
        total += (n - k) * v
        print(f"theorem fastVal_{k} : fastVal {k} = {v} := by decide +kernel")
    print("-- obj8 =", total)


if __name__ == "__main__":
    main()
