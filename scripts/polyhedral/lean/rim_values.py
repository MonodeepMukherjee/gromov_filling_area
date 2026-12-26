"""The 18 boundary sums `fastVal k` of GromovFillingArea/PetrieRim.lean, and their total."""
import numpy as np
from table import ROOT


def main() -> None:
    w = np.load(ROOT / "results/polyhedral/cube_n19_b7.npz")["weights"].astype(int).tolist()
    mrg = [a if a <= 6 else 7 if a <= 12 else a - 5 for a in range(20)]
    u = lambda i, m: min((m - 2 * i) % 76, 76 - (m - 2 * i) % 76) - 19
    ramp = lambda c, n: max(0, min(2, n - 2 * c))
    total = 0
    for k in range(1, 19):
        v = sum(w[k][mrg[a]][mrg[b]] * (ramp(a - 10, u(0, m)) + ramp(a - 10, u(0, m + 1)))
                * (ramp(b - 10, u(k, m + 1)) - ramp(b - 10, u(k, m)))
                for m in range(76) for b in range(20)
                if ramp(b - 10, u(k, m + 1)) != ramp(b - 10, u(k, m)) for a in range(20))
        total += (19 - k) * v
        print(f"theorem fastVal_{k} : fastVal {k} = {v} := by decide +kernel")
    print("-- obj8 =", total)


if __name__ == "__main__":
    main()
