import os, json, math
from fractions import Fraction
from functools import lru_cache
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

@lru_cache(maxsize=None)
def wk_correlator(g: int, ds: tuple) -> Fraction:
    """
    Computes exact rational Witten-Kontsevich psi-class intersection numbers <tau_{d_1}...tau_{d_n}>_g
    using the String Equation, Dilaton Equation, and DVV (Virasoro) recursion.
    """
    ds = tuple(sorted(ds))
    n = len(ds)
    if 2 * g - 2 + n <= 0:
        return Fraction(0, 1)
    if sum(ds) != 3 * g - 3 + n:
        return Fraction(0, 1)

    # Base cases
    if g == 0 and ds == (0, 0, 0):
        return Fraction(1, 1)
    if g == 1 and ds == (1,):
        return Fraction(1, 24)

    # String Equation: if 0 in ds
    if ds[0] == 0:
        rem = list(ds[1:])
        total = Fraction(0, 1)
        for i, d in enumerate(rem):
            if d >= 1:
                nxt = rem[:i] + [d - 1] + rem[i + 1:]
                total += wk_correlator(g, tuple(nxt))
        return total

    # Dilaton Equation: if 1 in ds
    if 1 in ds:
        idx = ds.index(1)
        rem = ds[:idx] + ds[idx + 1:]
        return Fraction(2 * g - 2 + len(rem), 1) * wk_correlator(g, rem)

    # DVV / Virasoro recursion for general d_1 >= 2
    d1 = ds[0]
    rest = ds[1:]

    def double_fact(k: int) -> int:
        if k <= 0:
            return 1
        res = 1
        for x in range(k, 0, -2):
            res *= x
        return res

    lhs_coeff = double_fact(2 * d1 + 1)
    rhs = Fraction(0, 1)

    # Term 1: merge d1 with d_j in rest
    for j, dj in enumerate(rest):
        other = rest[:j] + rest[j + 1:]
        coeff = double_fact(2 * d1 + 2 * dj - 1) // double_fact(2 * dj - 1)
        rhs += coeff * wk_correlator(g, (d1 + dj - 1,) + other)

    # Term 2: non-separating handle splitting (g -> g - 1)
    if g >= 1:
        for a in range(d1 - 1):
            b = d1 - 2 - a
            coeff = double_fact(2 * a + 1) * double_fact(2 * b + 1)
            rhs += Fraction(coeff, 2) * wk_correlator(g - 1, (a, b) + rest)

    # Term 3: separating genus & marked-point splittings
    m = len(rest)
    for mask in range(1 << m):
        part1 = tuple(rest[i] for i in range(m) if (mask >> i) & 1)
        part2 = tuple(rest[i] for i in range(m) if not ((mask >> i) & 1))
        for g1 in range(g + 1):
            g2 = g - g1
            for a in range(d1 - 1):
                b = d1 - 2 - a
                if sum(part1) + a == 3 * g1 - 3 + len(part1) + 1:
                    if sum(part2) + b == 3 * g2 - 3 + len(part2) + 1:
                        coeff = double_fact(2 * a + 1) * double_fact(2 * b + 1)
                        rhs += Fraction(coeff, 2) * wk_correlator(g1, (a,) + part1) * wk_correlator(g2, (b,) + part2)

    return rhs / lhs_coeff

def run_wk_analysis():
    # Compute exact table of string, dilaton, and DVV correlators
    samples = [
        (0, (0, 0, 0)),
        (0, (0, 0, 0, 1)),
        (0, (0, 0, 1, 1, 1)),
        (1, (1,)),
        (1, (0, 2)),
        (1, (1, 1, 1)),
        (2, (4,)),
        (2, (1, 4)),
        (2, (2, 3)),
        (3, (7,)),
    ]
    records = []
    for g, ds in samples:
        val = wk_correlator(g, ds)
        records.append({
            "genus": g,
            "exponents": list(ds),
            "dim_M_gn": 3 * g - 3 + len(ds),
            "exact_rational": f"{val.numerator}/{val.denominator}",
            "float_val": round(float(val), 8),
        })

    # Plot 1-point top psi-class intersection numbers <tau_{3g-2}>_g = 1 / (24^g * g!)
    gs = np.arange(1, 7)
    one_pt = [float(wk_correlator(int(g), (int(3 * g - 2),))) for g in gs]
    formula_one_pt = [1.0 / ((24.0 ** g) * math.factorial(int(g))) for g in gs]

    # Plot genus-1 dilaton cascade <tau_1^n>_1 = (n - 1)! / 24
    ns = np.arange(1, 8)
    dilaton_g1 = [float(wk_correlator(1, (1,) * int(n))) for n in ns]

    os.makedirs("visualizations", exist_ok=True)
    plt.rcParams.update({"figure.dpi": 180, "font.size": 9.5})
    fig, ax = plt.subplots(1, 2, figsize=(11.8, 4.5))

    ax[0].semilogy(gs, one_pt, "o-", color="#7570b3", lw=2.3, markersize=7,
                   label=r"Recursive WK $\langle \tau_{3g-2} \rangle_g$")
    ax[0].semilogy(gs, formula_one_pt, "x--", color="#1b9e77", lw=2.0, markersize=8,
                   label=r"Exact Formula $\frac{1}{24^g g!}$")
    ax[0].set(title=r"1. Top $\psi$-Class 1-Point Correlator $\langle \tau_{3g-2} \rangle_g$",
              xlabel="Surface Genus $g$", ylabel=r"Intersection Number $\langle \tau_{3g-2} \rangle_g$", xticks=gs)
    ax[0].grid(alpha=0.3); ax[0].legend(loc="upper right")

    ax[1].semilogy(ns, dilaton_g1, "s-", color="#d95f02", lw=2.3, markersize=7,
                   label=r"Genus-1 Dilaton Cascade $\langle \tau_1^n \rangle_1 = \frac{(n-1)!}{24}$")
    ax[1].set(title=r"2. Dilaton Equation Growth on $\overline{\mathcal{M}}_{1, n}$",
              xlabel="Number of Marked Points $n$", ylabel=r"Intersection Number $\langle \tau_1^n \rangle_1$", xticks=ns)
    ax[1].grid(alpha=0.3); ax[1].legend(loc="upper left")

    fig.tight_layout(); fig.savefig("visualizations/witten_kontsevich_correlators.png"); plt.close(fig)

    os.makedirs("results", exist_ok=True)
    with open("results/witten_kontsevich.json", "w") as f:
        json.dump(records, f, indent=2)
    print(json.dumps(records, indent=2))

if __name__ == "__main__":
    run_wk_analysis()
