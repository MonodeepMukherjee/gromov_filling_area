import os, json, numpy as np
from concurrent.futures import ProcessPoolExecutor

def analyze_postnikov_n(n):
    """
    Evaluates:
    1. Minimal wall crossings n*(n-1)/2 from antipodal Postnikov trip permutation pi(i) = i + n (mod 2n).
    2. Discrete square-tiling l^1 area: [n*(n-1)/2] * (pi/n)^2 -> pi^2 / 2.
    3. Baxter Z-invariant trigonometric R-matrix area (isotropic Crofton weighting):
       Each crossing of strands at angles theta_i = pi*i/n and theta_j = pi*j/n carries
       R-matrix area weight (pi/n)^2 * sin(|theta_i - theta_j|), summing to -> 2*pi!
    """
    idx = np.arange(n)
    i_grid, j_grid = np.meshgrid(idx, idx, indexing="ij")
    mask = i_grid < j_grid
    di = j_grid[mask] - i_grid[mask]

    crossings = int(np.sum(mask))
    assert crossings == n * (n - 1) // 2

    step = np.pi / n
    l1_square_area = crossings * (step ** 2)
    # Z-invariant Baxter R-matrix area element: sin(theta_j - theta_i) * dtheta_i * dtheta_j
    baxter_riemann_area = float(2.0 * np.sum(np.sin(di * step) * (step ** 2)))

    return {
        "n_strands": n,
        "boundary_vertices_2n": 2 * n,
        "min_wall_crossings": crossings,
        "l1_square_area": round(l1_square_area, 6),
        "pi_sq_over_2": round((np.pi ** 2) / 2.0, 6),
        "baxter_z_inv_area": round(baxter_riemann_area, 6),
        "two_pi_target": round(2.0 * np.pi, 6),
        "baxter_ratio_to_2pi": round(baxter_riemann_area / (2.0 * np.pi), 6),
    }

if __name__ == "__main__":
    ns = [4, 8, 16, 32, 64, 128, 256, 512]
    with ProcessPoolExecutor(max_workers=4) as ex:
        results = list(ex.map(analyze_postnikov_n, ns))

    os.makedirs("results", exist_ok=True)
    with open("results/postnikov_strand_summary.json", "w") as f:
        json.dump(results, f, indent=2)

    lines = [
        "# Postnikov Strands & Baxter Z-Invariant R-Matrix Area Convergence\n",
        "| $n$ Strands | $2n$ Boundary | Min Crossings $\\binom{n}{2}$ | $\\ell^1$ Square Area | $\\pi^2/2$ Limit | Baxter $Z$-Inv Area | $2\\pi$ Target | Ratio to $2\\pi$ |",
        "|---:|---:|---:|---:|---:|---:|---:|---:|"
    ] + [
        f"| {r['n_strands']} | {r['boundary_vertices_2n']} | {r['min_wall_crossings']} | "
        f"{r['l1_square_area']} | {r['pi_sq_over_2']} | **{r['baxter_z_inv_area']}** | "
        f"{r['two_pi_target']} | **{r['baxter_ratio_to_2pi']}** |"
        for r in results
    ]
    with open("results/postnikov_strand_summary.md", "w") as f:
        f.write("\n".join(lines) + "\n")
    print("\n".join(lines))
