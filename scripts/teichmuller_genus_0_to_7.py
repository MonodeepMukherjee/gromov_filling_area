"""Fenchel-Nielsen / collar / extremal-length sweep of T_{g,1} for g = 0..7.

What this computes (all closed-form, CPU-light, a few MB of RAM):

1. Pants combinatorics of Sigma_{g,1} (caterpillar decomposition): 2g-1 pants, 3g-2 interior
   cuffs, boundary cuff l_0 = 2 pi, dim_R T_{g,1} = 6g-4 (g >= 2), 2 (g = 1), 0 (g = 0).
   Checked: 3 * pants = 2 * cuffs + 1, every interior cuff used exactly twice.
2. For each sampled Fenchel-Nielsen point X: Gauss-Bonnet area 2 pi (2g-1), per-cuff collar
   width w = arsinh(1/sinh(l/2)), hyperbolic collar area 2l/sinh(l/2) <= 4, conformal collar
   modulus m(l) = 2 arctan(1/sinh(l/2))/l, Maskit extremal-length bracket
   l/pi <= EL <= (l/2) e^{l/2}, and the right-angled hexagon seam lengths of every pants.
3. Extremal-length lower bound for a filling metric on each collar: any conformal metric whose
   core curves have length >= s has collar area >= m(l) s^2 (proved in Lean for the flat model
   as `TeichmullerFilling.extremal_length`).
4. Deligne-Mumford sweeps l_i -> 0 (handle cuff, separating cuff, all separating cuffs), and an
   explicit *upper* bound on the filling area: the round hemisphere (area 2 pi) with g handles,
   each a flat torus collar of circumference s and modulus m(l): area 2 pi + g * s^2 / m(l)
   (pinched handles cost -> 0). This shows A_inf(g) <= 2 pi, approached at the DM boundary.

What this does NOT do: it does not verify A_inf(g) >= 2 pi. That is the filling area
conjecture, open for g >= 2; no finite sample of T_{g,1} can certify an infimum over all
metrics. The "collar surplus" reported is the handle cost above 2 pi of the explicit upper
construction, not a lower bound.

Usage:  python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 \
            scripts/teichmuller_genus_0_to_7.py
"""

from __future__ import annotations

import json
import math
import time
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "benchmarks" / "teichmuller_g0_to_g7.json"
TWO_PI = 2 * math.pi
L0 = TWO_PI  # boundary cuff length


def pants_decomposition(g: int) -> dict:
    """Caterpillar decomposition: trunk T_1..T_{g-1}, handle pants H_i = (beta_i, gam_i, gam_i)."""
    if g == 0:
        return {"pants": [], "interior_cuffs": [], "dim": 0, "note": "disk: T_{0,1} is a point"}
    if g == 1:
        pants = [("alpha0", "gam1", "gam1")]
        cuffs = ["gam1"]
    else:
        beta = [f"beta{i}" for i in range(1, g + 1)]
        gam = [f"gam{i}" for i in range(1, g + 1)]
        delta = [f"delta{j}" for j in range(1, g - 1)]
        chain = ["alpha0"] + delta
        trunk = []
        for j in range(g - 1):
            right = delta[j] if j < g - 2 else beta[g - 1]
            trunk.append((chain[j], beta[j], right))
        pants = trunk + [(beta[i], gam[i], gam[i]) for i in range(g)]
        cuffs = beta + gam + delta
    uses = {c: sum(p.count(c) for p in pants) for c in cuffs}
    assert len(pants) == 2 * g - 1 and len(cuffs) == 3 * g - 2
    assert all(u == 2 for u in uses.values())
    assert 3 * len(pants) == 2 * len(cuffs) + 1
    return {"pants": pants, "interior_cuffs": cuffs, "dim": 2 * len(cuffs)}


def collar(l: float) -> dict:
    s = math.sinh(l / 2)
    return {"length": l, "width": math.asinh(1 / s), "hyp_area": 2 * l / s,
            "modulus": 2 * math.atan(1 / s) / l,
            "EL_maskit": [l / math.pi, (l / 2) * math.exp(l / 2)]}


def hexagon_seams(a: float, b: float, c: float) -> list[float]:
    """Right-angled hexagon with alternate sides a,b,c (half cuffs): opposite seam lengths."""
    def opp(x, y, z):
        return math.acosh((math.cosh(y) * math.cosh(z) + math.cosh(x))
                          / (math.sinh(y) * math.sinh(z)))
    return [opp(a, b, c), opp(b, c, a), opp(c, a, b)]


def fn_point(g: int, lengths: dict, twists: dict) -> dict:
    dec = pants_decomposition(g)
    if g == 0:
        return {"genus": 0, "hyp_area": None, "upper_bound_area": TWO_PI,
                "note": "round hemisphere; Pu/Crofton gives exactly 2 pi (Lean: genus_0)"}
    lens = dict(lengths, alpha0=L0)
    seams = [hexagon_seams(*(lens[c] / 2 for c in p)) for p in dec["pants"]]
    collars = {c: collar(lengths[c]) for c in dec["interior_cuffs"]}
    handles = [c for c in dec["interior_cuffs"] if c.startswith("gam")]
    # explicit upper construction: hemisphere + g handle tubes, core length s = 0.1 each
    s = 0.1
    cost = sum(s * s / collars[h]["modulus"] for h in handles)
    return {"genus": g, "lengths": lengths, "twists": twists,
            "hyp_area": TWO_PI * (2 * g - 1), "seams": seams, "collars": collars,
            "systole_fn": min(lengths.values()),
            "upper_bound_area": TWO_PI + cost,
            "collar_surplus_ratio": cost / TWO_PI}


def sample_lengths(g: int, rng, lo=0.5, hi=4.0) -> dict:
    return {c: float(rng.uniform(lo, hi)) for c in pants_decomposition(g)["interior_cuffs"]}


def main():
    t0 = time.time()
    rng = np.random.default_rng(20261211)
    out = {"description": __doc__.split("\n\n")[0], "boundary_cuff": L0, "genera": {}}
    eps_grid = [2.0, 1.0, 0.5, 0.25, 0.1, 0.05, 0.02, 0.01, 0.005]
    for g in range(8):
        dec = pants_decomposition(g)
        rec = {"pants": len(dec["pants"]), "interior_cuffs": len(dec["interior_cuffs"]),
               "dim_T": dec["dim"], "decomposition": dec["pants"]}
        if g == 0:
            rec["points"] = [fn_point(0, {}, {})]
            rec["A_upper_min"] = TWO_PI
            out["genera"][g] = rec
            continue
        pts = []
        for _ in range(16):
            L = sample_lengths(g, rng)
            T = {c: float(rng.uniform(0, L[c])) for c in L}
            pts.append(fn_point(g, L, T))
        rec["thick_samples"] = pts
        sweeps = {}
        base = {c: 2.0 for c in dec["interior_cuffs"]}
        targets = {"handle_gam1": ["gam1"]}
        if g >= 2:
            targets["separating_beta1"] = ["beta1"]
            targets["all_separating"] = [f"beta{i}" for i in range(1, g + 1)]
        targets["all_handles"] = [f"gam{i}" for i in range(1, g + 1)]
        for name, cs in targets.items():
            prof = []
            for e in eps_grid:
                L = dict(base, **{c: e for c in cs})
                p = fn_point(g, L, {c: 0.0 for c in L})
                prof.append({"eps": e, "min_modulus": min(p["collars"][c]["modulus"]
                                                          for c in cs),
                             "collar_hyp_area": sum(p["collars"][c]["hyp_area"] for c in cs),
                             "upper_bound_area": p["upper_bound_area"],
                             "collar_surplus_ratio": p["collar_surplus_ratio"]})
            sweeps[name] = prof
        rec["dm_sweeps"] = sweeps
        allA = [p["upper_bound_area"] for p in pts] + [
            q["upper_bound_area"] for pr in sweeps.values() for q in pr]
        rec["A_upper_min"] = min(allA)
        rec["A_upper_min_over_2pi"] = min(allA) / TWO_PI
        out["genera"][g] = rec
        assert all(0 < c["hyp_area"] <= 4 for p in pts for c in p["collars"].values())
    out["conclusion"] = ("A_inf(g) <= 2 pi for all g = 0..7 (explicit constructions, surplus -> 0"
                         " as handle cuffs pinch). A_inf(g) >= 2 pi is proved only for g = 0"
                         " (Pu); it is NOT verified numerically and is open for g >= 2.")
    out["seconds"] = round(time.time() - t0, 3)
    OUT.write_text(json.dumps(out, indent=1))
    for g, r in out["genera"].items():
        print(f"g={g}: pants={r['pants']} cuffs={r['interior_cuffs']} dim={r['dim_T']} "
              f"A_upper_min/2pi={r['A_upper_min'] / TWO_PI:.6f}")
    print("wrote", OUT)


if __name__ == "__main__":
    main()
