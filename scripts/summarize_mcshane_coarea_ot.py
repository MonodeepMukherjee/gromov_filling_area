#!/usr/bin/env python3
"""Markdown tables from results/mcshane_coarea_ot/configs.jsonl (stdout)."""
import json
import math

rows = [json.loads(x) for x in open("results/mcshane_coarea_ot/configs.jsonl")]
rows.sort(key=lambda r: (r["nb"], r["g"], r["ell"], r["L"]))
PI = math.pi
print("| N | g | ell | L | V | Area | Area-2pi | shortcut | adm | eff(d_p) | eff(LP McS) "
      "| floor int | H>=floor | bdry err |")
print("|" + "---|" * 14)
for r in rows:
    if r["status"] != "ok":
        print(f"| {r['nb']} | {r['g']} | {r['ell']} | {r['L']} | – | {r['status']} |"
              + " |" * 8)
        continue
    w, m = r["dipole_0/whitney"], r["lp_semicircle/mcshane"]
    print(f"| {r['nb']} | {r['g']} | {r['ell']} | {r['L']} | {r['V']} | {r['area']:.4f} | "
          f"{r['area_minus_2pi']:+.4f} | {r['shortcut_defect']:.3f} | "
          f"{'Y' if r['admissible'] else 'N'} | {w['eff']:.4f} | {m['eff']:.4f} | "
          f"{w['floor_int']:.4f} | {w['slice_ge_floor_frac']:.3f} | {m['bdry_agree']:.1e} |")
ok = [r for r in rows if r["status"] == "ok"]
adm = [r for r in ok if r["admissible"]]
print()
print(f"configs: {len(rows)}, ok: {len(ok)}, admissible: {len(adm)}")
print(f"min area over admissible: {min(r['area'] for r in adm):.4f}")
print(f"min area over inadmissible: "
      f"{min([r['area'] for r in ok if not r['admissible']] or [float('nan')]):.4f}")
print(f"max |area - formula|: {max(abs(r['area'] - r['area_formula']) for r in ok):.2e}")
print(f"max LP W1 gap: {max(abs(r['w1_lp'] - r['w1_exact']) for r in ok):.2e}")
g0 = [r for r in ok if r["g"] == 0]
for r in g0:
    print(f"g=0 N={r['nb']}: dist rel err mean {r['dist_rel_err_mean']:.4f} "
          f"max {r['dist_rel_err_max']:.4f}")
