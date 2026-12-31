import json, math, numpy as np, torch, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
torch.set_default_dtype(torch.float64)

CURVES = [
    {"D": 14, "p": (2,7),  "g": 2},
    {"D": 26, "p": (2,13), "g": 2},
    {"D": 35, "p": (5,7),  "g": 3},
    {"D": 38, "p": (2,19), "g": 3},
    {"D": 55, "p": (5,11), "g": 4},
    {"D": 65, "p": (5,13), "g": 5},
]
GAP = 975.0 / 4096.0
SYS_ARITH = 2.0 * math.acosh(1.5)

nr, ntheta = 48, 64
r = torch.linspace(0.05, 1.0, nr)
th = torch.linspace(0.0, 2.0 * math.pi, ntheta + 1)[:-1]
R, TH = torch.meshgrid(r, th, indexing="ij")
dr, dth = r[1] - r[0], 2.0 * math.pi / ntheta
rho_m = math.asinh(1.0)
base_dA = (rho_m * torch.sinh(rho_m * R)) * dr * dth
core_w = torch.exp(-((R / 0.25) ** 2))
core_w = core_w / (core_w * dr * dth).sum()

res = {}
for c in CURVES:
    D, g = c["D"], c["g"]
    phi_D = math.prod(p - 1.0 for p in c["p"])
    a_closed = (math.pi / 3.0) * phi_D
    excess = max(a_closed - 2.0 * math.pi * (math.cosh(rho_m) - 1.0), 0.5 * g)
    g0_dA = base_dA + 0.35 * excess * core_w * dr * dth

    ar, aa = torch.nn.Parameter(torch.zeros(6)), torch.nn.Parameter(0.05 * torch.randn(4, 3))
    opt = torch.optim.Adam([ar, aa], lr=5e-3)
    h_eff, h_del = [], []

    for s in range(600):
        opt.zero_grad()
        u = sum(ar[k] * torch.cos(k * math.pi * (1.0 - R)) for k in range(6))
        for m in range(1, 5):
            for n in range(1, 4):
                u = u + aa[m-1, n-1] * (R**m) * torch.cos(n * TH + 0.3 * m)
        area_g = (g0_dA * torch.exp(2.0 * u)).sum()
        L_rim = (torch.exp(u[-1]) * dth).sum()
        rad_c = (torch.exp(u) * rho_m * dr).sum(0)
        diam = rad_c[:ntheta//2] + rad_c[ntheta//2:] + 0.15 * SYS_ARITH * torch.exp(u[0, :ntheta//2])
        min_anti = diam.min()
        delta = torch.minimum(min_anti / math.pi, L_rim / (2.0 * math.pi))

        du_dr = (u[1:] - u[:-1]) / dr
        du_th = (torch.roll(u, -1, 1) - u) / (dth * R.clamp_min(0.05))
        dirich = (du_dr**2).mean() + (du_th**2).mean()
        ray_pen = torch.relu(GAP * torch.var(torch.exp(u)) - 0.1 * dirich)

        loss = area_g + 30.0 * torch.relu(math.pi - min_anti)**2 + 20.0 * (L_rim - 2.0 * math.pi)**2 + 5.0 * ray_pen + 0.02 * dirich
        loss.backward(); opt.step()
        h_eff.append(area_g.item() / max(delta.item(), 1e-6)**2)
        h_del.append(delta.item())

    res[f"D{D}_g{g}"] = {
        "D": D, "g": g, "closed_area": a_closed, "min_eff": min(h_eff),
        "final_delta": h_del[-1], "h_eff": h_eff[::6], "h_del": h_del[::6],
        "u": u.detach().numpy().tolist()
    }
    print(f"[D={D:02d} g={g}] Closed={a_closed:.4f} | Min Area/d^2={min(h_eff):.5f} | 2pi={2*math.pi:.5f}")

json.dump({"kim_sarnak_gap": GAP, "2pi": 2*math.pi, "petrie21": 6.0289,
           "curves": {k: {ik: iv for ik, iv in v.items() if ik != "u"} for k, v in res.items()}},
          open("benchmarks/jacquet_langlands_shimura_attack.json", "w"), indent=2)

plt.style.use("dark_background")
fig, ax = plt.subplots(2, 2, figsize=(16, 9), dpi=240)
pal = ["#00f5d4", "#fee440", "#9b5de5", "#00bbf9", "#f15bb5", "#fb5607"]
xs = list(range(0, 600, 6))

for i, (k, d) in enumerate(res.items()):
    ax[0,0].plot(xs, d["h_eff"], color=pal[i], lw=1.9, label=f"D={d['D']} (g={d['g']}, {d['min_eff']:.3f})")
    ax[0,1].plot(xs, d["h_del"], color=pal[i], lw=1.8, label=f"D={d['D']}")
ax[0,0].axhline(2*math.pi, color="#ff006e", ls="--", lw=2, label="2π (6.2832)")
ax[0,0].axhline(6.0289, color="#ffffff", ls=":", lw=1.5, label="Petrie21 (6.0289)")
ax[0,0].set_title("Jacquet-Langlands Shimura: Area/δ²"); ax[0,0].legend(fontsize=7.5, ncol=2); ax[0,0].grid(alpha=0.2)
ax[0,1].axhline(1.0, color="#00f5d4", ls="--"); ax[0,1].set_title("Shortcut Factor δ"); ax[0,1].legend(fontsize=8, ncol=2); ax[0,1].grid(alpha=0.2)

rr, tt = np.meshgrid(np.linspace(0.05, 1.0, nr), np.linspace(0.0, 2*math.pi, ntheta), indexing="ij")
plt.colorbar(ax[1,0].contourf(rr*np.cos(tt), rr*np.sin(tt), np.exp(2*np.array(res["D35_g3"]["u"])), 48, cmap="magma"), ax=ax[1,0])
ax[1,0].set_aspect("equal"); ax[1,0].set_title("D=35 (g=3) Conformal Density exp(2u)")

xp = np.arange(len(res))
ax[1,1].bar(xp-0.18, [v["closed_area"] for v in res.values()], 0.35, color="#3a86ff", label="Eichler Closed Area")
ax[1,1].bar(xp+0.18, [v["min_eff"] for v in res.values()], 0.35, color="#00f5d4", label="Punctured Floor")
ax[1,1].axhline(2*math.pi, color="#ff006e", ls="--", lw=1.8, label="Gromov 2π")
ax[1,1].set_xticks(xp); ax[1,1].set_xticklabels([f"D={v['D']}\n(g={v['g']})" for v in res.values()], fontsize=8)
ax[1,1].set_title("Eichler Mass vs Punctured Conformal Floor"); ax[1,1].legend(fontsize=8); ax[1,1].grid(alpha=0.2)

plt.tight_layout(); plt.savefig("visualizations/langlands_shimura/01_jacquet_langlands_shimura.png"); plt.close()
