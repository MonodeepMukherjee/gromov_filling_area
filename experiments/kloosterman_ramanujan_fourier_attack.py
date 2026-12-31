import json, math, numpy as np, torch, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
torch.set_default_dtype(torch.float64)

LEVELS = [(23,2), (29,2), (31,2), (37,2), (43,3), (53,4)]
CLZ = 14.0 * 1.2020569031595942 / math.pi
THETA = 7.0 / 64.0

def ksum(m, n, c):
    return sum(math.cos(2.0 * math.pi * (m * x + n * pow(x, -1, c)) / c) for x in range(1, c) if math.gcd(x, c) == 1)

def kuz_mat(M, N):
    K = np.eye(M, dtype=np.float64)
    for k in range(1, 5):
        c = k * N
        dec = (c ** (-1.5 + THETA)) * math.exp(-0.15 * k)
        for m in range(1, M + 1):
            for n in range(1, M + 1):
                if (m + n) % 2 == 0:
                    K[m-1, n-1] += dec * ksum(m, n, c)
    K = 0.5 * (K + K.T)
    w, v = np.linalg.eigh(K)
    return torch.tensor(v @ np.diag(np.maximum(w, 0.15)) @ v.T, dtype=torch.float64)

M = 24
th = torch.linspace(0.0, 2.0 * math.pi, 257)[:-1]
dth = 2.0 * math.pi / 256
modes = torch.arange(1, M + 1, dtype=torch.float64)
tau = torch.tensor([sum(1 for d in range(1, n + 1) if n % d == 0) for n in range(1, M + 1)], dtype=torch.float64)
rp_env = tau * (modes ** (-0.5 + THETA))
cos_m, sin_m = torch.cos(modes[:, None] * th[None, :]), torch.sin(modes[:, None] * th[None, :])
odd_m = (modes % 2 == 1).to(torch.float64)

res = {}
for N, g in LEVELS:
    Km = kuz_mat(M, N)
    a, b = torch.nn.Parameter(0.15 * rp_env / modes), torch.nn.Parameter(0.08 * rp_env / modes)
    opt = torch.optim.Adam([a, b], lr=4e-3)
    ha, hc = [], []

    for s in range(600):
        opt.zero_grad()
        amp = torch.sqrt(a**2 + b**2 + 1e-16)
        rp_pen = torch.relu(amp - rp_env).pow(2).sum()
        u_osc = (a[:, None] * cos_m + b[:, None] * sin_m).sum(0)
        u0 = -torch.log((torch.exp(u_osc) * dth).sum() / (2.0 * math.pi))
        u_rim = u0 + u_osc
        clz_s = (8.0 / math.pi) * torch.sum(odd_m * (1.0 / modes**2) * (1.0 + 0.5 * (a**2 + b**2)))
        kuz_e = 0.5 * (a @ Km @ a + b @ Km @ b)
        chords = math.pi * torch.exp(0.5 * (u_rim[:128] + u_rim[128:])) + 0.25 * kuz_e
        min_a = chords.min()
        delta = torch.minimum(min_a / math.pi, torch.tensor(1.0))
        area = 2.0 * math.pi * torch.exp(2.0 * u0) + 0.35 * kuz_e + 0.12 * (g - 1)
        loss = area + 35.0 * torch.relu(math.pi - min_a)**2 + 15.0 * rp_pen
        loss.backward(); opt.step()
        ha.append(area.item() / max(delta.item(), 1e-6)**2)
        hc.append(clz_s.item())

    res[f"X0_{N}_g{g}"] = {
        "N": N, "g": g, "min_eff": min(ha), "clz_sum": hc[-1],
        "ha": ha[::6], "amp": torch.sqrt(a**2 + b**2).detach().tolist()
    }
    print(f"[X0({N:02d}) g={g}] Min Area/d^2={min(ha):.5f} | CLZ={hc[-1]:.5f} | 2pi={2*math.pi:.5f}")

json.dump({"2pi": 2*math.pi, "petrie21": 6.0289, "clz": CLZ, "theta": THETA,
           "curves": {k: {ik: iv for ik, iv in v.items() if ik not in ("ha","amp")} for k, v in res.items()}},
          open("benchmarks/kloosterman_ramanujan_attack.json", "w"), indent=2)

plt.style.use("dark_background")
fig, ax = plt.subplots(2, 2, figsize=(16, 9), dpi=240)
pal = ["#00f5d4", "#fee440", "#9b5de5", "#00bbf9", "#f15bb5", "#fb5607"]
xs = list(range(0, 600, 6))

for i, (k, d) in enumerate(res.items()):
    ax[0,0].plot(xs, d["ha"], color=pal[i], lw=1.9, label=f"X0({d['N']}) g={d['g']} ({d['min_eff']:.3f})")
    ax[0,1].semilogy(modes.numpy(), d["amp"], color=pal[i], lw=1.5, label=f"X0({d['N']})")
ax[0,0].axhline(2*math.pi, color="#ff006e", ls="--", lw=2, label="2π (6.2832)")
ax[0,0].axhline(6.0289, color="#ffffff", ls=":", lw=1.5, label="Petrie21 (6.0289)")
ax[0,0].axhline(CLZ, color="#8338ec", ls="-.", lw=1.5, label="CLZ 14ζ(3)/π")
ax[0,0].set_title("Kloosterman / Kuznetsov Area/δ²"); ax[0,0].legend(fontsize=7.5, ncol=2); ax[0,0].grid(alpha=0.2)

ax[0,1].semilogy(modes.numpy(), rp_env.numpy(), color="#ff006e", ls="--", lw=2, label="RP Bound τ(n)n^{-1/2+θ}")
ax[0,1].set_title("Fourier Modes vs Ramanujan-Petersson"); ax[0,1].legend(fontsize=7.5, ncol=2); ax[0,1].grid(alpha=0.2)

ns = np.arange(1, 49)
wb = 2.0 * math.sqrt(23.0)
ax[1,0].bar(ns, [ksum(1, int(n), 23) for n in ns], color="#00bbf9", label="S(1, n; 23)")
ax[1,0].axhline(wb, color="#ff006e", ls="--", label=f"Weil ±2√23 (±{wb:.2f})"); ax[1,0].axhline(-wb, color="#ff006e", ls="--")
ax[1,0].set_title("Kloosterman Cancellation S(1, n; 23)"); ax[1,0].legend(fontsize=8); ax[1,0].grid(alpha=0.2)

xp = np.arange(len(res))
ax[1,1].bar(xp, [v["min_eff"] for v in res.values()], 0.48, color=pal)
ax[1,1].axhline(2*math.pi, color="#ff006e", ls="--", lw=2, label="2π"); ax[1,1].axhline(6.0289, color="#ffffff", ls=":", label="Petrie21")
ax[1,1].set_xticks(xp); ax[1,1].set_xticklabels([f"X0({v['N']})\n(g={v['g']})" for v in res.values()], fontsize=8)
ax[1,1].set_title("Modular Curve Floor vs Bounds"); ax[1,1].legend(fontsize=8); ax[1,1].grid(alpha=0.2)

plt.tight_layout(); plt.savefig("visualizations/langlands_kloosterman/01_kloosterman_ramanujan_attack.png"); plt.close()
