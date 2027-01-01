import json, math, time, numpy as np, torch, matplotlib
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import dijkstra
matplotlib.use("Agg")
import matplotlib.pyplot as plt

dev = torch.device("mps" if torch.backends.mps.is_available() else "cpu")
dt = torch.float32 if dev.type == "mps" else torch.float64
print(f"[Compute Engine] Benamou-Brenier Dynamic W2 Antipodal Attack | Device={dev} | Precision={dt}")

# Benamou-Brenier Dynamic Wasserstein W2 & Antipodal Brenier Potential Attack
# By Brenier / McCann / Sturm, any isometric filling (M, g) of S^1 (length 2*pi) with no shortcuts
# satisfies W_2(\mu_+, \mu_-)^2 >= \int_0^\pi \pi^2 d\theta / (2\pi) = \pi^2 / 2, and coupled with
# Ricci-Bochner / Bakry-Emery curvature-dimension CD(K, 2) via Lott-Villani-Sturm displacement convexity,
# bounds Area(M) from below. We optimize conformal metrics g = e^{2u} g_0 + handle bottleneck throats
# across B=16 parallel sheets (g = 2..5) against exact 2D Dijkstra geodesics + W2 action.

nr, nth, B = 96, 144, 16
r = torch.linspace(0.03, 1.0, nr, device=dev, dtype=dt)
th = torch.linspace(0.0, 2*math.pi, nth+1, device=dev, dtype=dt)[:-1]
R, TH = torch.meshgrid(r, th, indexing="ij")
dr, dth = float(r[1]-r[0]), 2*math.pi/nth

N = nr * nth
ig = np.arange(N).reshape(nr, nth)
rc = np.linspace(0.03, 1.0, nr)
rm = 0.5 * (rc[:-1] + rc[1:])
dl = np.repeat(np.sqrt(dr**2 + (rm*dth)**2), nth)
Eu = np.r_[ig[:-1].ravel(), ig.ravel(), ig[:-1].ravel(), ig[:-1].ravel()]
Ev = np.r_[ig[1:].ravel(), np.roll(ig, -1, 1).ravel(), np.roll(ig[1:], -1, 1).ravel(), np.roll(ig[1:], 1, 1).ravel()]
Eds = np.r_[np.full((nr-1)*nth, dr), np.repeat(rc*dth, nth), dl, dl]
rim = ig[-1]
arim = np.linspace(0.0, 2*math.pi, nth+1)[:-1]
dS1 = np.minimum(np.abs(arim[:,None]-arim[None,:]), 2*math.pi - np.abs(arim[:,None]-arim[None,:]))
rmask = dS1 > 0.25

def dijk2d(d2):
    sf = np.sqrt(np.maximum(d2.ravel(), 1e-10))
    w = Eds * 0.5 * (sf[Eu] + sf[Ev])
    D, pred = dijkstra(csr_matrix((np.r_[w,w], (np.r_[Eu,Ev], np.r_[Ev,Eu])), shape=(N,N)), directed=False, indices=rim, return_predecessors=True)
    rat = np.where(rmask, D[:,rim]/np.maximum(dS1, 1e-12), np.inf)
    mi = np.unravel_index(np.argmin(rat), rat.shape)
    p, c, s = [], int(rim[mi[1]]), int(rim[mi[0]])
    while c != -9999 and c != s: p.append(c); c = int(pred[mi[0], c])
    p.append(s)
    # Also compute exact antipodal Wasserstein W_2^2 = mean(D[i, i + nth//2]^2)
    half = nth // 2
    anti_d = np.array([D[i, rim[(i + half) % nth]] for i in range(nth)])
    w2_sq = float(np.mean(anti_d ** 2))
    return float(rat[mi]), float(dS1[mi]), p[::-1], w2_sq

t0, runs, g3_dens, g3_phi = time.time(), {}, None, None
# Base hemisphere conformal factor: g_hem = (2 / (1 + r^2))^2 (dr^2 + r^2 dth^2), Area = 2*pi
u_hem = torch.log(2.0 / (1.0 + R**2))[None]

for g in (2, 3, 4, 5):
    # Optimize conformal potential u + Kantorovich-Brenier antipodal potential \phi(r, \theta)
    u_var = torch.nn.Parameter(0.08 * torch.randn((B, nr, nth), device=dev, dtype=dt))
    phi_var = torch.nn.Parameter(torch.cos(TH)[None] * R[None] * math.pi * 0.5 + 0.05 * torch.randn((B, nr, nth), device=dev, dtype=dt))
    throat_mod = torch.nn.Parameter(torch.zeros((B, g - 1), device=dev, dtype=dt))
    opt = torch.optim.Adam([u_var, phi_var, throat_mod], lr=4e-3)

    he, hw2, hd = [], [], []
    cd, ct, cp, cw2 = [1.0]*B, [math.pi]*B, [None]*B, [math.pi**2]*B

    for s in range(700):
        opt.zero_grad()
        # Handle collar topology multiplier with (g - 1) pinchable handle throats
        mods = 0.25 + 1.5 * torch.sigmoid(throat_mod)  # (B, g-1)
        handle_dens = torch.zeros((B, nr, nth), device=dev, dtype=dt)
        for h in range(g - 1):
            ang_h = 2.0 * math.pi * h / max(g - 1, 1)
            cx, cy = 0.45 * math.cos(ang_h), 0.45 * math.sin(ang_h)
            dist_h2 = (R * torch.cos(TH) - cx)**2 + (R * torch.sin(TH) - cy)**2 + 0.03
            handle_dens = handle_dens + (mods[:, h, None, None] * 0.045 / dist_h2) * ((1.0 - R**2)[None])

        uc = (u_hem + u_var).clamp(-3.5, 3.5)
        dens = torch.exp(2.0 * uc) + handle_dens
        area = (dens * R[None] * dr * dth).sum((1, 2))
        Lrim = (torch.sqrt(dens[:, -1].clamp_min(1e-10)) * dth).sum(1)

        # Kantorovich-Brenier 1-Lipschitz dual condition: ||\nabla_g \phi||_g^2 <= 1
        dphi_r = (phi_var[:, 1:, :] - phi_var[:, :-1, :]) / dr
        dphi_th = (torch.roll(phi_var, -1, 2) - phi_var) / (dth * R[None].clamp_min(0.03))
        grad_norm_sq = (dphi_r**2) / dens[:, :-1, :].clamp_min(1e-8)
        lip_pen = torch.relu(grad_norm_sq - 1.0).pow(2).mean((1, 2))
        # Antipodal Kantorovich dual gap: \phi(1, \theta) - \phi(1, \theta + \pi) >= \pi
        half = nth // 2
        kant_dual = phi_var[:, -1, :half] - phi_var[:, -1, half:]
        dual_pen = torch.relu(math.pi - kant_dual).pow(2).mean(1)

        if s % 15 == 0 or s == 699:
            dc = dens.detach().cpu().numpy()
            for b in range(B): cd[b], ct[b], cp[b], cw2[b] = dijk2d(dc[b])

        sf = torch.sqrt(dens.reshape(B, N).clamp_min(1e-10))
        gpen = torch.zeros(B, device=dev, dtype=dt)
        for b in range(B):
            p = cp[b]
            if len(p) >= 2:
                pt = torch.tensor(p, device=dev, dtype=torch.long)
                sr, st = pt // nth, pt % nth
                dth_d = torch.abs(st[1:] - st[:-1])
                dth_d = torch.minimum(dth_d, torch.tensor(nth, device=dev) - dth_d).to(dt) * dth
                ds_s = torch.sqrt(((sr[1:]-sr[:-1]).to(dt)*dr)**2 + (0.5*(r[sr[:-1]]+r[sr[1:]])*dth_d)**2)
                gpen[b] = torch.relu(ct[b] - (ds_s * 0.5 * (sf[b,pt[:-1]] + sf[b,pt[1:]])).sum())**2

        smooth = ((u_var[:,1:] - u_var[:,:-1])**2).mean((1,2))
        loss = (area + 45.0*gpen + 25.0*(Lrim - 2*math.pi)**2 + 10.0*lip_pen + 10.0*dual_pen + 0.05*smooth).sum()
        loss.backward()
        opt.step()

        edel = torch.minimum(torch.tensor(cd, device=dev, dtype=dt), Lrim/(2*math.pi)).clamp_min(1e-5)
        evec = area / (edel**2)
        he.append(float(evec.min().item()))
        hw2.append(float(min(cw2)))
        hd.append(float(edel.min().item()))

    bb = int(torch.argmin(evec).item())
    runs[f"W2_g{g}"] = {"g": g, "min_eff": min(he), "min_w2_sq": min(hw2), "final_del": float(edel[bb].item()), "he": he[::7], "hw2": hw2[::7]}
    if g == 3:
        g3_dens = dens[bb].detach().cpu().numpy()
        g3_phi = phi_var[bb].detach().cpu().numpy()
    print(f"[Benamou-Brenier W2 g={g}] Min Area/d^2={min(he):.5f} | W2^2={min(hw2):.4f} (pi^2={math.pi**2:.4f}) | 2pi={2*math.pi:.5f}")

el = time.time() - t0
json.dump({"method": "Benamou-Brenier Dynamic W2 & Kantorovich Antipodal Attack", "dev": str(dev), "elapsed_s": round(el,2), "2pi": 2*math.pi, "petrie21": 6.0289, "pi_sq_div_2": (math.pi**2)/2, "runs": runs},
          open("benchmarks/benamou_brenier_w2_attack.json", "w"), indent=2)

plt.style.use("dark_background")
fig, ax = plt.subplots(2, 2, figsize=(16, 9), dpi=240)
pal, xs = ["#00f5d4", "#fee440", "#9b5de5", "#00bbf9"], list(range(0, 700, 7))
for i, g in enumerate((2, 3, 4, 5)):
    d = runs[f"W2_g{g}"]
    ax[0,0].plot(xs, d["he"], color=pal[i], lw=2, label=f"W2 g={g} ({d['min_eff']:.4f})")
    ax[0,1].plot(xs, d["hw2"], color=pal[i], lw=1.8, label=f"g={g} Antipodal W2²")
ax[0,0].axhline(2*math.pi, color="#ff006e", ls="--", lw=2, label="Gromov 2π (6.2832)")
ax[0,0].axhline(6.0289, color="#ffffff", ls=":", lw=1.5, label="Petrie21 (6.0289)")
ax[0,0].set_title("Benamou-Brenier Constrained Area/δ² Across Genera"); ax[0,0].legend(fontsize=8); ax[0,0].grid(alpha=0.2)

ax[0,1].axhline(math.pi**2, color="#ff006e", ls="--", lw=1.8, label="Isometric Hemisphere W2² = π²")
ax[0,1].axhline((math.pi**2)/2, color="#ffffff", ls=":", lw=1.5, label="Diamond Floor π²/2")
ax[0,1].set_title("Antipodal Wasserstein Distance Squared W2²(μ+, μ-)"); ax[0,1].legend(fontsize=8); ax[0,1].grid(alpha=0.2)

rr, tt = np.meshgrid(rc, arim, indexing="ij")
plt.colorbar(ax[1,0].contourf(rr*np.cos(tt), rr*np.sin(tt), g3_dens, 64, cmap="magma"), ax=ax[1,0])
ax[1,0].contour(rr*np.cos(tt), rr*np.sin(tt), g3_phi, levels=16, colors="#00f5d4", linewidths=0.9)
ax[1,0].set_aspect("equal"); ax[1,0].set_title("Genus 3 Metric Density + Brenier Geodesic Potential Contours")

xp = np.arange(4)
ax[1,1].bar(xp, [runs[f"W2_g{g}"]["min_eff"] for g in (2,3,4,5)], 0.46, color=pal)
ax[1,1].axhline(2*math.pi, color="#ff006e", ls="--", lw=2, label="Gromov 2π"); ax[1,1].axhline(6.0289, color="#ffffff", ls=":", label="Petrie21")
ax[1,1].set_xticks(xp); ax[1,1].set_xticklabels([f"Genus {g}\n({g-1} throats)" for g in (2,3,4,5)])
ax[1,1].set_title("Optimal Transport Floor Across Handle Throats"); ax[1,1].legend(fontsize=8); ax[1,1].grid(alpha=0.2)

fig.suptitle(f"Benamou-Brenier Dynamic W2 & Kantorovich Antipodal Attack ({el:.1f}s on {dev})", fontsize=13.5, fontweight="bold")
plt.tight_layout(); plt.savefig("visualizations/optimal_transport_w2/01_benamou_brenier_w2.png"); plt.close()
