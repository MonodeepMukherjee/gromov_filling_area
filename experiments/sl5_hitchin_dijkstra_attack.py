import json, math, time, numpy as np, torch, matplotlib
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import dijkstra
matplotlib.use("Agg")
import matplotlib.pyplot as plt

dev = torch.device("mps" if torch.backends.mps.is_available() else "cpu")
dt = torch.float32 if dev.type == "mps" else torch.float64
nr, nth, B, rk = 96, 144, 16, 4
r = torch.linspace(0.03, 1.0, nr, device=dev, dtype=dt)
th = torch.linspace(0.0, 2*math.pi, nth+1, device=dev, dtype=dt)[:-1]
R, TH = torch.meshgrid(r, th, indexing="ij")
dr, dth = float(r[1]-r[0]), 2*math.pi/nth
Zr, Zi = R*torch.cos(TH), R*torch.sin(TH)

C = torch.zeros((rk, rk), device=dev, dtype=dt)
for i in range(rk):
    C[i, i] = 2.0
    if i > 0: C[i, i-1] = -1.0
    if i < rk-1: C[i, i+1] = -1.0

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
    return float(rat[mi]), float(dS1[mi]), p[::-1]

t0, runs, g3d, g3p = time.time(), {}, None, None
r1, r2 = 1.0/R[1:-1,1:-1], 1.0/(R[1:-1,1:-1]**2)

for g in (2, 3, 4, 5):
    dimB = 9*(g-1) + 5
    M = min(dimB, 16)
    qr = torch.nn.Parameter(0.25*torch.randn((B, M), device=dev, dtype=dt))
    qi = torch.nn.Parameter(0.25*torch.randn((B, M), device=dev, dtype=dt))
    uf = torch.nn.Parameter(0.04*torch.randn((B, rk, nr, nth), device=dev, dtype=dt))
    opt = torch.optim.Adam([qr, qi, uf], lr=4e-3)

    Zkr, Zki, cr, ci = [], [], torch.ones_like(Zr), torch.zeros_like(Zi)
    for _ in range(M):
        Zkr.append(cr); Zki.append(ci)
        cr, ci = cr*Zr - ci*Zi, cr*Zi + ci*Zr
    Zkr, Zki = torch.stack(Zkr), torch.stack(Zki)
    sw = (1.0 + 0.16*(g-1)*torch.exp(-((R/0.42)**2)))[None]
    env = ((1.0 - 0.45*R**2)**2)[None]

    he, hd, hp = [], [], []
    cd, ct, cp = [1.0]*B, [math.pi]*B, [None]*B
    for s in range(750):
        opt.zero_grad()
        q5s = (torch.einsum("bm,mnr->bnr", qr, Zkr)**2 + torch.einsum("bm,mnr->bnr", qi, Zki)**2) * env
        uc = uf.clamp(-3.8, 3.8)
        e2u = torch.exp(2*uc)
        lap = (uc[:,:,2:,1:-1]-2*uc[:,:,1:-1,1:-1]+uc[:,:,:-2,1:-1])/(dr**2) + ((uc[:,:,2:,1:-1]-uc[:,:,:-2,1:-1])/(2*dr))*r1[None,None] + ((uc[:,:,1:-1,2:]-2*uc[:,:,1:-1,1:-1]+uc[:,:,1:-1,:-2])/(dth**2))*r2[None,None]
        rhs = 4.0 * torch.einsum("kj,bjrt->bkrt", C, e2u[:,:,1:-1,1:-1])
        rhs[:,-1] -= 4.0 * q5s[:,1:-1,1:-1] * torch.exp(-2*uc[:,-1,1:-1,1:-1])
        pde = ((lap - rhs)**2).mean((1,2,3))

        dens = (e2u.sum(1) + q5s*torch.exp(-2*uc[:,-1])) * sw
        area = (dens * R[None] * dr * dth).sum((1,2))
        Lrim = (torch.sqrt(dens[:,-1].clamp_min(1e-10)) * dth).sum(1)

        if s % 15 == 0 or s == 749:
            dc = dens.detach().cpu().numpy()
            for b in range(B): cd[b], ct[b], cp[b] = dijk2d(dc[b])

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

        (area + 15*pde + 40*gpen + 25*(Lrim - 2*math.pi)**2).sum().backward()
        opt.step()

        edel = torch.minimum(torch.tensor(cd, device=dev, dtype=dt), Lrim/(2*math.pi)).clamp_min(1e-5)
        evec = area / (edel**2)
        he.append(float(evec.min().item())); hd.append(float(edel.min().item())); hp.append(float(pde.mean().item()))

    bb = int(torch.argmin(evec).item())
    runs[f"SL5_g{g}"] = {"g": g, "dimB": dimB, "min_eff": min(he), "final_del": float(edel[bb].item()), "he": he[::8], "hd": hd[::8]}
    if g == 3: g3d, g3p = dens[bb].detach().cpu().numpy(), cp[bb]
    print(f"[SL(5,R) g={g} dimB={dimB:02d}] Min Area/d^2={min(he):.5f} | d={edel[bb].item():.5f} | 2pi={2*math.pi:.5f} | t={time.time()-t0:.1f}s")

el = time.time() - t0
json.dump({"method": "SL(5,R) Hitchin Oper + 2D Dijkstra", "dev": str(dev), "elapsed_s": round(el,2), "2pi": 2*math.pi, "petrie21": 6.0289, "runs": runs},
          open("benchmarks/sl5_hitchin_dijkstra_attack.json", "w"), indent=2)

plt.style.use("dark_background")
fig, ax = plt.subplots(2, 2, figsize=(16, 9), dpi=240)
pal, xs = ["#00f5d4", "#fee440", "#9b5de5", "#00bbf9"], list(range(0, 750, 8))
for i, g in enumerate((2, 3, 4, 5)):
    d = runs[f"SL5_g{g}"]
    ax[0,0].plot(xs, d["he"], color=pal[i], lw=2, label=f"SL(5) g={g} ({d['min_eff']:.4f})")
    ax[0,1].plot(xs, d["hd"], color=pal[i], lw=1.8, label=f"g={g} δ")
ax[0,0].axhline(2*math.pi, color="#ff006e", ls="--", lw=2, label="2π (6.2832)")
ax[0,0].axhline(6.0289, color="#ffffff", ls=":", lw=1.5, label="Petrie21 (6.0289)")
ax[0,0].set_title("SL(5,R) Oper + 2D Dijkstra Area/δ²"); ax[0,0].legend(fontsize=8); ax[0,0].grid(alpha=0.2)
ax[0,1].axhline(1.0, color="#00f5d4", ls="--"); ax[0,1].set_title("2D Dijkstra Shortcut Factor δ"); ax[0,1].legend(fontsize=8); ax[0,1].grid(alpha=0.2)

rr, tt = np.meshgrid(rc, arim, indexing="ij")
plt.colorbar(ax[1,0].contourf(rr*np.cos(tt), rr*np.sin(tt), g3d, 64, cmap="magma"), ax=ax[1,0])
if g3p:
    pr, pth = rc[np.array(g3p)//nth], arim[np.array(g3p)%nth]
    ax[1,0].plot(pr*np.cos(pth), pr*np.sin(pth), color="#00f5d4", lw=2.4, label="Worst-Case 2D Dijkstra Geodesic")
    ax[1,0].legend(fontsize=8, loc="upper right")
ax[1,0].set_aspect("equal"); ax[1,0].set_title("SL(5,R) g=3 Density & Curved Dijkstra Geodesic")

xp = np.arange(4)
ax[1,1].bar(xp, [runs[f"SL5_g{g}"]["min_eff"] for g in (2,3,4,5)], 0.46, color=pal)
ax[1,1].axhline(2*math.pi, color="#ff006e", ls="--", lw=2, label="2π"); ax[1,1].axhline(6.0289, color="#ffffff", ls=":", label="Petrie21")
ax[1,1].set_xticks(xp); ax[1,1].set_xticklabels([f"Genus {g}\n(dim B={9*(g-1)+5})" for g in (2,3,4,5)])
ax[1,1].set_title("SL(5,R) Dijkstra Floor Across Genera"); ax[1,1].legend(fontsize=8); ax[1,1].grid(alpha=0.2)

fig.suptitle(f"Rank-5 SL(5,R) Hitchin Oper + 2D Dijkstra Geodesic Attack ({el:.1f}s on {dev})", fontsize=13.5, fontweight="bold")
plt.tight_layout(); plt.savefig("visualizations/geometric_langlands_sl5/01_sl5_hitchin_dijkstra.png"); plt.close()
