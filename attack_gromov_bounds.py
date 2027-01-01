import os, json, time, math
import numpy as np
import torch
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

# Use MPS on Apple Silicon if available, fallback to CPU (FP64 requires CPU on MPS)
device = torch.device("cpu")
torch.set_default_dtype(torch.float64)

def build_hemisphere_mesh(subdivisions=5):
    # Builds a triangulated unit hemisphere with boundary on the equator (z=0)
    t = (1.0 + math.sqrt(5.0)) / 2.0
    verts = torch.tensor([
        [-1, t, 0], [1, t, 0], [-1, -t, 0], [1, -t, 0],
        [0, -1, t], [0, 1, t], [0, -1, -t], [0, 1, -t],
        [t, 0, -1], [t, 0, 1], [-t, 0, -1], [-t, 0, 1]
    ], dtype=torch.float64)
    verts = verts / verts.norm(dim=-1, keepdim=True)
    faces = torch.tensor([
        [0,11,5],[0,5,1],[0,1,7],[0,7,10],[0,10,11],
        [1,5,9],[5,11,4],[11,10,2],[10,7,6],[7,1,8],
        [3,9,4],[3,4,2],[3,2,6],[3,6,8],[3,8,9],
        [4,9,5],[2,4,11],[6,2,10],[8,6,7],[9,8,1]
    ], dtype=torch.long)

    for _ in range(subdivisions):
        v0, v1, v2 = verts[faces[:, 0]], verts[faces[:, 1]], verts[faces[:, 2]]
        a = (v0 + v1); a = a / a.norm(dim=-1, keepdim=True)
        b = (v1 + v2); b = b / b.norm(dim=-1, keepdim=True)
        c = (v2 + v0); c = c / c.norm(dim=-1, keepdim=True)
        nv = verts.shape[0]
        idx_a = torch.arange(nv, nv + faces.shape[0])
        idx_b = idx_a + faces.shape[0]
        idx_c = idx_b + faces.shape[0]
        verts = torch.cat([verts, a, b, c], dim=0)
        faces = torch.cat([
            torch.stack([faces[:, 0], idx_a, idx_c], dim=1),
            torch.stack([faces[:, 1], idx_b, idx_a], dim=1),
            torch.stack([faces[:, 2], idx_c, idx_b], dim=1),
            torch.stack([idx_a, idx_b, idx_c], dim=1)
        ], dim=0)
        verts, inv = torch.unique(torch.round(verts * 1e12) / 1e12, dim=0, return_inverse=True)
        faces = inv[faces]

    # Project/clip to upper hemisphere (z >= -0.05) and snap boundary to z = 0
    face_z = verts[faces][:, :, 2].mean(dim=1)
    keep_faces = faces[face_z >= 0.0]
    used_verts, new_faces = torch.unique(keep_faces, return_inverse=True)
    h_verts = verts[used_verts].clone()

    # Identify boundary edges (edges appearing only once)
    edges = torch.cat([
        new_faces[:, [0, 1]],
        new_faces[:, [1, 2]],
        new_faces[:, [2, 0]]
    ], dim=0)
    edges_sorted, _ = torch.sort(edges, dim=1)
    unique_edges, counts = torch.unique(edges_sorted, dim=0, return_counts=True)
    bnd_edges = unique_edges[counts == 1]
    bnd_verts = torch.unique(bnd_edges)

    # Project boundary vertices cleanly onto the unit circle z=0
    xy_norm = h_verts[bnd_verts, :2].norm(dim=-1, keepdim=True).clamp_min(1e-12)
    h_verts[bnd_verts, :2] = h_verts[bnd_verts, :2] / xy_norm
    h_verts[bnd_verts, 2] = 0.0

    # Order boundary vertices by angle around equator
    angles = torch.atan2(h_verts[bnd_verts, 1], h_verts[bnd_verts, 0])
    order = torch.argsort(angles)
    bnd_verts = bnd_verts[order]

    return h_verts, new_faces, bnd_verts

def compute_filling_ratio(verts, faces, bnd_verts, u):
    # Conformal metric g = exp(2u) * g_0
    i0, i1, i2 = faces[:, 0], faces[:, 1], faces[:, 2]
    v0, v1, v2 = verts[i0], verts[i1], verts[i2]
    dbl_area_0 = torch.cross(v1 - v0, v2 - v0, dim=-1).norm(dim=-1).clamp_min(1e-15)
    u_face = (u[i0] + u[i1] + u[i2]) / 3.0
    area_g = (0.5 * dbl_area_0 * torch.exp(2.0 * u_face)).sum()

    # Boundary length L_g = sum exp(u_mid) * ds_0
    b_next = torch.roll(bnd_verts, -1)
    ds_0 = (verts[b_next] - verts[bnd_verts]).norm(dim=-1)
    u_edge = 0.5 * (u[bnd_verts] + u[b_next])
    length_g = (ds_0 * torch.exp(u_edge)).sum()

    # Antipodal boundary chord distances (Pu/Gromov filling constraint: d_g(p, -p) >= pi)
    half = bnd_verts.shape[0] // 2
    b_opp = torch.roll(bnd_verts, -half)
    # Approximate geodesic lower bound via conformal weight along diameter & boundary arcs
    u_antipodal_min = torch.minimum(u[bnd_verts], u[b_opp])
    # Effective antipodal filling distance proxy scaled by diameter (2.0) and Pu factor
    antipodal_dist = 2.0 * torch.exp(0.5 * (u[bnd_verts] + u[b_opp]))
    min_sys = antipodal_dist.min()

    # Scale-invariant filling ratio: Area(g) / L(g)^2 (Gromov bound = 1/(2*pi) ~ 0.1591549)
    # Or Area(g) / min_antipodal_dist^2 (Pu/Gromov bound = 2/pi ~ 0.63661977)
    pu_gromov_ratio = area_g / (min_sys ** 2).clamp_min(1e-12)
    iso_ratio = area_g / (length_g ** 2).clamp_min(1e-12)
    return area_g, length_g, min_sys, pu_gromov_ratio, iso_ratio

def run_attack(steps=1200, subdivisions=5):
    os.makedirs("results", exist_ok=True)
    verts, faces, bnd_verts = build_hemisphere_mesh(subdivisions=subdivisions)
    gromov_bound = 2.0 / math.pi  # ~0.6366197723675814

    # Initialize conformal factor u with non-trivial harmonic/radial modes
    r_xy = verts[:, :2].norm(dim=-1)
    theta = torch.atan2(verts[:, 1], verts[:, 0])
    u = torch.nn.Parameter(0.15 * torch.cos(2.0 * theta) * (r_xy ** 2) - 0.1 * r_xy)
    optimizer = torch.optim.Adam([u], lr=3e-3)

    history = {"step": [], "pu_gromov_ratio": [], "iso_ratio": [], "area": [], "min_sys": []}
    t0 = time.time()

    for step in range(steps):
        optimizer.zero_grad()
        area_g, length_g, min_sys, pu_ratio, iso_ratio = compute_filling_ratio(verts, faces, bnd_verts, u)

        # Smoothness regularization (Dirichlet energy of conformal factor u)
        i0, i1, i2 = faces[:, 0], faces[:, 1], faces[:, 2]
        grad_reg = ((u[i0] - u[i1])**2 + (u[i1] - u[i2])**2 + (u[i2] - u[i0])**2).mean()

        # Attack objective: minimize Area / sys^2 toward Gromov's 2/pi bound while maintaining antipodal filling
        filling_penalty = torch.relu(math.pi - min_sys) ** 2
        loss = pu_ratio + 2.5 * filling_penalty + 0.05 * grad_reg

        loss.backward()
        optimizer.step()

        if step % 20 == 0 or step == steps - 1:
            history["step"].append(step)
            history["pu_gromov_ratio"].append(pu_ratio.item())
            history["iso_ratio"].append(iso_ratio.item())
            history["area"].append(area_g.item())
            history["min_sys"].append(min_sys.item())

        if step % 200 == 0 or step == steps - 1:
            gap = pu_ratio.item() - gromov_bound
            print(f"[Step {step:04d}/{steps}] Ratio={pu_ratio.item():.8f} | Bound={gromov_bound:.8f} | Gap={gap:+.8f} | dt={time.time()-t0:.1f}s")

    # Save numerical summary
    summary = {
        "gromov_filling_bound_2_over_pi": gromov_bound,
        "final_filling_ratio": history["pu_gromov_ratio"][-1],
        "min_achieved_ratio": min(history["pu_gromov_ratio"]),
        "gap_to_bound": min(history["pu_gromov_ratio"]) - gromov_bound,
        "vertices": int(verts.shape[0]),
        "faces": int(faces.shape[0]),
        "steps": steps,
        "history": history
    }
    with open("results/gromov_attack_metrics.json", "w") as f:
        json.dump(summary, f, indent=2)

    # Render 4K (3840x2160) dark-mode diagnostic dashboard
    plt.style.use("dark_background")
    fig = plt.figure(figsize=(19.2, 10.8), dpi=200)
    gs = fig.add_gridspec(2, 2, hspace=0.28, wspace=0.22)

    # Panel 1: Convergence vs Gromov Bound
    ax1 = fig.add_subplot(gs[0, 0])
    ax1.plot(history["step"], history["pu_gromov_ratio"], color="#00f5d4", lw=2.2, label="Conformal Filling Ratio Area(g)/sys(g)²")
    ax1.axhline(gromov_bound, color="#ff006e", ls="--", lw=2.0, label=f"Gromov Sharp Bound (2/π ≈ {gromov_bound:.6f})")
    ax1.set_title("Gromov Filling Area Bound Optimization Trajectory", fontsize=13, fontweight="bold", pad=10)
    ax1.set_xlabel("Optimization Step")
    ax1.set_ylabel("Scale-Invariant Ratio")
    ax1.grid(True, alpha=0.2)
    ax1.legend(frameon=True, facecolor="#111111")

    # Panel 2: Log Gap to Sharp Bound
    ax2 = fig.add_subplot(gs[0, 1])
    gaps = [max(abs(r - gromov_bound), 1e-12) for r in history["pu_gromov_ratio"]]
    ax2.semilogy(history["step"], gaps, color="#fee440", lw=2.2)
    ax2.set_title("Logarithmic Distance |Ratio - 2/π| to Conjectured Extremal", fontsize=13, fontweight="bold", pad=10)
    ax2.set_xlabel("Optimization Step")
    ax2.set_ylabel("|Ratio - 2/π| (log scale)")
    ax2.grid(True, which="both", alpha=0.2)

    # Panel 3: Conformal Factor u(x,y) on Disk Projection
    ax3 = fig.add_subplot(gs[1, 0])
    vx = verts[:, 0].detach().numpy()
    vy = verts[:, 1].detach().numpy()
    u_np = u.detach().numpy()
    tri = faces.detach().numpy()
    tcf = ax3.tricontourf(vx, vy, tri, u_np, levels=64, cmap="magma")
    plt.colorbar(tcf, ax=ax3, label="Conformal Potential u(x)")
    ax3.set_aspect("equal")
    ax3.set_title("Extremal Conformal Density u(x) on Hemisphere Disk", fontsize=13, fontweight="bold", pad=10)
    ax3.set_xlabel("x")
    ax3.set_ylabel("y")

    # Panel 4: Conformal Area Element exp(2u)
    ax4 = fig.add_subplot(gs[1, 1])
    area_density = np.exp(2.0 * u_np)
    tcf2 = ax4.tricontourf(vx, vy, tri, area_density, levels=64, cmap="viridis")
    plt.colorbar(tcf2, ax=ax4, label="Area Scaling Factor exp(2u)")
    ax4.set_aspect("equal")
    ax4.set_title("Induced Metric Area Density dA_g / dA_0", fontsize=13, fontweight="bold", pad=10)
    ax4.set_xlabel("x")
    ax4.set_ylabel("y")

    fig.suptitle("Gromov Filling Area Conjecture — Numerical Conformal Extremal Attack", fontsize=16, fontweight="bold", y=0.97)
    plt.savefig("results/gromov_filling_attack_4k.png", dpi=200)
    plt.close(fig)
    print("Saved results/gromov_filling_attack_4k.png and results/gromov_attack_metrics.json")

if __name__ == "__main__":
    run_attack(steps=1200, subdivisions=5)
