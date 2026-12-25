"""Stage 1: Ricci-flat metrics on the Fermat quartic K3 (Donaldson, then gradient descent).

    python3 scripts/memguard.py --max-gb 3 -- .venv/bin/python3 scripts/calabi_yau/run_k3.py

Writes results/calabi_yau/k3_metrics.json and results/calabi_yau/k3_G.npz.

For each k: Donaldson's T-operator to the balanced metric, then Adam on the Monge-Ampere
residual  E(G) = <(eta/<eta> - 1)^2>  over G = L L^* (jax autodiff). sigma is reported on a
separate validation sample, so the descent cannot win by fitting its own points.
"""
from __future__ import annotations

import json
import os
import sys
import time
from pathlib import Path

os.environ.setdefault("XLA_FLAGS", "--xla_force_host_platform_device_count=1")
os.environ.setdefault("OMP_NUM_THREADS", "2")
import numpy as np

sys.path.insert(0, str(Path(__file__).parent))
import k3  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "results" / "calabi_yau"
KS = (1, 2, 3, 4, 5, 6)
N_TRAIN, N_VAL = 60000, 40000


def adam_refine(data: k3.K3Data, E, G, k, steps, lr=2e-3, log=print):
    import jax
    import jax.numpy as jnp
    import optax
    jax.config.update("jax_enable_x64", True)
    s, D = k3.eval_sections(data.Zc, E)
    s, D, J = jnp.asarray(s), jnp.asarray(D), jnp.asarray(data.J)
    dQ2, w = jnp.asarray(data.dQ2), jnp.asarray(data.w)
    n = len(E)
    tril = np.tril_indices(n)
    L0 = np.linalg.cholesky(G)
    params = {"re": jnp.asarray(L0.real[tril]), "im": jnp.asarray(L0.imag[tril])}

    def build(p):
        L = jnp.zeros((n, n), complex).at[tril].set(p["re"] + 1j * p["im"])
        return L @ L.conj().T

    def loss(p):
        Gm = build(p)
        Gs = s @ Gm.T
        S = jnp.real(jnp.sum(s.conj() * Gs, 1))
        A = jnp.einsum("pan,ab,pbm->pnm", D.conj(), Gm, D)
        b = jnp.einsum("pa,ab,pbm->pm", s.conj(), Gm, D)
        g = (A / S[:, None, None] - jnp.einsum("pn,pm->pnm", b.conj(), b)
             / S[:, None, None] ** 2) / k
        gl = jnp.einsum("pna,pnm,pmb->pab", J.conj(), g, J)
        det = jnp.real(gl[:, 0, 0] * gl[:, 1, 1] - gl[:, 0, 1] * gl[:, 1, 0])
        eta = det * dQ2
        m = jnp.sum(w * eta) / jnp.sum(w)
        return jnp.sum(w * (eta / m - 1) ** 2) / jnp.sum(w)

    opt = optax.adam(lr)
    st = opt.init(params)
    vg = jax.jit(jax.value_and_grad(loss))
    hist = []
    for it in range(steps):
        val, gr = vg(params)
        up, st = opt.update(gr, st)
        params = optax.apply_updates(params, up)
        hist.append(float(val))
        if it % 50 == 0:
            log(f"  k={k} adam {it}: E = {val:.6f}")
    Gn = np.asarray(build(params))
    return Gn / np.trace(Gn).real * n, hist


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    train, val = k3.K3Data(N_TRAIN, seed=1), k3.K3Data(N_VAL, seed=2)
    print(f"sampled {N_TRAIN}+{N_VAL} points in {time.time() - t0:.1f}s", flush=True)
    rec, mats = [], {}
    for k in KS:
        E = k3.monomials(k)
        if k == 1:
            G, hist = np.eye(4, dtype=complex), []
        else:
            E, G, hist = k3.balanced(train, k, iters=10, log=lambda m: print(m, flush=True))
        sig_bal, eta_bal = val.sigma(G, E, k)
        r = {"k": k, "N": len(E), "sigma_balanced": sig_bal, "donaldson_history": hist}
        mats[f"G_bal_{k}"] = G
        if 2 <= k <= 5:
            Ga, ah = adam_refine(train, E, G, k, steps=400 if k < 5 else 300,
                                 log=lambda m: print(m, flush=True))
            sig_opt, eta_opt = val.sigma(Ga, E, k)
            r |= {"sigma_optimized": sig_opt, "adam_loss": ah[::5]}
            mats[f"G_opt_{k}"] = Ga
        else:
            eta_opt = eta_bal
        q = np.quantile
        r["eta_quantiles_balanced"] = [float(q(eta_bal, t)) for t in (.01, .1, .5, .9, .99)]
        r["eta_quantiles_best"] = [float(q(eta_opt, t)) for t in (.01, .1, .5, .9, .99)]
        r["eta_sample_best"] = np.round(eta_opt[:4000], 4).tolist()
        r["eta_sample_balanced"] = np.round(eta_bal[:4000], 4).tolist()
        print(f"k={k} N={len(E)} sigma bal {sig_bal:.4f} opt {r.get('sigma_optimized')}"
              f"  [{time.time() - t0:.0f}s]", flush=True)
        rec.append(r)
        (OUT / "k3_metrics.json").write_text(json.dumps(
            {"surface": "Fermat quartic K3, z0^4+z1^4+z2^4+z3^4=0",
             "n_train": N_TRAIN, "n_val": N_VAL, "runs": rec}, indent=1))
        np.savez_compressed(OUT / "k3_G.npz", **mats)


if __name__ == "__main__":
    main()
