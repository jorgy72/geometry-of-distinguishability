"""Recreate any consecutive range of the recurrent network seeds.
Training and gradient routines adapted from Michael's Geometry of Intelligence project.
"""

import os

for name in [
    "OMP_NUM_THREADS",
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "VECLIB_MAXIMUM_THREADS",
]:
    os.environ[name] = "1"
import numpy as np
from scipy.special import expit
import hashlib, sys, csv
from pathlib import Path


def rn(seed):
    return np.random.Generator(np.random.PCG64(seed))


DIM = 32
NUM = 800
T = 12
B = 96


def initialize(rng, d=DIM):
    V = rng.standard_normal((d, d))
    Q, R = np.linalg.qr(V)
    return {
        "w": Q * np.sign(R.diagonal()) * 1.05,
        "e": rng.normal(0, 0.5, (4, d)),
        "b": rng.normal(0, 0.12, d),
        "o": rng.normal(0, 1 / np.sqrt(d), (d, 2)),
        "r": np.zeros(2),
    }


def signs(rng, shape):
    return rng.integers(2, size=shape) * 2.0 - 1.0


def task(rng, t, b):
    x = np.zeros((t + 1, b, 4))
    x[0, :, :2] = signs(rng, (b, 2))
    x[1:, :, 2:] = signs(rng, (t, b, 2))
    c, d = x[0, :, :2].T
    y = np.empty((t, b, 2))
    y[:, :, 0] = np.where(c > 0, x[1:, :, 2], x[1:, :, 3])
    y[:, :, 1] = d
    return x, y


def step(p, h, x):
    return np.tanh(h @ p["w"] + x @ p["e"] + p["b"])


def states(p, x):
    h = np.zeros((len(x), x.shape[1], len(p["b"])))
    h[0] = np.tanh(x[0] @ p["e"] + p["b"])
    for k in range(1, len(x)):
        h[k] = step(p, h[k - 1], x[k])
    return h


def loss_grad(p, x, y, grad=True):
    h = states(p, x)
    a = h[1:] @ p["o"] + p["r"]
    loss = np.logaddexp(0.0, -a * y).mean()
    if not grad:
        return loss
    res = -y * expit(-a * y) / y.size
    z = np.zeros_like(h)
    z[1:] = res @ p["o"].T
    for j in range(len(x) - 1, 0, -1):
        z[j] *= 1 - h[j] ** 2
        z[j - 1] += z[j] @ p["w"].T
    z[0] *= 1 - h[0] ** 2
    flat = lambda v: v.reshape(-1, v.shape[-1])
    return loss, {
        "w": flat(h[:-1]).T @ flat(z[1:]),
        "e": flat(x).T @ flat(z),
        "b": z.sum((0, 1)),
        "o": flat(h[1:]).T @ flat(res),
        "r": res.sum((0, 1)),
    }


def check_gradient():
    rng = rn(19122220)
    p = initialize(rng, 5)
    x, y = task(rng, 4, 7)
    fl, g = loss_grad(p, x, y)
    eps = 1e-5
    out = {}
    for k, v in p.items():
        approx = np.zeros_like(v)
        for ix in np.ndindex(v.shape):
            old = v[ix]
            v[ix] = old + eps
            up = loss_grad(p, x, y, False)
            v[ix] = old - eps
            down = loss_grad(p, x, y, False)
            v[ix] = old
            approx[ix] = (up - down) / (2 * eps)
        out[k] = np.max(abs(approx - g[k]))
    assert max(out.values()) < 1e-8
    return out


def train(seed, trace):
    rng = rn(seed)
    p = initialize(rng)
    m = {k: np.zeros_like(v) for k, v in p.items()}
    r = {k: np.zeros_like(v) for k, v in p.items()}
    held, answers = task(rn(19122221), T, 256)

    def check(i):
        out = states(p, held)[1:] @ p["o"] + p["r"]
        alt = held[1:, :, 2] != held[1:, :, 3]
        w = (out * answers) > 0
        trace.append(
            dict(
                seed=seed,
                step=i,
                loss=np.logaddexp(0.0, -out * answers).mean(),
                rule_acc=w[:, :, 0].mean(),
                rule_conflict=w[:, :, 0][alt].mean(),
                tag_acc=w[:, :, 1].mean(),
            )
        )

    check(0)
    for i in range(1, NUM + 1):
        x, y = task(rng, T, B)
        loss, g = loss_grad(p, x, y)
        factor = min(
            1.0, 1.0 / max(np.sqrt(sum(np.sum(v * v) for v in g.values())), 1e-12)
        )
        for k in p:
            v = g[k] * factor
            m[k] = 0.9 * m[k] + 0.1 * v
            r[k] = 0.999 * r[k] + 0.001 * v * v
            p[k] -= (
                0.006 * (m[k] / (1 - 0.9**i)) / (np.sqrt(r[k] / (1 - 0.999**i)) + 1e-8)
            )
        if i % 100 == 0:
            check(i)
    return p


def run(start, stop, out):
    assert __debug__
    print("gradient", check_gradient(), flush=True)
    series = {}
    history = []
    for seed in range(start, stop):
        log = []
        p = train(seed, log)
        for k, v in p.items():
            series[f"s{seed}_{k}"] = v
        if (seed - start) % 8 == 7 or seed == stop - 1:
            print("through", seed, flush=True)
        history.append(log[-1])
    np.savez_compressed(out, **series)
    print("SHA256", hashlib.sha256(out.read_bytes()).hexdigest())
    with out.with_suffix(".csv").open("w", newline="") as f:
        d = csv.DictWriter(f, fieldnames=list(history[0]), lineterminator="\n")
        d.writeheader()
        d.writerows(history)


if __name__ == "__main__":
    run(int(sys.argv[1]), int(sys.argv[2]), Path(sys.argv[3]))
