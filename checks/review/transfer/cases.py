"""Tagged history banks for discovery and high precision replay."""

import csv
import sys
import numpy as np

streams = {
    31122600: (424242, 535353),
    33122600: (616161, 626262),
    35122600: (717171, 727272),
}


def streamset(base, split):
    # The alternate reconstruction draws the two changing banks from different
    # seeds in a single split. Only the two-split protocol matches the review.
    a, b = streams[base] if split == 2 else (streams[base][split], None)
    rng = np.random.default_rng(a)
    order = np.arange(128)
    common = 2 * ((order[None, :] >> np.maximum(0, 6 - np.arange(96)[:, None])) & 1) - 1
    agree = 2 * rng.integers(2, size=(96, 128)) - 1
    if b is not None:
        rng = np.random.default_rng(b)
    mixed = 2 * rng.integers(2, size=(96, 128, 2)) - 1
    return np.stack(
        [np.repeat(v[:, :, None], 2, axis=2) for v in (common, agree)] + [mixed]
    ).astype(np.int8)


def cases(base, split):
    bank = streamset(base, split)
    for b in range(3):
        for i in range(256):
            if b == 0 and ((i % 128) // 2).bit_count() % 2 == (split % 2):
                continue
            yield b, i, bank[b, :, i % 128]


def send(x, dtype):
    sys.stdout.buffer.write(np.array(x, dtype=dtype).tobytes())


def main(src, base, split, select):
    rows = list(cases(base, split))
    assert len(rows) == 640
    a = np.stack([x for b, i, x in rows], axis=1)
    tags = np.array([1 if i >= 128 else -1 for b, i, x in rows])
    chosen = set()
    if select:
        with open(select) as f:
            for r in csv.DictReader(f):
                chosen.add(tuple(int(r[c]) for c in ("seed", "bank", "index")))
    with np.load(src) as data:
        for seed in sorted({int(name.split("_")[0][1:]) for name in data.files}):
            idx = [
                j
                for j, (b, i, _) in enumerate(rows)
                if not select or (seed, b, i) in chosen
            ]
            if not idx:
                continue
            p = [data[f"s{seed}_{k}"] for k in "webor"]
            send([seed], "<u4")
            for x in p:
                send(x, "<f8")
            send([len(idx)], "<u4")
            if not select:
                W, E, B, O, R = p
                h = np.tanh(
                    np.array([-1.0, 1.0])[:, None] * E[0]
                    + tags[:, None, None] * E[1]
                    + B
                )
                for v in a:
                    h = np.tanh(h @ W + (v @ E[2:])[:, None, :] + B)
                full = np.floor(h * (1 << 48)).astype("<i8")
            for j in idx:
                b, i, x = rows[j]
                send([b, i], "<u4")
                if select:
                    send(x, "i1")
                else:
                    send(full[j], "<i8")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main(
        sys.argv[1],
        int(sys.argv[2]),
        int(sys.argv[3]),
        sys.argv[4] if len(sys.argv) > 4 else None,
    )
