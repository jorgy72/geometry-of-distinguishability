"""Stand-alone certificate for one network, using only the Python standard library.

All matrix entries are exact binary64 numbers from case.json. Hidden states use
a 160-decimal fixed point recurrence. The last step uses integer enclosures for
every allowed overwrite. No BLAS, system tanh, training or optimizer is used.
Run without -O. The 174-point check is included.
"""

import hashlib
import json
from decimal import ROUND_HALF_EVEN, Context, Decimal
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be on")
raw = Path(__file__).with_name("case.json").read_bytes()
case = json.loads(raw)
print("Case SHA256", hashlib.sha256(raw).hexdigest(), flush=True)


def decode(v):
    if isinstance(v, list):
        return [decode(t) for t in v]
    n, d = float.fromhex(v).as_integer_ratio()
    assert H % d == 0
    return n * (H // d)


H = 10**160
W, E, B, O, R = [decode(case["weights"][k]) for k in "webor"]
w = list(zip(*W))
out = [a[0] for a in O]
assert len(w) == len(W) == len(B) == len(out) == 32 and len(E) == 4 and len(R) == 2
assert max(sum(map(abs, col)) for col in w) <= 12 * H
assert sum(map(abs, out)) <= 24 * H
assert (
    len(case["agreement"]) == 96
    and set(case["agreement"]) == set("+-")
    and case["tag"] == -1
)


# Decimal.exp is correctly rounded to nearest, ties to even. Input is exact.
def expfloor(a, places, scale, ctx):
    assert a >= 0
    n, d = Decimal(f"-{2 * a}e-{places}").exp(context=ctx).as_integer_ratio()
    return n * scale // d


ctx = Context(prec=165, rounding=ROUND_HALF_EVEN)


def activate(x):
    a = expfloor(abs(x), 160, H, ctx)
    t = (H - a) * H // (H + a)
    return -t if x < 0 else t


def hidden(c):
    h = [0] * 32
    err = 0
    for k, d in [(0, c)] + [(1, 1 if a == "+" else -1) for a in case["agreement"]]:
        v = [
            B[j] + d * E[2 * k][j] + (d if k else case["tag"]) * E[2 * k + 1][j]
            for j in range(32)
        ]
        h = [
            activate(v[j] + sum(a * b for a, b in zip(h, col)) // H)
            for j, col in enumerate(w)
        ]
        # Floor before tanh costs <=1 unit. expfloor costs <2, scaled by
        # at most 2 in (1-u)/(1+u). Final floor costs <=1. tanh is 1-Lipschitz.
        err = 12 * err + 6
    assert err * 10**50 < H
    return h


h = [hidden(-1), hidden(1)]
# Evaluate tanh of a fixed-point endpoint, by multiplying 5 factors of exp.
# The error in exp is <5*2+4 = 14 units. Derivative at most 2 and a floor
# give absolute error <=29 units. We use 32. All multiplications are exact.
Q = 10**12
short = Context(prec=24, rounding=ROUND_HALF_EVEN)
tab = [[expfloor(i * 1000**k, 12, Q, short) for i in range(1000)] for k in range(4)]
tab.append([expfloor(i * Q, 12, Q, short) for i in range(64)])


def tanh(x):
    a = abs(x)
    assert a < 64 * Q
    z = tab[0][a % 1000]
    a //= 1000
    for j in (1, 2, 3):
        z = z * tab[j][a % 1000] // Q
        a //= 1000
    z = z * tab[4][a] // Q
    z = (Q - z) * Q // (Q + z)
    return -z if x < 0 else z


base = [[[v * e * Q // (H * H) for e in W[i]] for i, v in enumerate(hc)] for hc in h]
origin = {
    y: [
        [
            sum(row[j] for row in u) + (B[j] + y * (E[2][j] - E[3][j])) * Q // H
            for j in range(32)
        ]
        for u in base
    ]
    for y in (-1, 1)
}
target = Q * H // 10


def constants(y, ids):
    return [
        [a - sum(base[c][i][j] for i in ids) for j, a in enumerate(org)]
        for c, org in enumerate(origin[y])
    ]


def bounds(cs, lows, highs):
    lo = [R[0] * Q] * 2
    hi = lo.copy()
    for j, v in enumerate(out):
        # 32 floors plus the bias floor. Hidden error adds <1 unit.
        a = cs[0][j] + lows[j] - 1
        b = cs[0][j] + highs[j] + 34
        c = cs[1][j] + lows[j] - 1
        d = cs[1][j] + highs[j] + 34
        if v >= 0:
            lo[0] += v * (tanh(a) - 32)
            hi[0] += v * (tanh(b) + 32)
            lo[1] += v * (tanh(c) - 32)
            hi[1] += v * (tanh(d) + 32)
        else:
            lo[0] += v * (tanh(b) + 32)
            hi[0] += v * (tanh(a) - 32)
            lo[1] += v * (tanh(d) + 32)
            hi[1] += v * (tanh(c) - 32)
    return lo, hi


def success():
    ids = tuple(i for i, num in case["edits"])
    den = case["denominator"]
    assert len(ids) == len(set(ids)) == 2 and all(
        0 <= i < 32 and abs(num) <= den for i, num in case["edits"]
    )
    assert case["challenge"] in (-1, 1)
    cs = constants(case["challenge"], ids)
    u = [
        sum(W[i][j] * num * Q // (H * den) for i, num in case["edits"])
        for j in range(32)
    ]
    lo, hi = bounds(cs, u, u)
    assert min(lo[0], -hi[1]) > target
    print(
        "Off-menu witness margin, lower bound (rounded down)",
        min(lo[0], -hi[1]) * 10**9 // (Q * H),
        "/ 1,000,000,000",
        flush=True,
    )


success()


# Enclose each entire interval of single-coordinate edits. If no such
# edit works, the explicit two-coordinate action attains the continuum optimum.
def reject_one():
    den = 1 << 32
    boxes = 0
    up = -(10**500)
    for i in range(32):
        for y in (-1, 1):
            cs = constants(y, [i])
            todo = [(-den, den)]
            while todo:
                a, b = todo.pop()
                boxes += 1
                lo = [min(a * z, b * z) * Q // (den * H) for z in W[i]]
                hi = [max(a * z, b * z) * Q // (den * H) for z in W[i]]
                l, u = bounds(cs, lo, hi)
                cap = max(min(-l[0], u[1]), min(u[0], -l[1]))
                if cap < target:
                    up = max(cap, up)
                    continue
                assert b - a > 1, ("single edit undecided", i, y, a, b)
                c = (a + b) // 2
                todo.extend([(a, c), (c, b)])
    print(
        "All real one-coordinate edits excluded in",
        boxes,
        "boxes. Upper bound",
        -((-up) * 10**12 // (Q * H)),
        "/ 1,000,000,000,000",
        flush=True,
    )


reject_one()


def verify(menu, den):
    m = len(menu)
    assert menu == sorted(set(menu)) and min(menu) == -den and max(menu) == den
    # Each entry is the exact floor of an edited term, in units of 1/Q.
    terms = [[[z * n * Q // (H * den) for z in row] for n in menu] for row in W] + [
        [[0] * 32]
    ]
    total = 0
    upper = -(10**500)
    boxes = 0
    for k in range(3):
        for ids in combinations(range(32), k):
            A, B = (terms[(ids + (-1, -1))[p]] for p in (0, 1))
            for y in (-1, 1):
                cs = constants(y, ids)
                todo = [(0, len(A) - 1, 0, len(B) - 1)]
                while todo:
                    a, b, c, d = todo.pop()
                    boxes += 1
                    # Each term is monotone in a single menu value. Endpoint extrema
                    # bound every point, even if different summands attain them differently.
                    l = []
                    u = []
                    for v, x, z, t in zip(A[a], A[b], B[c], B[d]):
                        l.append(min(v, x) + min(z, t))
                        u.append(max(v, x) + max(z, t))
                    lo, hi = bounds(cs, l, u)
                    cap = max(min(-lo[0], hi[1]), min(hi[0], -lo[1]))
                    if cap < target:
                        total += (b - a + 1) * (d - c + 1)
                        upper = max(cap, upper)
                    elif b - a >= d - c and b > a:
                        s = (a + b) // 2
                        todo.extend([(a, s, c, d), (s + 1, b, c, d)])
                    elif d > c:
                        s = (c + d) // 2
                        todo.extend([(a, b, c, s), (a, b, s + 1, d)])
                    else:
                        raise ValueError(("unresolved", m, ids, y, a, c))
    expected = 2 * (1 + 32 * m + 496 * m * m)
    assert total == expected and upper < target
    print(
        "Menu",
        m,
        "excluded",
        total,
        "actions,",
        boxes,
        "boxes, margin upper bound (rounded up)",
        -((-upper) * 10**12 // (Q * H)),
        "/ 1,000,000,000,000",
        flush=True,
    )


verify(
    [
        -8388608,
        -8290745,
        -8170497,
        -8036587,
        -7649565,
        -6455561,
        -6174721,
        -5778704,
        -5224449,
        -622080,
        6177050,
        7396066,
        7828478,
        8208896,
        8388608,
    ],
    2**23,
)
verify([-512, -496, -442, -353, -39, 398, 421, 470, 512], 512)
verify(
    [-4096, -3992, -3967, -3866, -3528, -3295, -2825, -307, 3196, 3366, 3679, 4096],
    4096,
)
verify(list(range(-173, 174, 2)), 173)
print(
    "Continuum optimum exactly two. None of these menus permits detection at cost 0, 1 or 2."
)
