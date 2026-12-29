"""Check discovery against high precision replay and produce the ledger."""

import sys, csv, collections
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O")
splits = [2] if len(sys.argv) > 1 and sys.argv[1] == "alternate" else [0, 1]
rows = []
networks = set()
n = 0
for split in splits:
    counts = set()
    for p in sorted(Path(f"split{split}").glob("*.verified.csv")):
        logs = (
            p.with_name(p.name.replace("verified.csv", "discover.log"))
            .read_text()
            .splitlines()
        )
        counts.update(int(x.split(",")[0].split()[1]) for x in logs if "640 cases" in x)
        data = list(csv.DictReader(p.open()))
        found = list(
            csv.DictReader(p.with_name(p.name.replace("verified", "discover")).open())
        )
        assert [
            [v[k] for k in v if k not in ("vi", "vj", "lower", "i", "j", "y", "s")]
            for v in data
        ] == [
            [v[k] for k in v if k not in ("vi", "vj", "lower", "i", "j", "y", "s")]
            for v in found
        ]
        rows.extend(dict(split=split, **r) for r in data)
    assert counts == {a + i for i in range(96) for a in [31122600, 33122600, 35122600]}
    networks.update(counts)
    n += len(counts) * 640
assert len(rows) == len(
    set((r["split"], r["seed"], r["bank"], r["index"]) for r in rows)
)
with open("opportunities.csv", "w") as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
print(
    "Networks",
    len(networks),
    "tagged cases",
    n,
    len(rows),
    "gains",
    collections.Counter(r["cost"] for r in rows),
)
for name, data in [("all", rows)] + [
    (i, [r for r in rows if r["split"] == i]) for i in splits
]:
    print(
        name,
        len(data),
        len(set(r["seed"] for r in data)),
        [
            sum(int(r[h]) for r in data)
            for h in "miss2 miss9 miss9even miss12 miss15 miss15even miss174".split()
        ],
    )
print(
    "15 misses by network",
    collections.Counter(r["seed"] for r in rows if r["miss15"] == "1"),
)
for h in "miss9 miss12 miss15even".split():
    print("miss15,", h, collections.Counter((r["miss15"], r[h]) for r in rows))
print(
    "174 misses",
    [
        (r["seed"], r["bank"], r["index"], r["split"])
        for r in rows
        if r["miss174"] == "1"
    ],
)


def observations(path):
    with open(path) as f:
        rows = list(csv.DictReader(f))
        flags = [
            "cost",
            "miss2",
            "miss9",
            "miss9even",
            "miss12",
            "miss15",
            "miss15even",
            "miss174",
        ]
        keys = ["seed", "split", "bank", "index"]
        out = {tuple(t[k] for k in keys): tuple(t[k] for k in flags) for t in rows}
        assert len(rows) == len(out)
        return out


if splits == [0, 1]:
    assert observations("opportunities.csv") == observations(
        Path(__file__).with_name("opportunities.csv")
    )
    print("All reported opportunities and menu classifications match.")
else:
    assert observations("opportunities.csv") == observations(
        Path(__file__).with_name("alternate.csv")
    )
    assert len(rows) == 92 and [
        sum(int(r[k]) for r in rows)
        for k in (
            "miss2",
            "miss9",
            "miss9even",
            "miss12",
            "miss15",
            "miss15even",
            "miss174",
        )
    ] == [92, 42, 44, 24, 25, 26, 2]
    print("Alternate protocol reproduces the preliminary discrepancy.")
