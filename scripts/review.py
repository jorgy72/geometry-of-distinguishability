"""Render the v0.1.2 illustrated update and README graph diagram."""

from pathlib import Path

from reportlab.lib.colors import HexColor as c
from reportlab.lib.utils import simpleSplit
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

for key, name in [
    ("S", "Sans-Regular"),
    ("B", "Sans-Bold"),
    ("R", "Serif-Regular"),
    ("I", "Serif-Italic"),
    ("M", "Mono-Regular"),
]:
    fm.registerFont(
        TTFont(key, "/usr/share/fonts/truetype/liberation/Liberation" + name + ".ttf")
    )
W, H = 612, 792
docs = Path(__file__).resolve().parents[1] / "docs"
d = Canvas(str(docs / "Review.pdf"), pagesize=(W, H), invariant=1, pageCompression=1)
d.setTitle(
    "Geometry of Distinguishability | What equal ranks and fitted settings can hide"
)
d.setAuthor("Michael Jorgensen research project | Codex follow-up")
ink = "#152D39"
teal = "#06655C"
muted = "#425865"
rust = "#A54426"
cream = "#FAF8F1"
rule = "#C9D1CD"
ghost = "#E3F0EC"
tan = "#F9E8DC"
gold = "#EBA85B"
repo = "https://github.com/jorgy72/geometry-of-distinguishability"


def box(x, y, w, h, color):
    d.setFillColor(c(color))
    d.rect(x, H - y - h, w, h, stroke=0, fill=1)


def label(x, y, s, font="S", size=11.5, color=ink, align="left", limit=None):
    width = fm.stringWidth(s, font, size)
    if limit and width > limit:
        print("Width warning", width, limit, s[:65])
    if align == "center":
        x -= width / 2
    elif align == "right":
        x -= width
    assert x >= 2 and x + width < W - 1, (x, width, s)
    d.setFillColor(c(color))
    d.setFont(font, size)
    d.drawString(x, H - y, s)


def line(x, y, a, b, co=rule, w=0.75):
    d.setStrokeColor(c(co))
    d.setLineWidth(w)
    d.line(x, H - y, a, H - b)


def para(x, y, s, width=524, font="S", size=12.5, lead=17, color=ink):
    ls = simpleSplit(s, font, size, width)
    for t in ls:
        label(x, y, t, font, size, color)
        y += lead
    return y


def start(k, what):
    box(0, 0, W, H, "#FFFEFA")
    box(0, 0, W, 6, teal)
    label(44, 36, "GEOMETRY OF DISTINGUISHABILITY", "B", 10, teal)
    label(568, 36, what, "B", 10, muted, "right")
    line(44, 49, 568, 49)
    line(44, 747, 568, 747)
    label(
        44,
        766,
        "Research update     /     29 December 2026     /     v0.1.2",
        "S",
        9.5,
        muted,
    )
    label(
        568,
        766,
        f"Michael Jorgensen     /     Codex recheck       {k}   of   4",
        "B",
        9.3,
        muted,
        "right",
    )
    d.linkURL(
        repo + "/blob/v0.1.2/docs/REVIEW.md", (42, 18, 320, 39), relative=0, thickness=0
    )


def h(y, s):
    label(44, y, s, "B", 14.2, teal)


def head(s):
    label(44, 91, s, "R", 28, ink, limit=524)


def row(y, widths, values, bg=None, bold=False, headings=False, numeric=True):
    if bg:
        box(44, y, 524, 26, bg)
    x = 44
    for j, (w, v) in enumerate(zip(widths, values)):
        right = numeric and j > 0
        label(
            x + w - 10 if right else x + 10,
            y + 17.7,
            v,
            "B" if bold or headings else "S",
            10.4 if headings else 11.4,
            "#FFFFFF" if headings else ink,
            "right" if right else "left",
            w - 15,
        )
        x += w
    line(44, y + 26, 568, y + 26, rule, 0.52)


drawings = []


def graph(mask, cx, cy, points, name):
    drawings.append((mask, points, name))
    scale = 0.845
    pts = [(cx + (x - 66) * scale, cy + (y - 52) * scale) for x, y in points]
    twins = mask == 102188
    for j in range(7):
        for i in range(j):
            if mask >> (j * (j - 1) // 2 + i) & 1:
                line(*pts[i], *pts[j], rust if twins and j in (5, 6) else muted, 1.65)
    for j, (x, y) in enumerate(pts):
        hot = twins and j in (5, 6)
        d.setFillColor(c(gold if hot else ink))
        d.circle(x, H - y, 8.3, fill=1, stroke=0)
        label(x, y + 3.3, str(j), "B", 9.6, ink if hot else "#FFFFFF", "center")
    label(cx, cy + 65, name + "    /    " + str(mask), "M", 10, muted, "center")


start(1, "01    /    SMALL COUNTEREXAMPLE")
head("Four pairs of questions miss the twins")
end = para(
    44,
    121,
    "Pick population A or B. Flip a fair coin to choose one of its graphs, then randomly relabel the seven vertices. Each of four prescribed pairs of questions gives exactly the same joint distribution under A and B. Yet only B can produce two degree-two vertices with the same neighbors.",
)
for j, ct in enumerate([172, 440]):
    box(ct - 126, 194, 252, 330, cream)
    label(
        ct,
        218,
        "POPULATION " + ("B" if j else "A") + "     /     HALF OF EACH GRAPH",
        "B",
        10,
        teal,
        "center",
    )
graph(
    104108,
    172,
    281,
    [(0, 96), (132, 96), (66, 56), (66, 0), (118, 32), (37, 78), (66, 103)],
    "A1",
)
graph(
    106280,
    172,
    434,
    [(43, 22), (0, 86), (94, 84), (94, 22), (134, 53), (43, 84), (0, 20)],
    "A2",
)
graph(
    102188,
    440,
    281,
    [(43, 9), (43, 94), (99, 94), (99, 9), (136, 52), (1, 52), (72, 52)],
    "B1",
)
graph(
    106208,
    440,
    434,
    [(67, 7), (67, 98), (57, 53), (26, 53), (0, 53), (91, 53), (134, 53)],
    "B2",
)
h(551, "A difference you can see")
end = para(
    44,
    572,
    "All four graphs have nine edges and the same degree sequence. In B1, vertices 5 and 6 both have exactly two neighbors, 0 and 1. None of the other three graphs has such a pair. This property has probability 0 in A and ½ in B.",
    size=12.1,
    lead=16,
)
h(641, "A single different question reveals it")
end = para(
    44,
    662,
    "Choose five labels and mark two of them. Count edges from the two to the five, counting edges between the marked vertices twice. The probability of zero is 0 in A and 1/420 in B. The marked pair must be the twins and the two omitted vertices their neighbors.",
    size=12.1,
    lead=16,
)
label(
    44,
    731,
    "Exact check    /    checks/review/graphs/collision.py    /    10,080 equally likely labeled draws per population",
    "B",
    10.1,
    muted,
)
d.showPage()
start(2, "02    /    GRAPH RECOVERY")
head("One rank closer, nine dimensions short")
end = para(
    44,
    122,
    "An unknown population can assign weight to any of 1,044 graph types. Full recovery requires 1,044 independent columns in the matrix of outcome counts. Each design proposed by Claude Opus reaches 1,035, one above the four-word example in v0.1.1.",
)
for i, (words, description) in enumerate(
    [
        (
            "17ccfff   337ddff   377cdff   37dddff",
            "Design 1   /   fails on the two populations on page 1",
        ),
        (
            "337cdff   337dfff   377cdff   377ddff",
            "Design 2   /   a different selection of nested questions",
        ),
    ]
):
    y = 181 + i * 57
    box(44, y, 524, 50, cream)
    label(55, y + 17, description, "B", 10.2, muted)
    label(55, y + 36, words, "M", 12.2, ink)
    label(557, y + 36, "1,035", "B", 14, teal, "right")
h(320, "What the exact calculation establishes")
end = para(
    44,
    342,
    "Pair each graph with its complement. The number of possible edges is odd, so no graph can have the same edge count as its complement. This gives 522 pairs. Taking differences and sums of their columns separates the matrix into two parts of rank 517 and 518. For each design, the bundle supplies five independent missing directions in the first part and four in the second.",
    size=12.1,
    lead=16,
)
h(432, "What the exhaustive search establishes")
end = para(
    44,
    453,
    "The Opus code reduces 6,435 nested choices to 3,312 after swapping questions. It searches for rank in the difference part. Full recovery requires 522 there. The two runs use different cutoffs.",
    size=12.1,
    lead=16,
)
widths = [112, 94, 127, 93, 98]
row(
    500,
    widths,
    ["Prime", "Cutoff", "Final trials", "Best seen", "At cutoff"],
    teal,
    headings=True,
)
row(526, widths, ["1,000,003", "522", "22,255", "517", "0"])
row(552, widths, ["1,299,709", "518", "46,463", "517", "0"], cream)
end = para(
    44,
    600,
    "Final trials count the branches left after pruning. The second run rules out rank 518 or more modulo its prime. A rationally nonzero determinant can vanish after reduction. Five nested pairs are known to work. Whether four suffice over the rationals remains open.",
    size=12.1,
    lead=16,
)
box(44, 664, 524, 65, ghost)
label(55, 684, "Next mathematical step", "B", 11.5, teal)
para(
    55,
    702,
    "Certify every rank bound used for pruning and every surviving design over the rationals. The two exact examples alone cannot exclude other designs.",
    498,
    "S",
    11.2,
    14.5,
)
d.showPage()
start(3, "03    /    ADDING ONE QUESTION AT A TIME")
head("Equal ranks hide different information")
end = para(
    44,
    122,
    "Both designs leave nine unknown directions. Now allow one extra question on a fresh draw. Its own distribution is known, with no information about how its answer relates to earlier answers. How much of the gap can it close?",
)
h(191, "Try all 36 sizes")
end = para(
    44,
    213,
    "A single nested question picks a set of up to seven vertices and marks some of them. There are 36 size combinations, including empty sets. We checked every one.",
    size=12.1,
    lead=16,
)
widths = [152, 93, 143, 136]
row(
    260,
    widths,
    ["Design", "Starting rank", "Best one extra", "All 36 extra"],
    teal,
    headings=True,
)
row(286, widths, ["Design 1", "1,035", "1,037", "1,038"])
row(312, widths, ["Design 2", "1,035", "1,043", "1,044"], ghost, True)
h(375, "Design 1 keeps a blind spot")
end = para(
    44,
    397,
    "Only two single questions distinguish the populations on page 1. Both include five vertices. One marks two of them, the other marks three. Either raises the rank by two. Even all 36 distributions combined leave six directions unresolved.",
    size=12.2,
    lead=16,
)
h(478, "Design 2 needs exactly two extra questions")
end = para(
    44,
    500,
    "Include six vertices and mark three. This question alone recovers eight directions. Then include five and mark two. This recovers the final direction. The two distributions can be measured on separate draws. No single question succeeds on its own.",
    size=12.2,
    lead=16,
)
box(44, 570, 524, 78, cream)
label(55, 591, "Why this leaves the challenge open", "B", 11.5, teal)
para(
    55,
    610,
    "The challenge allows four joint distributions in total. The two additional observations change what we get to measure. Their success tells us exactly how to complete Design 2 under the expanded rules.",
    498,
    "S",
    11.3,
    14.6,
)
end = para(
    44,
    684,
    "Two independent calculations agree. One projects each new observation onto the nine missing directions. The other recomputes ranks from the full count matrices. Both use exact integer arithmetic.",
    size=11.2,
    lead=14.6,
    color=muted,
)
d.showPage()
start(4, "04    /    TRANSFER TO NEW NETWORKS")
head("A fitted menu can fail on a new network")
end = para(
    44,
    120,
    "In the original experiment, a single list of 15 dial settings matched the cost of a continuous dial on 480 specified networks. Freezing that list and applying it to new networks exposes failures. The original finite result still stands.",
    size=12.3,
    lead=16.5,
)
h(193, "The counts reproduce with both tags")
end = para(
    44,
    214,
    "We tested 288 new networks on two splits of 320 histories each. Every history has two tag signs. That gives 184,320 network–history combinations and 368,640 tagged cases. The dial beat the endpoints in 173 cases found across 47 networks.",
    size=12.1,
    lead=16,
)
widths = [227, 88, 88, 121]
row(270, widths, ["Menu", "Split 0", "Split 1", "Total misses"], teal, headings=True)
for i, (n, s0, s1) in enumerate(
    [
        ("Endpoints only", 90, 83),
        ("Nine fitted", 41, 33),
        ("Nine evenly spaced", 44, 34),
        ("Twelve fitted", 22, 17),
        ("Fifteen fitted", 25, 21),
        ("Fifteen evenly spaced", 27, 20),
        ("174 evenly spaced", 2, 0),
    ]
):
    row(
        296 + 26 * i,
        widths,
        [n, str(s0), str(s1), str(s0 + s1)],
        ghost if i == 4 else (cream if i % 2 else None),
        bold=i == 4,
    )
end = para(
    44,
    501,
    "The fitted 15 missed 46 of 173 opportunities (26.6%). Seed 31122692 alone contributed 22 misses. Excluding it as a sensitivity check flips the comparison. The fitted 15 miss 24 of the remaining 146 opportunities and the fitted 12 miss 30. This does not establish a general ranking.",
    size=11.9,
    lead=15.8,
)
box(44, 565, 524, 101, cream)
label(
    55,
    585,
    "One reproducible failure    /    seed 31122616, split 0, bank 1, index 58",
    "B",
    11.6,
    teal,
)
end = para(
    55,
    606,
    "Set coordinates 1 and 23 (zero-based) to −1 and 19/27, with challenge −1. Detection needs a margin of 0.1. These edits reach at least 0.10097949. Even the best permitted action at this cost falls below 0.09936 with the fitted 15 and below 0.09990 with the 174-point grid. No single real edit works.",
    500,
    "S",
    11.5,
    15,
)
end = para(
    44,
    690,
    "A floating-point screen found the 173 opportunities. Each was replayed at high precision. The screen may miss other opportunities. The single-case checker uses independent numerical bounds and the stored weights. Only detection was tested.",
    524,
    "S",
    10.9,
    14.1,
    muted,
)
d.showPage()
d.save()


# Reuse the coordinates in the PDF to keep the two illustrations consistent.
svg = [
    '<svg xmlns="http://www.w3.org/2000/svg" width="872" height="228" viewBox="0 0 872 228" role="img" aria-labelledby="t d">',
    '<title id="t">Two fair mixtures of seven-vertex graphs</title>',
    '<desc id="d">Only B1 has two vertices of degree two with the same neighbors. These are 5 and 6, joined to 0 and 1.</desc>',
    '<rect width="872" height="228" rx="12" fill="#faf8f1"/>',
    '<path d="M436 16V212" stroke="#c9d1cd"/>',
    '<g font-family="Arial, sans-serif" text-anchor="middle" font-weight="600">',
]
for g, letter in enumerate("AB"):
    svg.append(
        f'<text x="{218 + 436 * g}" y="30" fill="{teal}" font-size="17">Population {letter}</text>'
    )
for k, (mask, points, name) in enumerate(drawings):
    xoff = 109 + 218 * k
    svg.append(f'<g transform="translate({xoff - 66},60)">')
    for j, (x, y) in enumerate(points):
        for i, (u, v) in enumerate(points[:j]):
            if mask >> (j * (j - 1) // 2 + i) & 1:
                col = rust if name == "B1" and j in (5, 6) else muted
                svg.append(
                    f'<line x1="{u}" y1="{v}" x2="{x}" y2="{y}" stroke="{col}" stroke-width="2.2"/>'
                )
    for j, (x, y) in enumerate(points):
        hot = name == "B1" and j in (5, 6)
        color = gold if hot else ink
        fg = ink if hot else "#ffffff"
        svg.append(
            f'<circle cx="{x}" cy="{y}" r="10" fill="{color}"/><text x="{x}" y="{y + 4}" fill="{fg}" font-size="12">{j}</text>'
        )
    svg.append(
        f'<text x="66" y="143" font-size="14" fill="{muted}">{name} · {mask}</text></g>'
    )
svg.append("</g></svg>")
(docs / "twins.svg").write_text(chr(10).join(svg) + chr(10))
