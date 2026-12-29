"""Rebuild docs/Brief.pdf from the public demo. Optional dependency reportlab 4.4.9."""
from pathlib import Path
from xml.etree import ElementTree
import re

from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase.pdfmetrics import stringWidth
from reportlab.lib.utils import simpleSplit

from figure import picture

ROOT = Path(__file__).resolve().parents[1]
W, H = 540, 760
LEFT, RIGHT = 33, W - 33
WIDTH = RIGHT - LEFT
INK, GREEN, CLAY = "#152D3F", "#00665E", "#984114"
MUTE, RULE, BG = "#435B65", "#B6C9CB", "#F1F6F5"
BODY, BOLD, TITLE = "Helvetica", "Helvetica-Bold", "Times-Roman"


def text(x, top, value, font=BODY, size=13, color=INK, align="left", within=None):
    width = stringWidth(value, font, size)
    start = x - width * {"left": 0, "center": .5, "right": 1}[align]
    assert start >= 12 and start + width <= W - 12 and 10 <= top <= H - 8, value
    if within:
        assert width <= within, value
    c.setFillColor(HexColor(color))
    c.setFont(font, size)
    c.drawString(start, H - top, value)


def line(x, t, X, T, color=RULE, weight=.8):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(weight)
    c.line(x, H-t, X, H-T)


def paragraph(y, s, limit, size=13, leading=18, x=LEFT, width=WIDTH, color=INK):
    end = y
    for row in simpleSplit(s, BODY, size, width):
        text(x, end, row, size=size, color=color, within=width+.01)
        end += leading
    assert end - leading <= limit, (s, end - leading, limit)


def block(x, y, w, h):
    c.setFillColor(HexColor(BG))
    c.roundRect(x, H-y-h, w, h, 8, stroke=0, fill=1)


def page(i, subject):
    c.bookmarkPage(str(i))
    c.addOutlineEntry(subject, str(i))
    text(LEFT, 32, "GEOMETRY OF DISTINGUISHABILITY", BOLD, 10, GREEN)
    text(RIGHT, 32, subject.upper(), BOLD, 10, MUTE, "right")
    line(LEFT, 46, RIGHT, 46, INK)
    line(LEFT, 710, RIGHT, 710, INK)
    text(LEFT, 732, "Michael Jorgensen   /   AI-assisted research draft   /   Independent review invited",
         size=10, color=MUTE)
    text(RIGHT, 732, f"{i} / 2", BOLD, 10, GREEN, "right")


def diagram(y):
    """Draw the same data-checked graph elements as the SVG in the readme."""
    scale = WIDTH / 920
    block(LEFT, y, WIDTH, 282*scale)
    line(W/2, y+10, W/2, y+134)
    for obj in ElementTree.fromstring(picture()).iter():
        a = obj.attrib
        if obj.tag.endswith("path") and a.get("d", "").startswith("M") and "L" in a["d"]:
            x1,y1,x2,y2 = map(float, re.findall(r"[0-9.]+", a["d"]))
            line(LEFT+x1*scale, y+y1*scale, LEFT+x2*scale, y+y2*scale, a["stroke"], 1.7)
        if obj.tag.endswith("circle"):
            c.setStrokeColor(HexColor(a["stroke"]))
            c.setFillColor(HexColor("#ffffff" if a["fill"] == "white" else a["fill"]))
            c.setLineWidth(1.2)
            c.circle(LEFT+int(a["cx"])*scale,H-y-int(a["cy"])*scale,10.3,stroke=1,fill=1)
        if obj.tag.endswith("text"):
            color = "#ffffff" if a["fill"] == "white" else a["fill"]
            text(LEFT+int(a["x"])*scale,y+int(a["y"])*scale,obj.text,
                 BOLD,int(a["font-size"])*scale,color,"center")


def graphs():
    page(1, "A counterexample")
    text(LEFT, 94, "Two graphs, one histogram", TITLE, 35)
    paragraph(127, "Pick any number of vertices. Draw a set of that size at random and count its internal edges. Every possible count has the same probability on these two graphs, at every size.", 176, 14, 19)
    text(LEFT, 199, "What happens when you have to keep your choices?", BOLD, 15, INK)
    diagram(218)
    paragraph(384, "The two best four-vertex sets in each graph. Only their internal edges are shown. Each full graph has eleven vertices and twenty-two edges.", 407, 11.5, 16, color=MUTE)
    line(LEFT, 423, RIGHT, 423)
    text(LEFT, 450, "Graph A", BOLD, 14, GREEN)
    text(LEFT+92, 450, "1,728 winning orders", BOLD, 14)
    paragraph(473, "You can add vertices one at a time and keep the largest possible number of edges at every step. One such order is 10, 7, 4, 3, 9, 5, 0, 2, 8, 6, 1.", 514)
    text(LEFT, 534, "Graph B", BOLD, 14, CLAY)
    text(LEFT+92, 534, "No winning order", BOLD, 14)
    paragraph(557, "Every best set of four includes vertex 9. Every best set of seven leaves it out. No matter what you do in between, you would have to undo a choice.", 599)
    block(LEFT, 610, WIDTH, 79)
    paragraph(631, "Lean proves that all the histograms agree and that only A admits a winning order. The Python demo counts all the orders. Open explore.html to compare sizes 4 and 7.", 674, 12.4, 17, LEFT+13, WIDTH-26)
    c.showPage()


def problem():
    page(2, "An open question")
    text(LEFT, 94, "Can four pairs be enough?", TITLE, 35)
    paragraph(126, "A different experiment uses seven vertices. A box contains an unknown mix of graph types. A draw selects a graph and shuffles its labels. Your goal is to recover the probability of each of the 1,044 types.", 176, 14, 19)
    text(LEFT, 205, "The rules", BOLD, 15, GREEN)
    paragraph(230, "One question names two sets of labels and counts edges between them. Edges inside their intersection count twice. A question is nested when one of its sets contains the other.", 271)
    paragraph(300, "Ask a pair of questions on the same labeled draw. You are given their exact joint distribution. Each pair is chosen in advance. No answers are linked across different pairs.", 341)
    block(LEFT, 360, WIDTH, 117)
    text(LEFT+13, 383, "What the finite checks establish", BOLD, 14, GREEN)
    paragraph(405, "Three pairs cannot recover every mix. Four work with unrestricted sets. Our nested design uses five pairs. Drop the fifth and the other four give identical answer probabilities for two populations. Each contains 307 graph types. They share none.", 457, 13, 17, LEFT+13, WIDTH-26)
    text(LEFT, 505, "What would settle it?", BOLD, 15, GREEN)
    paragraph(529, "Find four nested pairs whose answer matrix has full rank over the rationals, or prove that every such design fails. An earlier reference that answers this question is equally useful.", 571)
    line(LEFT, 595, RIGHT, 595)
    text(LEFT, 619, "Where to begin in the repository", BOLD, 14)
    for i, (path, desc) in enumerate([
        ("Challenge.lean", "Proved example and precise open statement"),
        ("design.html", "Try the four pairs, then add the fifth"),
        ("docs/CHALLENGES.md", "Encoding, commands and failed shortcut"),
        ("docs/EVIDENCE.md", "Proof scope, caveats and negative findings"),
    ]):
        text(LEFT, 640+18*i, path, "Courier-Bold", 11.4, GREEN)
        text(LEFT+163, 640+18*i, desc, size=12.1)
    c.showPage()


if __name__ == "__main__":
    c = Canvas(str(ROOT / "docs/Brief.pdf"), pagesize=(W,H), pageCompression=1, invariant=1)
    c.setTitle("Geometry of Distinguishability | A counterexample and an open question")
    c.setAuthor("Michael Jorgensen research project")
    c.setSubject("Two graphs, one histogram, and the nested-pair problem")
    graphs()
    problem()
    c.save()
