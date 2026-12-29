"""Regenerate the README figure from the same input as demo.py."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from demo import GOOD, BAD, analyze, require  # noqa: E402


def picture():
    out = ['''<svg xmlns="http://www.w3.org/2000/svg" width="920" height="282" viewBox="0 0 920 282" role="img" aria-labelledby="t d">
<title id="t">The two densest four-vertex sets in each graph</title>
<desc id="d">In A the sets are disjoint. In B they meet at vertex 9. Only edges within a best four-set are drawn.</desc>
<rect width="920" height="282" rx="14" fill="#f5f8f9"/>
<path d="M460 24V258" stroke="#c7d5d9" stroke-width="2"/>
<g font-family="DejaVu Sans, Arial, sans-serif" text-anchor="middle" font-weight="bold">''']
    for code, graph, middle, color, offset in [
        ("A", GOOD, 230, "#00665e", 108), ("B", BAD, 690, "#984114", 76)
    ]:
        _, best, _ = analyze(graph)
        pair = best[4]
        require(len(pair) == 2, "expected exactly two best four-sets")
        shared = pair[0] & pair[1]
        require(shared == ({9} if code == "B" else set()), "unexpected overlap")
        subtitle = "Meet at vertex 9" if shared else "Disjoint"
        nodes, lines = {}, []
        for subset, side in zip(pair, (-1, 1)):
            cx = middle + side * offset
            edges = [(i, j) for j in subset for i in graph[j] if i in subset]
            require(len(edges) == 5, "expected a diamond")
            ends = sorted(v for v in subset if sum(v in e for e in edges) == 2)
            spine = sorted(subset - set(ends))
            if shared:
                ends.sort(key=lambda v: (v in shared) == (side == -1))
            nodes[ends[0]] = (cx - 76, 132)
            nodes[ends[1]] = (cx + 76, 132)
            nodes[spine[0]] = (cx, 81)
            nodes[spine[1]] = (cx, 183)
            lines.extend(edges)
        require(len(set(nodes.values())) == len(nodes), "node positions must be distinct")
        require(not shared or nodes[9] == (middle, 132), "misplaced shared vertex")
        out.append(f'<text x="{middle}" y="38" font-size="24" fill="#152d3f">Graph {code}</text>')
        for i, j in sorted(lines):
            x, y = nodes[i]
            X, Y = nodes[j]
            out.append(f'<path d="M{x} {y}L{X} {Y}" stroke="{color}" stroke-width="3"/>')
        for v, (x, y) in sorted(nodes.items()):
            bg, fg = (color, "white") if v in shared else ("white", "#152d3f")
            out.append(f'<circle cx="{x}" cy="{y}" r="20" fill="{bg}" stroke="{color}" stroke-width="2.5"/>')
            out.append(f'<text x="{x}" y="{y+7}" font-size="20" fill="{fg}">{v}</text>')
        out.append(f'<text x="{middle}" y="249" font-size="23" fill="{color}">{subtitle}</text>')
    return "\n".join(out + ["</g>", "</svg>", ""])


if __name__ == "__main__":
    (ROOT / "docs/best-sets.svg").write_text(picture(), encoding="utf-8")
