#!/usr/bin/env python3
"""Draw the summary figure media/conjecture30.svg (render to PNG with rsvg-convert).

    python3 -I scripts/make_figure.py media/conjecture30.svg
    rsvg-convert -w 3200 media/conjecture30.svg -o media/conjecture30.png

Pure standard library.  The figure has three bands: the question (with the definition of a
bichromatic-forbidding graph, the diamond as an example, and the three operations), the 19-vertex
counterexample M with the forcing chain of Proposition 8, and the infinite family obtained from M
by Operation B.  The drawing of M is computed, not hand placed: a Tutte embedding with the outer
4-cycle on a square, followed by a smoothing that keeps every inner face positively oriented (so
the drawing stays planar).
"""
import math
import sys

# ---------------------------------------------------------------------------------------------
# The graph M (rotation system of Section 4 of the paper) and the forcing chain of Proposition 8
# ---------------------------------------------------------------------------------------------
ROT = {
    0: [1, 14, 18, 17, 3], 1: [0, 2, 15, 14], 2: [1, 3, 16, 15], 3: [0, 17, 16, 2],
    4: [12, 13, 8, 6, 5], 5: [12, 4, 6, 9, 16], 6: [4, 8, 7, 9, 5], 7: [6, 8, 10, 11, 9],
    8: [13, 10, 7, 6, 4], 9: [16, 5, 6, 7, 11], 10: [13, 15, 11, 7, 8], 11: [15, 16, 9, 7, 10],
    12: [4, 5, 16, 17, 18, 13], 13: [10, 8, 4, 12, 18, 14, 15], 14: [13, 18, 0, 1, 15],
    15: [11, 10, 13, 14, 1, 2, 16], 16: [12, 5, 9, 11, 15, 2, 3, 17], 17: [0, 18, 12, 16, 3],
    18: [0, 14, 13, 12, 17],
}
OUTER = [0, 1, 2, 3]
EDGES = sorted({(min(a, b), max(a, b)) for a in ROT for b in ROT[a]})
TRIS = sorted({tuple(sorted((a, b, c))) for a in ROT for b in ROT[a] for c in ROT[a]
               if b < c and c in ROT[b]})
assert len(EDGES) == 50 and len(TRIS) == 32

# colours: outer cycle A, B, A, B; then each vertex is forced, in this order
COLOUR = {0: "A", 1: "B", 2: "A", 3: "B", 17: "C", 16: "D", 15: "C", 14: "D", 18: "B", 12: "A"}
ORDER = [17, 16, 15, 14, 18, 12]
STUCK = 13
for v in ORDER[1:]:      # every forced vertex sees the three other colours
    seen = {COLOUR[w] for w in ROT[v] if w in COLOUR and (w in OUTER or ORDER.index(w) < ORDER.index(v))}
    assert seen == set("ABCD") - {COLOUR[v]}, (v, seen)
assert {COLOUR[w] for w in ROT[STUCK] if w in COLOUR} == set("ABCD")


# ---------------------------------------------------------------------------------------------
# Layout
# ---------------------------------------------------------------------------------------------
def area(p, t):
    (ax, ay), (bx, by), (cx, cy) = p[t[0]], p[t[1]], p[t[2]]
    return 0.5 * ((bx - ax) * (cy - ay) - (cx - ax) * (by - ay))


def layout():
    pos = {0: (0.0, 1.0), 1: (1.0, 1.0), 2: (1.0, 0.0), 3: (0.0, 0.0)}
    inner = [v for v in ROT if v not in pos]
    for v in inner:
        pos[v] = (0.5, 0.5)
    for _ in range(4000):                                   # Tutte embedding (Gauss-Seidel)
        for v in inner:
            pos[v] = (sum(pos[w][0] for w in ROT[v]) / len(ROT[v]),
                      sum(pos[w][1] for w in ROT[v]) / len(ROT[v]))
    sign = {t: (1 if area(pos, t) > 0 else -1) for t in TRIS}
    assert all(abs(area(pos, t)) > 1e-9 for t in TRIS)
    inc = {v: [t for t in TRIS if v in t] for v in ROT}

    def quality(p, t):          # 1 for an equilateral triangle, large for thin ones
        a = area(p, t) * sign[t]
        if a <= 1e-7:
            return float("inf")
        l2 = sum((p[t[i]][0] - p[t[j]][0]) ** 2 + (p[t[i]][1] - p[t[j]][1]) ** 2
                 for i, j in ((0, 1), (1, 2), (0, 2)))
        return l2 / (4 * math.sqrt(3) * a) + SIZE * (TARGET / a) ** 0.5

    def local(p, v):
        return sum(quality(p, t) for t in inc[v])

    step = 0.05
    while step > 1e-5:                                      # planarity-preserving smoothing
        moved = False
        for v in inner:
            best, bestp = local(pos, v), pos[v]
            x, y = pos[v]
            for k in range(12):
                q = (x + step * math.cos(k * math.pi / 6), y + step * math.sin(k * math.pi / 6))
                pos[v] = q
                e = local(pos, v)
                if e < best - 1e-12:
                    best, bestp = e, q
            pos[v] = bestp
            moved = moved or bestp != (x, y)
        if not moved:
            step /= 2
    assert all(area(pos, t) * sign[t] > 1e-5 for t in TRIS)
    return pos


SIZE = 2.5          # weight of the term discouraging very small triangles
TARGET = 1.0 / 32   # area of a triangle if all 32 were equal


# ---------------------------------------------------------------------------------------------
# Drawing
# ---------------------------------------------------------------------------------------------
W, H = 1600, 1598
SURFACE, INK, INK2, RULE, EDGE = "#ffffff", "#191919", "#666666", "#e7e7e7", "#c2c2c2"
CRITICAL = "#dc3c3d"
# four categorical hues that pass the colour-vision checks pairwise on a light surface
FILL = {"A": "#257de0", "B": "#f2a600", "C": "#ee7fac", "D": "#008a17"}
ONFILL = {"A": "#ffffff", "B": "#0b0b0b", "C": "#ffffff", "D": "#ffffff"}
NAME = {"A": "α", "B": "β", "C": "γ", "D": "δ"}        # how the four colours are written on the figure
FONT = "Helvetica Neue, Helvetica, Arial, sans-serif"
OLD_FILL, OLD_LINE, OLD_DOT = "#ececec", "#9a9a9a", "#8a8a8a"   # "the graph so far" in the icons
LEFT, RIGHT, XR = 64, 760, W - 64        # left column, right column, right margin
BAND1 = 314                              # first text baseline of the top band
BAND2 = BAND1 + 366                      # the rule between the two bands
GX, GY, GS = 84, BAND2 + 224, 580        # the square holding the drawing of M
R_BIG, R_SMALL = 18, 6


def esc(t):
    return t.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def text(x, y, t, size, fill=INK, weight=400, anchor="start", extra=""):
    return ('<text x="%.1f" y="%.1f" font-family="%s" font-size="%g" font-weight="%d" fill="%s" '
            'text-anchor="%s"%s>%s</text>' % (x, y, FONT, size, weight, fill, anchor, extra, esc(t)))


def rich(x, y, parts, size, fill=INK):
    """one line of text made of (string, weight) runs"""
    spans = "".join('<tspan font-weight="%d">%s</tspan>' % (w, esc(t)) for t, w in parts)
    return ('<text x="%.1f" y="%.1f" font-family="%s" font-size="%g" fill="%s" '
            'xml:space="preserve">%s</text>' % (x, y, FONT, size, fill, spans))


def line(p, q, stroke, width, extra=""):
    return ('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" stroke-width="%g" '
            'stroke-linecap="round"%s/>' % (*p, *q, stroke, width, extra))


def dot(p, r, fill, extra=""):
    return '<circle cx="%.1f" cy="%.1f" r="%g" fill="%s"%s/>' % (*p, r, fill, extra)


def poly(pts, fill, stroke, width):
    return ('<polygon points="%s" fill="%s" stroke="%s" stroke-width="%g" stroke-linejoin="round"/>'
            % (" ".join("%.1f,%.1f" % q for q in pts), fill, stroke, width))


def cross(p, d, width):
    x, y = p
    return ('<path d="M%.1f %.1f L%.1f %.1f M%.1f %.1f L%.1f %.1f" stroke="%s" stroke-width="%g" '
            'stroke-linecap="round"/>' % (x - d, y - d, x + d, y + d, x - d, y + d, x + d, y - d,
                                          CRITICAL, width))


def colored(p, c, r, size):
    return ['<circle cx="%.1f" cy="%.1f" r="%g" fill="%s" stroke="%s" stroke-width="3"/>'
            % (*p, r, FILL[c], SURFACE),
            text(p[0], p[1] + size * 0.33, NAME[c], size + 2, ONFILL[c], 700, "middle")]


# ---- the diamond, as the example of a bichromatic-forbidding graph
def diamond_example(x0, y0, side):
    c = [(x0, y0), (x0 + side, y0), (x0 + side, y0 + side), (x0, y0 + side)]
    out = [line(c[i], c[(i + 1) % 4], "#8a8a8a", 2.2) for i in range(4)]
    out.append(line(c[0], c[2], CRITICAL, 3.2))
    mid = (x0 + side / 2.0, y0 + side / 2.0)
    out.append('<circle cx="%.1f" cy="%.1f" r="12" fill="%s" stroke="%s" stroke-width="2.5"/>'
               % (*mid, SURFACE, CRITICAL))
    out.append(cross(mid, 4.5, 2.5))
    for q, col in zip(c, "ABAB"):
        out.extend(colored(q, col, 17, 17))
    return out


# ---- schematic pictures of Operations A, B, C (Lemmas 27, 28, 29 of Dvorak, Lidicky, Mohar)
def op_icon(kind, cx, cy, h):
    def at(q):
        return (cx + h * q[0], cy - h * q[1])

    old, new, corner, edges, cyc, gone, arcs, exposed = [], [], [], [], [], [], [], []
    if kind == "A":
        c, a, b = 0.30, 0.46, 0.62
        v = [(0, c), (c, 0), (0, -c), (-c, 0)]               # the old outer cycle
        y = [(0, b), (b, 0), (0, -b), (-b, 0)]               # y_i lies beyond v_i
        x = [(a, a), (a, -a), (-a, -a), (-a, a)]             # x_i lies between v_i and v_{i+1}
        u = [(1, 1), (1, -1), (-1, -1), (-1, 1)]             # u_i lies beyond x_i
        region = v
        for i in range(4):
            j = (i + 1) % 4
            edges += [(x[i], v[i]), (x[i], v[j]), (y[i], v[i]), (y[i], x[i]), (y[j], x[i]),
                      (u[i], x[i]), (u[i], y[i]), (u[i], y[j])]
            cyc.append((u[i], u[j]))
        old, new, corner = v, x + y, u
    elif kind == "B":
        q = 0.56
        v = [(-q, q), (q, q), (q, -q), (-q, -q)]
        u = [(-1, 1), (1, 1), (1, -1), (-1, -1)]
        region = v
        for i in range(4):
            j = (i + 1) % 4
            edges += [(u[i], v[i]), (u[i], v[j])]
            cyc.append((u[i], u[j]))
        old, new, corner = v, [], u
    else:
        # H - v1v2: the triangle v1 v2 u1 behind the removed outer edge opens up, so the inner
        # vertex u1 of H lies on the new outer cycle u1 u2 u3 u4
        o, q = 0.10, 0.46
        v = [(-q, q + o), (q, q + o), (q, -q + o), (-q, -q + o)]
        u1 = (0, -0.02 + o)
        u2, u3, u4 = (1.12, -0.1 + o), (0, -1.08 + o), (-1.12, -0.1 + o)
        region = [v[0], u1, v[1], v[2], v[3]]
        gone = [(v[0], v[1])]
        edges = [(u2, v[1]), (u2, v[2]), (u3, v[2]), (u3, v[3]), (u4, v[3]), (u4, v[0])]
        cyc = [(u2, u3), (u3, u4)]
        arcs = [(u1, (0.16, 1.1 + o), (1.15, 1.35 + o), u2), (u1, (-0.16, 1.1 + o), (-1.15, 1.35 + o), u4)]
        old, new, corner, exposed = v, [], [u2, u3, u4], [u1]
    out = [poly([at(q) for q in region], OLD_FILL, OLD_LINE, 1.6)]
    for p, q in gone:
        out.append(line(at(p), at(q), "#6f6f6f", 1.8, ' stroke-dasharray="5 6"'))
    for p, q in edges:
        out.append(line(at(p), at(q), "#4d4d4d", 1.2))
    for p, q in cyc:
        out.append(line(at(p), at(q), INK, 2.2))
    for p, c1, c2, q in arcs:
        out.append('<path d="M%.1f %.1f C%.1f %.1f %.1f %.1f %.1f %.1f" fill="none" stroke="%s" '
                   'stroke-width="2.2" stroke-linecap="round"/>' % (*at(p), *at(c1), *at(c2), *at(q), INK))
    for q in old:
        out.append(dot(at(q), 4, OLD_DOT, ' stroke="%s" stroke-width="1.5"' % SURFACE))
    for q in new:
        out.append(dot(at(q), 3.8, INK))
    for q in corner:
        out.append(dot(at(q), 6.5, INK, ' stroke="%s" stroke-width="1.5"' % SURFACE))
    for q in exposed:          # an old vertex that becomes a corner
        out.append(dot(at(q), 6, OLD_DOT, ' stroke="%s" stroke-width="2.4"' % INK))
    return out


def seed_with_rings(pos, cx, cy, size, rings, gap):
    """A small drawing of M wrapped in `rings` rings of Operation B: each ring is a new outer
    4-cycle w1..w4 with the edges w_i q_i and w_i q_{i+1} to the previous outer cycle q1..q4."""
    out = []
    half = size / 2.0
    for a, b in EDGES:
        out.append(line((cx - half + size * pos[a][0], cy + half - size * pos[a][1]),
                        (cx - half + size * pos[b][0], cy + half - size * pos[b][1]), "#a9a9a9", 1))

    def corners(h):
        return [(cx - h, cy - h), (cx + h, cy - h), (cx + h, cy + h), (cx - h, cy + h)]

    for j in range(1, rings + 1):
        q, w = corners(half + (j - 1) * gap), corners(half + j * gap)
        for i in range(4):
            out.append(line(w[i], q[i], "#4d4d4d", 1.1))
            out.append(line(w[i], q[(i + 1) % 4], "#4d4d4d", 1.1))
        for i in range(4):
            out.append(line(w[i], w[(i + 1) % 4], INK, 2))
        for q_ in w:
            out.append(dot(q_, 3.4, INK))
    return out


def render(pos):
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d">'
           % (W, H, W, H),
           '<rect width="%d" height="%d" fill="%s"/>' % (W, H, SURFACE)]

    # =========================================================================================
    # Band 1: the question
    # =========================================================================================
    out.append(text(LEFT, 104, "Can every bichromatic-forbidding graph", 56, INK, 700,
                    extra=' letter-spacing="-1.2"'))
    out.append(text(LEFT, 170, "be generated from three operations?", 56, INK, 700,
                    extra=' letter-spacing="-1.2"'))
    out.append(text(LEFT, 214, "Conjecture 30 of Dvořák, Lidický and Mohar (2025)", 24, INK2))
    out.append(text(LEFT, 244, "It comes from their work on extending the Four Color Theorem to graphs "
                               "drawn with one crossing.", 18, INK2))

    # ---- what the words mean, with the diamond as the example
    y0 = BAND1
    side = 132
    out.extend(diamond_example(LEFT + 20, y0 + 4, side))
    out.append(text(LEFT + 20 + side / 2.0, y0 + side + 50, "The diamond", 16, INK2, 400, "middle"))
    tx, y = LEFT + 212, y0
    para = [[("A bichromatic-forbidding graph", 700), (" is a", 400)],
            [("“4-candidate” — a planar graph made of", 400)],
            [("triangles inside a square, where every", 400)],
            [("triangle is a face and every inner vertex", 400)],
            [("has at least five neighbors — in which no", 400)],
            [("4-coloring (neighbors differ) puts only", 400)],
            [("two colors, α β α β, on the square.", 400)]]
    for parts in para:
        out.append(rich(tx, y, parts, 19))
        y += 27

    # ---- the three operations
    out.append(rich(RIGHT, y0, [("Dvořák, Lidický and Mohar ask whether every bichromatic-forbidding "
                                 "graph", 400)], 19))
    out.append(rich(RIGHT, y0 + 27, [("can be built by starting from the diamond and repeating ", 400),
                                     ("three operations", 700), (".", 400)], 19))
    pitch, h = 252, 74
    top = y0 + 62
    info = [("A", "add 12 vertices", "a ring of 8, then a ring of 4"),
            ("B", "add 4 vertices", "one ring of 4"),
            ("C", "add 3 vertices", "remove an outer edge; the inner\nvertex behind it becomes a corner")]
    for i, (kind, big, small) in enumerate(info):
        x = RIGHT + i * pitch
        out.extend(op_icon(kind, x + h + 6, top + h, h))
        out.append(text(x, top + 2 * h + 40, "%s: %s" % (kind, big), 20, INK, 700))
        for j, t in enumerate(small.split("\n")):
            out.append(text(x, top + 2 * h + 66 + 22 * j, t, 16, INK2))
    ky = y0 + 334
    out.append('<rect x="%.1f" y="%.1f" width="15" height="15" rx="2" fill="%s" stroke="%s" '
               'stroke-width="1.3"/>' % (RIGHT, ky - 13, OLD_FILL, OLD_LINE))
    out.append(text(RIGHT + 23, ky, "the graph so far", 16, INK2))
    out.append(dot((RIGHT + 172, ky - 5.5), 4.2, INK))
    out.append(line((RIGHT + 172, ky - 5.5), (RIGHT + 196, ky - 5.5), INK, 2.2))
    out.append(text(RIGHT + 206, ky, "what the operation adds", 16, INK2))
    out.append(line((RIGHT + 408, ky - 5.5), (RIGHT + 440, ky - 5.5), "#6f6f6f", 1.8,
                    ' stroke-dasharray="5 6"'))
    out.append(text(RIGHT + 450, ky, "removed edge", 16, INK2))
    out.append(dot((RIGHT + 582, ky - 5.5), 6.5, INK))
    out.append(text(RIGHT + 596, ky, "corner of the new square", 16, INK2))
    out.append(line((LEFT, BAND2), (XR, BAND2), RULE, 1))

    # =========================================================================================
    # Band 2: the answer.  Left: the 19-vertex counterexample and its forcing chain
    # =========================================================================================
    out.append(text(LEFT, BAND2 + 70, "We find a generator that produces an infinite family of "
                                      "counterexamples.", 44, INK, 700, extra=' letter-spacing="-1"'))
    P = {v: (GX + GS * x, GY + GS * (1 - y)) for v, (x, y) in pos.items()}
    out.append(text(LEFT, GY - 96, "The seed: 19 vertices", 22, INK, 700))
    out.append(text(LEFT, GY - 68, "Color the outer square α, β, α, β.  Vertex 1 must be γ or δ: say γ.", 17, INK2))
    out.append(text(LEFT, GY - 44, "Then vertices 2–6 are forced one by one, and no color is left.", 17, INK2))
    for v, anchor, dx, dy in ((0, "start", 28, -11), (1, "end", -28, -11), (2, "end", -28, 24), (3, "start", 28, 24)):
        out.append(text(P[v][0] + dx, P[v][1] + dy, "%d neighbors" % len(ROT[v]), 15, INK, 700, anchor))
    hot = {(min(STUCK, w), max(STUCK, w)) for w in ROT[STUCK] if w in COLOUR}
    for a, b in EDGES:
        if (a, b) in hot:
            continue
        outer = a in OUTER and b in OUTER
        out.append(line(P[a], P[b], "#8a8a8a" if outer else EDGE, 2.2 if outer else 1.5))
    for a, b in sorted(hot):
        out.append(line(P[a], P[b], INK, 3))
    for v in sorted(ROT):
        if v in COLOUR:
            out.extend(colored(P[v], COLOUR[v], R_BIG, 17))
        elif v == STUCK:
            out.append('<circle cx="%.1f" cy="%.1f" r="%g" fill="%s" stroke="%s" stroke-width="3.5"/>'
                       % (*P[v], R_BIG, SURFACE, CRITICAL))
            out.append(cross(P[v], 6.5, 3.5))
        else:
            out.append(dot(P[v], R_SMALL, "#9c9c9c", ' stroke="%s" stroke-width="2"' % SURFACE))
    halo = ' stroke="%s" stroke-width="5" paint-order="stroke" stroke-linejoin="round"' % SURFACE
    for i, v in enumerate(ORDER, 1):
        x, y = P[v]
        dx, dy = NUDGE[v]
        out.append(text(x + dx, y + dy, str(i), 16, INK, 700, "middle", halo))
    x, y = P[STUCK]
    out.append(text(x + 8, y - 32, "no color left", 18, INK, 700, "end", halo))

    # ---- legend under the drawing
    ly = GY + GS + 68
    lx = LEFT
    for c in "ABCD":
        out.append(dot((lx + 11, ly - 5.5), 11, FILL[c]))
        out.append(text(lx + 11, ly - 0.5, NAME[c], 14, ONFILL[c], 700, "middle"))
        lx += 30
    out.append(text(lx + 4, ly, "four colors", 16, INK2))
    lx += 118
    out.append(dot((lx, ly - 5.5), R_SMALL, "#9c9c9c"))
    out.append(text(lx + 13, ly, "not used in the argument", 16, INK2))
    lx += 222
    out.append(text(lx, ly, "1–6", 16, INK, 700))
    out.append(text(lx + 34, ly, "forcing order", 16, INK2))

    # =========================================================================================
    # Band 2, right: the generator
    # =========================================================================================
    out.append(text(RIGHT, GY - 96, "Why the seed cannot be generated", 22, INK, 700))
    out.append(text(RIGHT, GY - 68, "Count the neighbors of the four outer corners.  After A they are 5, 5, 5, 5;",
                    17, INK2))
    out.append(text(RIGHT, GY - 44, "after B, 4, 4, 4, 4; after C, 4, 4, 4 and at least 7.  The seed has 5, 4, 4, 4.",
                    17, INK2))
    out.append(text(RIGHT, GY + 30, "The generator: apply B to the seed, again and again", 22, INK, 700))
    out.append(text(RIGHT, GY + 58, "Each step wraps the graph in one more ring of four vertices.", 17, INK2))
    size, gap, step, cy = 104, 25, 72, GY + 202
    ylab = cy + size / 2.0 + 2 * gap + 38
    x = RIGHT
    for k in range(3):
        d = size + 2 * k * gap
        out.extend(seed_with_rings(pos, x + d / 2.0, cy, size, k, gap))
        out.append(text(x + d / 2.0, ylab, "%d" % (19 + 4 * k), 22, INK, 700, "middle"))
        x += d
        out.append(text(x + step / 2.0, cy - 12, "B", 16, INK, 700, "middle"))
        out.append(line((x + 16, cy), (x + step - 16, cy), INK2, 1.6))
        out.append('<path d="M%.1f %.1f l-7 -5 M%.1f %.1f l-7 5" stroke="%s" stroke-width="1.6" '
                   'stroke-linecap="round" fill="none"/>' % (x + step - 16, cy, x + step - 16, cy, INK2))
        x += step
    for i in range(3):
        out.append(dot((x + 12 + 14 * i, cy), 3, INK2))
    out.append(text(x + 26, ylab, "19 + 4k", 22, INK, 700, "middle"))
    y = ylab + 40
    for t in ["Number of vertices.  Each graph is bichromatic-forbidding, and none can be",
              "generated: corners 4, 4, 4, 4 mean the last step was B.  Undo it, and you",
              "eventually get back to the seed, which cannot be generated."]:
        out.append(text(RIGHT, y, t, 18, INK2))
        y += 26

    # ---- footer
    out.append(text(RIGHT, ly - 78, "Formally verified in Lean 4", 18, INK, 700))
    out.append(text(RIGHT, ly - 51, "Felix Stocker & Claude  ·  github.com/Dagulf795/lean", 17, INK2))
    out.append(text(RIGHT, ly - 20, "The conjecture is from Z. Dvořák, B. Lidický and B. Mohar, “On a conjecture", 15, INK2))
    out.append(text(RIGHT, ly, "concerning 4-coloring of graphs with one crossing”, arXiv:2504.08327.", 15, INK2))
    out.append("</svg>")
    return "\n".join(out)


# where the step number sits relative to its vertex
NUDGE = {17: (-27, 6), 16: (0, 37), 15: (29, 6), 14: (0, -25), 18: (-27, -2), 12: (-27, 7)}

if __name__ == "__main__":
    svg = render(layout())
    open(sys.argv[1], "w", encoding="utf-8").write(svg)
