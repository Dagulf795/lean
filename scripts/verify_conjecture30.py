#!/usr/bin/env python3
"""
verify_conjecture30.py -- independent verification of the computational claims in

    F. Stocker and Claude, "An infinite family of counterexamples to a conjecture of
    Dvorak, Lidicky and Mohar on bichromatic-forbidding 4-candidates".

Usage:
    python3 -I verify_conjecture30.py /path/to/graphs_by_order_21.pkl

The data file is the enumeration published by Dvorak, Lidicky and Mohar at
https://lidicky.name/pub/mindeg5/ : a pickled dict  order -> list of rotation
systems (dict vertex -> list of neighbours in rotation order), every graph
having its outer face on the vertices 0,1,2,3.

Pure Python 3 standard library.  The pickle is read with a restricted
unpickler that refuses every global except Sage's integer constructor (which
is replaced by int(s, 32)), so loading the file cannot execute code.

Nothing here uses the authors' colouring/signature data: every colouring
statement is re-derived by exhaustive precolouring extension, and every
structural statement by direct inspection.

Conventions.  A *canvas* is stored as (outer, faces): the outer cycle as a
tuple of vertices in cyclic order and the set of inner (triangular) faces as
3-element frozensets.  The graph is the union of the face boundaries.  For a
triangulated disk this determines the plane embedding.  "Isomorphic" always
means: isomorphic as plane graphs, outer face to outer face, reflections
allowed.

Prints one PASS/FAIL line per claim; exit status 1 if anything fails.
"""

import pickle
import sys
import time
from itertools import combinations

# --------------------------------------------------------------------------
# reporting
# --------------------------------------------------------------------------

RESULTS = []


def report(ok, label, detail=""):
    RESULTS.append(bool(ok))
    line = ("PASS  " if ok else "FAIL  ") + label
    if detail:
        line += "  [" + detail + "]"
    print(line)
    sys.stdout.flush()
    return bool(ok)


# --------------------------------------------------------------------------
# safe loading
# --------------------------------------------------------------------------

def _make_integer(s):
    return int(s, 32)


class _SafeUnpickler(pickle.Unpickler):
    def find_class(self, module, name):
        if (module, name) == ("sage.rings.integer", "make_integer"):
            return _make_integer
        raise pickle.UnpicklingError("blocked global %s.%s" % (module, name))


def load_data(path):
    with open(path, "rb") as fh:
        return _SafeUnpickler(fh).load()


# --------------------------------------------------------------------------
# rotation systems
# --------------------------------------------------------------------------

def rotation_system_ok(rot):
    """simple, reciprocal, connected rotation system on its key set"""
    for v, nb in rot.items():
        if len(set(nb)) != len(nb) or v in nb:
            return False
        for w in nb:
            if w not in rot or v not in rot[w]:
                return False
    start = next(iter(rot))
    seen = {start}
    stack = [start]
    while stack:
        v = stack.pop()
        for w in rot[v]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == len(rot)


def trace_faces(rot):
    """faces of the embedding = orbits of (u,v) -> (v, successor of u at v)"""
    pos = {v: {w: i for i, w in enumerate(nb)} for v, nb in rot.items()}
    seen = set()
    faces = []
    for u in rot:
        for v in rot[u]:
            if (u, v) in seen:
                continue
            face = []
            a, b = u, v
            while (a, b) not in seen:
                seen.add((a, b))
                face.append(a)
                nb = rot[b]
                w = nb[(pos[b][a] + 1) % len(nb)]
                a, b = b, w
            faces.append(tuple(face))
    return faces


def num_edges(rot):
    return sum(len(nb) for nb in rot.values()) // 2


def sphere_data(rot):
    """(V, E, F, faces) or None if not a connected sphere embedding"""
    if not rotation_system_ok(rot):
        return None
    faces = trace_faces(rot)
    V, E, F = len(rot), num_edges(rot), len(faces)
    if V - E + F != 2:
        return None
    return V, E, F, faces


def triangles_of(adj):
    out = set()
    for a in adj:
        for b in adj[a]:
            if b > a:
                for c in adj[a] & adj[b]:
                    if c > b:
                        out.add(frozenset((a, b, c)))
    return out


# --------------------------------------------------------------------------
# canvases
# --------------------------------------------------------------------------

class Canvas(object):
    __slots__ = ("outer", "faces", "adj", "edge_faces")

    def __init__(self, outer, faces):
        self.outer = tuple(outer)
        self.faces = frozenset(frozenset(f) for f in faces)
        adj = {}
        ef = {}
        for f in self.faces:
            for a, b in combinations(sorted(f), 2):
                adj.setdefault(a, set()).add(b)
                adj.setdefault(b, set()).add(a)
                ef.setdefault((a, b), []).append(f)
        self.adj = adj
        self.edge_faces = ef

    def n(self):
        return len(self.adj)

    def faces_on(self, a, b):
        return self.edge_faces.get((a, b) if a < b else (b, a), [])

    def apex(self, a, b):
        """third vertex of the unique inner face on the outer edge ab"""
        fs = self.faces_on(a, b)
        if len(fs) != 1:
            return None
        (c,) = fs[0] - {a, b}
        return c

    def degree(self, v):
        return len(self.adj[v])

    def signature(self):
        return tuple(sorted(self.degree(v) for v in self.outer))


def canvas_from_rot(rot, outer_set):
    """Canvas of a rotation system whose outer face has vertex set outer_set.
    Returns None unless: sphere embedding, exactly one face on outer_set of
    length |outer_set| (taken as the outer face), all other faces triangles."""
    sd = sphere_data(rot)
    if sd is None:
        return None
    faces = sd[3]
    outer_set = frozenset(outer_set)
    outers = [f for f in faces if len(f) == len(outer_set) and frozenset(f) == outer_set]
    if len(outers) != 1:
        return None
    rest = [f for f in faces if f is not outers[0]]
    if any(len(f) != 3 or len(set(f)) != 3 for f in rest):
        return None
    if len(set(frozenset(f) for f in rest)) != len(rest):
        return None
    return Canvas(outers[0], rest)


def is_canvas(c):
    """(outer, faces) is a triangulated disk with boundary cycle `outer`:
    connected, every outer edge in exactly one face and every other edge in
    exactly two, all vertex links a single path (outer) / cycle (internal),
    and V - E + F = 1."""
    outer = c.outer
    L = len(outer)
    if L < 4 or len(set(outer)) != L or not c.faces:
        return False
    adj = c.adj
    if not set(outer) <= set(adj):
        return False
    if any(len(f) != 3 for f in c.faces):
        return False
    outer_edges = set()
    for i in range(L):
        a, b = outer[i], outer[(i + 1) % L]
        outer_edges.add((a, b) if a < b else (b, a))
    if len(outer_edges) != L:
        return False
    for e in outer_edges:
        if e not in c.edge_faces:
            return False
    for e, fs in c.edge_faces.items():
        if len(fs) != (1 if e in outer_edges else 2):
            return False
    if len(adj) - len(c.edge_faces) + len(c.faces) != 1:
        return False
    pos = {v: i for i, v in enumerate(outer)}
    faces_at = {}
    for f in c.faces:
        for v in f:
            faces_at.setdefault(v, []).append(f)
    for v in adj:
        link = {}
        for f in faces_at[v]:
            a, b = tuple(f - {v})
            link.setdefault(a, []).append(b)
            link.setdefault(b, []).append(a)
        if set(link) != adj[v]:
            return False
        if v in pos:
            p = outer[(pos[v] - 1) % L]
            q = outer[(pos[v] + 1) % L]
            if len(link[p]) != 1 or len(link[q]) != 1:
                return False
            if any(len(link[w]) != 2 for w in link if w != p and w != q):
                return False
            start = p
        else:
            if any(len(link[w]) != 2 for w in link):
                return False
            start = next(iter(link))
        seen = {start}
        stack = [start]
        while stack:
            a = stack.pop()
            for b in link[a]:
                if b not in seen:
                    seen.add(b)
                    stack.append(b)
        if len(seen) != len(link):
            return False
    start = outer[0]
    seen = {start}
    stack = [start]
    while stack:
        a = stack.pop()
        for b in adj[a]:
            if b not in seen:
                seen.add(b)
                stack.append(b)
    return len(seen) == len(adj)


def induced_outer(c):
    o = c.outer
    L = len(o)
    for i in range(L):
        for j in range(i + 2, L):
            if (i, j) == (0, L - 1):
                continue
            if o[j] in c.adj[o[i]]:
                return False
    return True


def bad_internal(c):
    """number of internal vertices of degree < 5"""
    o = set(c.outer)
    return sum(1 for v in c.adj if v not in o and len(c.adj[v]) < 5)


def is_chiral(c):
    """no orientation-reversing automorphism fixes the outer face"""
    return plane_iso(c, c, dirs=(-1,)) is None


def all_triangles_facial(c):
    return triangles_of(c.adj) == set(c.faces)


def is_candidate(c):
    return is_canvas(c) and all_triangles_facial(c) and bad_internal(c) == 0


def is_diamond(c):
    return len(c.outer) == 4 and c.n() == 4 and len(c.faces) == 2 and is_canvas(c)


def same_canvas(c1, c2):
    """equal as labelled canvases (outer cycle up to rotation/reflection)"""
    if c1.faces != c2.faces:
        return False
    L = len(c1.outer)
    if L != len(c2.outer):
        return False
    o2 = c2.outer
    for s in range(L):
        for d in (1, -1):
            if all(c1.outer[i] == o2[(s + d * i) % L] for i in range(L)):
                return True
    return False


def plane_iso(c1, c2, dirs=(1, -1)):
    """plane isomorphism (outer face to outer face, reflections allowed).
    With dirs=(1,) only orientation-preserving maps are tried, with dirs=(-1,)
    only orientation-reversing ones."""
    L = len(c1.outer)
    if L != len(c2.outer) or len(c1.faces) != len(c2.faces) or c1.n() != c2.n():
        return None
    o1, o2 = c1.outer, c2.outer
    for s in range(L):
        for d in dirs:
            phi = {o1[i]: o2[(s + d * i) % L] for i in range(L)}
            f1 = c1.faces_on(o1[0], o1[1])[0]
            g = c2.faces_on(phi[o1[0]], phi[o1[1]])
            if len(g) != 1:
                continue
            f2 = g[0]
            (a1,) = f1 - {o1[0], o1[1]}
            (a2,) = f2 - {phi[o1[0]], phi[o1[1]]}
            ok = True
            if a1 in phi:
                ok = phi[a1] == a2
            elif a2 in phi.values():
                ok = False
            else:
                phi[a1] = a2
            if not ok:
                continue
            image = set(phi.values())
            visited = {f1}
            stack = [(f1, f2)]
            while stack and ok:
                h1, h2 = stack.pop()
                for a, b in combinations(tuple(h1), 2):
                    n1 = [f for f in c1.faces_on(a, b) if f != h1]
                    n2 = [f for f in c2.faces_on(phi[a], phi[b]) if f != h2]
                    if len(n1) != len(n2):
                        ok = False
                        break
                    if not n1:
                        continue
                    (d1,) = n1[0] - {a, b}
                    (d2,) = n2[0] - {phi[a], phi[b]}
                    if d1 in phi:
                        if phi[d1] != d2:
                            ok = False
                            break
                    else:
                        if d2 in image:
                            ok = False
                            break
                        phi[d1] = d2
                        image.add(d2)
                    if n1[0] not in visited:
                        visited.add(n1[0])
                        stack.append((n1[0], n2[0]))
            if not ok or len(phi) != c1.n() or len(image) != c2.n():
                continue
            if frozenset(frozenset(phi[v] for v in f) for f in c1.faces) != c2.faces:
                continue
            return phi
    return None


# --------------------------------------------------------------------------
# colourings
# --------------------------------------------------------------------------

def _extendable(n, nb, pre):
    """is there a proper 4-colouring of ([0..n), nb) extending the partial
    colouring pre (dict vertex -> colour)?  Exhaustive DSATUR backtracking."""
    col = [-1] * n
    cnt = [[0, 0, 0, 0] for _ in range(n)]
    for v, c in pre.items():
        for w in nb[v]:
            if col[w] == c:
                return False
        col[v] = c
        for w in nb[v]:
            cnt[w][c] += 1

    def rec(left):
        if left == 0:
            return True
        best = -1
        bestk = 5
        for v in range(n):
            if col[v] < 0:
                cv = cnt[v]
                k = (cv[0] == 0) + (cv[1] == 0) + (cv[2] == 0) + (cv[3] == 0)
                if k < bestk:
                    bestk = k
                    best = v
                    if k <= 1:
                        break
        if bestk == 0:
            return False
        cv = cnt[best]
        for c in (0, 1, 2, 3):
            if cv[c] == 0:
                col[best] = c
                for w in nb[best]:
                    cnt[w][c] += 1
                if rec(left - 1):
                    return True
                col[best] = -1
                for w in nb[best]:
                    cnt[w][c] -= 1
        return False

    return rec(n - len(pre))


def extendable(adj, pre):
    verts = sorted(adj)
    idx = {v: i for i, v in enumerate(verts)}
    nb = [[idx[w] for w in adj[v]] for v in verts]
    return _extendable(len(verts), nb, {idx[v]: c for v, c in pre.items()})


def bichromatic_forbidding(c):
    o = c.outer
    return not extendable(c.adj, {o[0]: 0, o[2]: 0, o[1]: 1, o[3]: 1})


def paired_forbidding(c):
    """no proper 4-colouring with phi(v1)=phi(v4), phi(v2)=phi(v5) on the
    outer 5-cycle (v1,...,v5)"""
    v = c.outer
    return not extendable(c.adj, {v[0]: 0, v[3]: 0, v[1]: 1, v[4]: 1})


def all_proper_colourings(adj):
    verts = sorted(adj)
    col = {}

    def rec(i):
        if i == len(verts):
            yield dict(col)
            return
        v = verts[i]
        for c in range(4):
            if all(col.get(w) != c for w in adj[v]):
                col[v] = c
                for r in rec(i + 1):
                    yield r
                del col[v]

    return rec(0)


def check_chain(adj, initial, wlog, steps, final):
    """Replay a forcing argument literally.
    initial: dict vertex->colour; wlog: (vertex, neighbours) -- the vertex is
    adjacent to the listed coloured vertices, which use exactly two colours, and
    gets the smallest remaining one; steps: list of (vertex, [three coloured
    neighbours]) -- they must be neighbours carrying three distinct colours;
    final: (vertex, kind, nbrs): kind 'stuck' = neighbours show all four
    colours; kind 'clash' = vertex adjacent to nbrs[0] and both forced equal."""
    col = dict(initial)
    v, nbs = wlog
    if any(w not in adj[v] for w in nbs):
        return False
    used = set(col[w] for w in nbs)
    if len(used) != 2:
        return False
    col[v] = min(set(range(4)) - used)
    for v, nbs in steps:
        if v in col or any(w not in adj[v] for w in nbs):
            return False
        used = set(col[w] for w in nbs)
        if len(used) != 3:
            return False
        (col[v],) = set(range(4)) - used
    v, kind, nbs = final
    if kind == "stuck":
        return all(w in adj[v] for w in nbs) and set(col[w] for w in nbs) == {0, 1, 2, 3}
    if kind == "clash":
        return nbs[0] in adj[v] and col[v] == col[nbs[0]]
    return False


# --------------------------------------------------------------------------
# the operations of Lemmas 27, 28, 29 (A, B, C) and the annulus gluing (D)
# --------------------------------------------------------------------------

def _fresh(c, k):
    m = max(c.adj) + 1
    return list(range(m, m + k))


def op_A(c, x=None, y=None, u=None):
    """Lemma 27: 8-cycle x1 y1 ... x4 y4, edges v_i x_i, v_i x_{i-1},
    v_i y_{i-1}; outer cycle u1..u4, edges u_i y_{i-1}, u_i x_i, u_i y_i."""
    v = c.outer
    if x is None:
        names = _fresh(c, 12)
        x, y, u = names[0:4], names[4:8], names[8:12]
    F = set(c.faces)
    for i in range(4):
        j = (i - 1) % 4
        k = (i + 1) % 4
        F.add(frozenset((v[i], x[j], y[j])))
        F.add(frozenset((v[i], y[j], x[i])))
        F.add(frozenset((v[i], v[k], x[i])))
        F.add(frozenset((u[i], y[j], x[i])))
        F.add(frozenset((u[i], x[i], y[i])))
        F.add(frozenset((u[i], u[k], y[i])))
    return Canvas(u, F)


def op_B(c, u=None):
    """Lemma 28: outer cycle u1..u4, edges u_i v_i, u_i v_{i+1}."""
    v = c.outer
    if u is None:
        u = _fresh(c, 4)
    F = set(c.faces)
    for i in range(4):
        k = (i + 1) % 4
        F.add(frozenset((u[i], v[i], v[k])))
        F.add(frozenset((u[i], u[k], v[k])))
    return Canvas(u, F)


def op_C(c, i, names=None):
    """Lemma 29 at the outer edge v1 v2 = (outer[i], outer[i+1]): delete v1v2,
    u1 = apex of the inner face on v1v2 joins the new outer cycle u1u2u3u4,
    edges u_j v_j, u_j v_{j+1} for j = 2,3,4.  None if the apex lies on Q."""
    v = [c.outer[(i + t) % 4] for t in range(4)]
    u1 = c.apex(v[0], v[1])
    if u1 is None or u1 in c.outer:
        return None
    if names is None:
        names = _fresh(c, 3)
    u2, u3, u4 = names
    F = set(c.faces)
    F.remove(frozenset((v[0], v[1], u1)))
    for f in ((u1, u2, v[1]), (u2, v[1], v[2]), (u2, u3, v[2]), (u3, v[2], v[3]),
              (u3, u4, v[3]), (u4, v[3], v[0]), (u4, u1, v[0])):
        F.add(frozenset(f))
    return Canvas((u1, u2, u3, u4), F)


ANNULUS_FACES = (("u1", "u2", "v4"), ("u2", "u3", "v2"), ("u3", "u4", "v1"), ("u4", "u1", "v5"),
                 ("u3", "v1", "v2"), ("u2", "v2", "v3"), ("u2", "v3", "v4"), ("u1", "v4", "v5"),
                 ("u4", "v5", "v1"))
ANNULUS_CROSS = (("u1", "v4"), ("u1", "v5"), ("u2", "v2"), ("u2", "v3"), ("u2", "v4"),
                 ("u3", "v1"), ("u3", "v2"), ("u4", "v1"), ("u4", "v5"))


def op_D(core, u=None):
    """glue the four-to-five annulus onto a canvas with outer 5-cycle v1..v5"""
    v = core.outer
    if u is None:
        u = _fresh(core, 4)
    name = {"u1": u[0], "u2": u[1], "u3": u[2], "u4": u[3],
            "v1": v[0], "v2": v[1], "v3": v[2], "v4": v[3], "v5": v[4]}
    F = set(core.faces)
    for f in ANNULUS_FACES:
        F.add(frozenset(name[t] for t in f))
    return Canvas(u, F)


# ---- exact inverses (on arbitrary canvases) ------------------------------

def inv_A(g):
    o = g.outer
    if len(o) != 4 or any(g.degree(w) != 5 for w in o):
        return []
    u = list(o)
    y = [g.apex(u[i], u[(i + 1) % 4]) for i in range(4)]
    if any(t is None for t in y):
        return []
    x = []
    for i in range(4):
        rest = g.adj[u[i]] - {u[(i - 1) % 4], u[(i + 1) % 4], y[(i - 1) % 4], y[i]}
        if len(rest) != 1:
            return []
        x.append(next(iter(rest)))
    new = set(u) | set(x) | set(y)
    if len(new) != 12:
        return []
    v = []
    for i in range(4):
        j = (i - 1) % 4
        fs = [f for f in g.faces_on(x[j], y[j]) if u[j] not in f]
        if len(fs) != 1:
            return []
        (w,) = fs[0] - {x[j], y[j]}
        v.append(w)
    if len(set(v)) != 4 or set(v) & new:
        return []
    Hf = [f for f in g.faces if not (f & new)]
    if not Hf:
        return []
    h = Canvas(v, Hf)
    if not is_canvas(h) or not same_canvas(op_A(h, x, y, u), g):
        return []
    return [h]


def inv_B(g):
    o = g.outer
    if len(o) != 4 or any(g.degree(w) != 4 for w in o):
        return []
    u = list(o)
    v = [None] * 4
    for i in range(4):
        v[(i + 1) % 4] = g.apex(u[i], u[(i + 1) % 4])
    if any(t is None for t in v) or len(set(v)) != 4 or set(v) & set(u):
        return []
    Hf = [f for f in g.faces if not (f & set(u))]
    if not Hf:
        return []
    h = Canvas(v, Hf)
    if not is_canvas(h) or not same_canvas(op_B(h, u), g):
        return []
    return [h]


def inv_C(g):
    res = []
    o = g.outer
    if len(o) != 4:
        return res
    for s in range(4):
        for d in (1, -1):
            u = [o[(s + d * t) % 4] for t in range(4)]
            if any(g.degree(w) != 4 for w in u[1:]):
                continue
            v2 = g.apex(u[0], u[1])
            v3 = g.apex(u[1], u[2])
            v4 = g.apex(u[2], u[3])
            v1 = g.apex(u[3], u[0])
            v = [v1, v2, v3, v4]
            if any(t is None for t in v) or len(set(v)) != 4 or set(v) & set(u):
                continue
            if v2 in g.adj[v1]:
                continue
            Hf = [f for f in g.faces if not (f & set(u[1:]))]
            Hf.append(frozenset((u[0], v1, v2)))
            h = Canvas(v, Hf)
            if not is_canvas(h):
                continue
            g2 = op_C(h, 0, u[1:])
            if g2 is None or not same_canvas(g2, g):
                continue
            if not any(same_canvas(h, k) for k in res):
                res.append(h)
    return res


def loosely_generated(g, need_induced=True):
    """Is g obtainable from the diamond by the three constructions applied to
    arbitrary canvases (reading R3)?  Exact backward search.  With
    need_induced=False, Lemmas 28/29 may also be applied to canvases whose
    outer cycle has a chord (whenever the construction still makes sense)."""
    if is_diamond(g):
        return True
    for h in inv_A(g):
        if loosely_generated(h, need_induced):
            return True
    for h in inv_B(g) + inv_C(g):
        if (not need_induced or induced_outer(h)) and loosely_generated(h, need_induced):
            return True
    return False


# --------------------------------------------------------------------------
# annulus decomposition
# --------------------------------------------------------------------------

def decompose(g):
    """If g = annulus glued onto a canvas F with outer 5-cycle, return
    (u, v, F) with u=(u1..u4), v=(v1..v5); else None."""
    o = g.outer
    if len(o) != 4:
        return None
    degs = [g.degree(w) for w in o]
    if sorted(degs) != [4, 4, 4, 5]:
        return None
    k = degs.index(5)
    u = [o[(k - 1 + t) % 4] for t in range(4)]          # u2 is the degree-5 vertex
    v4 = g.apex(u[0], u[1])
    v2 = g.apex(u[1], u[2])
    v1 = g.apex(u[2], u[3])
    v5 = g.apex(u[3], u[0])
    rest = g.adj[u[1]] - {u[0], u[2], v2, v4}
    if len(rest) != 1:
        return None
    v3 = next(iter(rest))
    v = [v1, v2, v3, v4, v5]
    if any(t is None for t in v) or len(set(v)) != 5 or set(v) & set(u):
        return None
    name = {"u1": u[0], "u2": u[1], "u3": u[2], "u4": u[3],
            "v1": v1, "v2": v2, "v3": v3, "v4": v4, "v5": v5}
    cross = set()
    for w in u:
        for z in g.adj[w]:
            if z not in u:
                cross.add((w, z))
    if cross != set((name[a], name[b]) for a, b in ANNULUS_CROSS):
        return None
    Ff = [f for f in g.faces if not (f & set(u))]
    if not Ff:
        return None
    F = Canvas(v, Ff)
    if not is_canvas(F) or not same_canvas(op_D(F, u), g):
        return None
    return tuple(u), tuple(v), F


# --------------------------------------------------------------------------
# explicit data from the paper
# --------------------------------------------------------------------------

M_ROT = {
    0: [1, 14, 18, 17, 3], 1: [0, 2, 15, 14], 2: [1, 3, 16, 15], 3: [0, 17, 16, 2],
    4: [12, 13, 8, 6, 5], 5: [12, 4, 6, 9, 16], 6: [4, 8, 7, 9, 5], 7: [6, 8, 10, 11, 9],
    8: [13, 10, 7, 6, 4], 9: [16, 5, 6, 7, 11], 10: [13, 15, 11, 7, 8], 11: [15, 16, 9, 7, 10],
    12: [4, 5, 16, 17, 18, 13], 13: [10, 8, 4, 12, 18, 14, 15], 14: [13, 18, 0, 1, 15],
    15: [11, 10, 13, 14, 1, 2, 16], 16: [12, 5, 9, 11, 15, 2, 3, 17], 17: [0, 18, 12, 16, 3],
    18: [0, 14, 13, 12, 17],
}

K_ROT = {
    4: [12, 13, 8, 6, 5], 5: [12, 4, 6, 9, 16], 6: [4, 8, 7, 9, 5], 7: [6, 8, 10, 11, 9],
    8: [13, 10, 7, 6, 4], 9: [16, 5, 6, 7, 11], 10: [13, 15, 11, 7, 8], 11: [15, 16, 9, 7, 10],
    12: [4, 5, 16, 17, 18, 13], 13: [10, 8, 4, 12, 18, 14, 15], 14: [13, 18, 15],
    15: [11, 10, 13, 14, 16], 16: [12, 5, 9, 11, 15, 17], 17: [18, 12, 16], 18: [14, 13, 12, 17],
}

S_ROT = {
    0: [3, 6, 9, 1, 2], 1: [2, 0, 9, 10, 11, 12], 2: [3, 0, 1, 12, 5], 3: [7, 6, 0, 2, 5],
    4: [13, 11, 10, 8, 7, 15, 16], 5: [7, 3, 2, 12, 13, 18, 20, 19], 6: [7, 8, 9, 0, 3],
    7: [19, 15, 4, 8, 6, 3, 5], 8: [4, 10, 9, 6, 7], 9: [10, 1, 0, 6, 8], 10: [4, 11, 1, 9, 8],
    11: [12, 1, 10, 4, 13], 12: [5, 2, 1, 11, 13], 13: [12, 11, 4, 16, 17, 18, 5],
    14: [17, 16, 15, 19, 20], 15: [14, 16, 4, 7, 19], 16: [14, 17, 13, 4, 15],
    17: [18, 13, 16, 14], 18: [13, 17, 20, 5], 19: [15, 7, 5, 20, 14], 20: [19, 5, 18, 14],
}

M_TRIANGLES = [
    (0, 1, 14), (0, 3, 17), (0, 14, 18), (0, 17, 18), (1, 2, 15), (1, 14, 15), (2, 3, 16), (2, 15, 16),
    (3, 16, 17), (4, 5, 6), (4, 5, 12), (4, 6, 8), (4, 8, 13), (4, 12, 13), (5, 6, 9), (5, 9, 16),
    (5, 12, 16), (6, 7, 8), (6, 7, 9), (7, 8, 10), (7, 9, 11), (7, 10, 11), (8, 10, 13), (9, 11, 16),
    (10, 11, 15), (10, 13, 15), (11, 15, 16), (12, 13, 18), (12, 16, 17), (12, 17, 18), (13, 14, 15),
    (13, 14, 18),
]

K_TRIANGLES = [
    (4, 5, 6), (4, 5, 12), (4, 6, 8), (4, 8, 13), (4, 12, 13), (5, 6, 9),
    (5, 9, 16), (5, 12, 16), (6, 7, 8), (6, 7, 9), (7, 8, 10), (7, 9, 11),
    (7, 10, 11), (8, 10, 13), (9, 11, 16), (10, 11, 15), (10, 13, 15), (11, 15, 16),
    (12, 13, 18), (12, 16, 17), (12, 17, 18), (13, 14, 15), (13, 14, 18),
]

REMARK8_CLASSES = [(0, 6, 13, 16), (1, 8, 11, 12), (2, 4, 9, 10, 14, 17), (3, 5, 7, 15, 18)]

IDX_M = 5711
IDX_S = 74276
IDX_GEN_19 = [3577, 3578]
IDX_GEN_20 = [17594]
IDX_CEX = {
    19: [5711],
    20: [10674, 10679, 18424, 18468, 18991, 19032, 19044, 19045, 19054],
    21: [65976, 66028, 66080, 66754, 66764, 66765, 66777, 68157, 68203, 68248, 70063, 70255,
         73386, 73387, 73426, 73547, 73572, 74235, 74242, 74264, 74276, 74285, 74324, 74332,
         74333, 74336, 74337, 74573, 78373],
}

TABLE1_CANDIDATES = {4: 1, 12: 1, 13: 3, 14: 11, 15: 37, 16: 134, 17: 470, 18: 1713,
                     19: 6150, 20: 22353, 21: 81158}
TABLE1_BF = {4: 1, 12: 0, 13: 0, 14: 0, 15: 0, 16: 1, 17: 0, 18: 0, 19: 3, 20: 10, 21: 29,
             22: 122, 23: 490, 24: 1851, 25: 6915, 26: 25631, 27: 94323, 28: 346005}


def diamond():
    return Canvas((0, 1, 2, 3), [(0, 1, 2), (0, 2, 3)])


# --------------------------------------------------------------------------
# the checks
# --------------------------------------------------------------------------

def check_explicit_graphs():
    print("== Explicit graphs M, K, S (Sections 4, 5; Appendices A-C) ==")
    # ---- M
    sd = sphere_data(M_ROT)
    report(sd is not None and sd[:3] == (19, 50, 33), "Prop 7: M is a sphere embedding with V,E,F = 19,50,33",
           "got %s" % (sd[:3] if sd else None,))
    M = canvas_from_rot(M_ROT, {0, 1, 2, 3})
    report(M is not None and len(M.faces) == 32, "Prop 7: faces of M are the quadrilateral 0123 and 32 triangles")
    report(set(M.faces) == set(frozenset(t) for t in M_TRIANGLES) and len(set(M_TRIANGLES)) == 32,
           "Appendix A: the 32 listed triples are exactly the triangular faces of M")
    report(triangles_of(M.adj) == set(M.faces), "Prop 7: M has exactly 32 triangles, all facial")
    report(induced_outer(M), "Prop 7: Q = 0123 is induced in M")
    internal = sorted(M.degree(v) for v in M.adj if v > 3)
    report(internal == [5] * 11 + [6, 7, 7, 8], "Prop 7: internal degree sequence of M is 5^11 6 7^2 8",
           str(internal))
    report([M.degree(v) for v in (0, 1, 2, 3)] == [5, 4, 4, 4], "Prop 7: external degrees of M are 5,4,4,4")
    report(is_candidate(M), "Prop 7: M is a 4-candidate")
    report(bichromatic_forbidding(M), "Prop 8: M is bichromatic-forbidding (exhaustive)")
    chain_ok = check_chain(
        M.adj, {0: 0, 2: 0, 1: 1, 3: 1}, (17, [0, 3]),
        [(16, [2, 3, 17]), (15, [2, 1, 16]), (14, [0, 1, 15]), (18, [0, 17, 14]), (12, [18, 17, 16])],
        (13, "stuck", [12, 18, 15, 14]))
    report(chain_ok, "Prop 8: the printed forcing chain 17,16,15,14,18,12 -> 13 is valid")
    col = {}
    for c, cls in enumerate(REMARK8_CLASSES):
        for v in cls:
            col[v] = c
    proper = len(col) == 19 and all(col[a] != col[b] for a in M.adj for b in M.adj[a])
    report(proper and len({col[0], col[1], col[2], col[3]}) == 4,
           "Remark 9: the printed colouring of M is proper and rainbow on Q")
    report(extendable(M.adj, {0: 0, 2: 0, 1: 1, 3: 2}) and extendable(M.adj, {1: 0, 3: 0, 0: 1, 2: 2}),
           "Remark 9: both diagonal types extend to M")
    # ---- K
    sdK = sphere_data(K_ROT)
    report(sdK is not None and sdK[:3] == (15, 37, 24), "Prop 12: K is a sphere embedding with V,E,F = 15,37,24")
    K = canvas_from_rot(K_ROT, {14, 15, 16, 17, 18})
    okK = K is not None and same_canvas(Canvas((15, 14, 18, 17, 16), K.faces), K)
    report(okK and len(K.faces) == 23, "Prop 12: faces of K are the pentagon 15 14 18 17 16 and 23 triangles")
    report(set(K.faces) == set(frozenset(t) for t in K_TRIANGLES) and len(set(K_TRIANGLES)) == 23,
           "Appendix B: the 23 listed triples are exactly the triangular faces of K")
    report(set(K.faces) == set(f for f in M.faces if not (f & {0, 1, 2, 3})),
           "Appendix B: they are the triangles of M avoiding 0,1,2,3")
    report(triangles_of(K.adj) == set(K.faces) and induced_outer(K),
           "Prop 12: K has exactly 23 triangles, all facial, and V is induced")
    report([K.degree(v) for v in range(4, 14)] == [5, 5, 5, 5, 5, 5, 5, 5, 6, 7],
           "Prop 12: internal degrees of K (vertices 4..13) are 5,5,5,5,5,5,5,5,6,7")
    report(is_candidate(K), "Prop 12: K is a 5-candidate")
    K = Canvas((15, 14, 18, 17, 16), K.faces)
    report(paired_forbidding(K), "Prop 12: no proper 4-colouring of K is paired on V (exhaustive)")
    chainK = check_chain(K.adj, {15: 0, 17: 0, 14: 1, 16: 1}, (18, [14, 17]),
                         [(13, [15, 14, 18]), (12, [17, 16, 18])], (12, "clash", [13]))
    report(chainK, "Prop 12: the printed forcing argument (13 and 12 both forced to D) is valid")
    Krot_from_M = {v: [w for w in M_ROT[v] if w > 3] for v in M_ROT if v > 3}
    report(Krot_from_M == K_ROT, "Sec 5.2: the printed rotation system of K is M - {0,1,2,3}")
    dec = decompose(M)
    report(dec is not None and dec[0] == (3, 0, 1, 2) and dec[1] == (15, 14, 18, 17, 16)
           and same_canvas(dec[2], K),
           "Prop 13: M = annulus glued to K with (u1..u4)=(3,0,1,2), (v1..v5)=(15,14,18,17,16)")
    # ---- S
    sdS = sphere_data(S_ROT)
    report(sdS is not None and sdS[:3] == (21, 56, 37), "App C: S is a sphere embedding with V,E,F = 21,56,37")
    S = canvas_from_rot(S_ROT, {14, 17, 18, 20})
    okS = S is not None and same_canvas(Canvas((17, 14, 20, 18), S.faces), S)
    report(okS and len(S.faces) == 36, "App C: faces of S are the quadrilateral 17 14 20 18 and 36 triangles")
    S = Canvas((17, 14, 20, 18), S.faces)
    report(induced_outer(S) and [S.degree(v) for v in S.outer] == [4, 5, 4, 4],
           "App C: outer cycle of S is induced with external degrees 4,5,4,4")
    report(is_candidate(S), "App C: S is a 4-candidate (36 triangles all facial, internal degrees >= 5)")
    report(bichromatic_forbidding(S), "App C: S is bichromatic-forbidding (exhaustive)")
    chainS = check_chain(
        S.adj, {17: 0, 20: 0, 14: 1, 18: 1}, (5, [18, 20]),
        [(13, [17, 18, 5]), (16, [17, 14, 13]), (19, [20, 14, 5]), (15, [14, 16, 19]), (4, [15, 16, 13])],
        (7, "stuck", [15, 4, 5, 19]))
    report(chainS, "App C: the printed forcing chain 5,13,16,19,15,4 -> 7 is valid")
    decS = decompose(S)
    report(decS is not None and decS[2].n() == 17 and is_candidate(decS[2]) and paired_forbidding(decS[2]),
           "App C: S = annulus glued onto a paired-forbidding 5-candidate on 17 vertices")
    return M, K, S


def check_annulus():
    print("== Lemma 11 (annulus transfer), exhaustively ==")
    names = ["u1", "u2", "u3", "u4", "v1", "v2", "v3", "v4", "v5"]
    adj = {t: set() for t in names}
    for f in ANNULUS_FACES:
        for a, b in combinations(f, 2):
            adj[a].add(b)
            adj[b].add(a)
    E = sum(len(s) for s in adj.values()) // 2
    report(E == 18 and len(ANNULUS_FACES) == 9, "annulus has 9 vertices, 18 edges (4+5+9), 9 triangular faces")
    cols = list(all_proper_colourings(adj))
    bich = [c for c in cols if c["u1"] == c["u3"] and c["u2"] == c["u4"]]
    fwd = all(c["v1"] == c["v4"] and c["v2"] == c["v5"] for c in bich)
    report(len(bich) > 0 and fwd,
           "Lemma 11 (=>): every proper 4-colouring of the annulus bichromatic on U is paired on V",
           "%d colourings, %d bichromatic" % (len(cols), len(bich)))
    vs = ["v1", "v2", "v3", "v4", "v5"]
    ext = set(tuple(c[t] for t in vs) for c in bich)
    ok = True
    count = 0
    for a in range(4):
        for b in range(4):
            for c3 in range(4):
                pat = (a, b, c3, a, b)                      # paired
                proper = a != b and b != c3 and c3 != a      # proper on the 5-cycle v1..v5
                if proper:
                    count += 1
                    if pat not in ext:
                        ok = False
    report(ok and count == 24,
           "Lemma 11 (<=): every proper paired colouring of V extends to a colouring bichromatic on U",
           "%d paired colourings of the 5-cycle" % count)


def check_census(data):
    print("== Census of the enumeration (Section 3, Theorem 1) ==")
    counts = {n: len(v) for n, v in data.items() if len(v)}
    report(counts == TABLE1_CANDIDATES, "per-order counts of the data file match Table 1 of [DLM] for n <= 21",
           ", ".join("%d:%d" % kv for kv in sorted(counts.items())))
    t0 = time.time()
    bad = 0
    bf = {}
    total = 0
    sig = 0
    sig_bad = 0
    for n in sorted(counts):
        bf[n] = []
        for idx, rot in enumerate(data[n]):
            total += 1
            ok = set(rot) == set(range(n))
            if ok:
                c = canvas_from_rot(rot, {0, 1, 2, 3})
                ok = c is not None and all_triangles_facial(c) and bad_internal(c) == 0
            if not ok:
                bad += 1
                continue
            if c.signature() == (4, 4, 4, 5):
                # Theorem 3(ii): the fingerprint of the annulus
                sig += 1
                dec = decompose(c)
                if dec is None or not (is_candidate(dec[2]) and induced_outer(dec[2])
                                       and dec[2].degree(dec[1][2]) >= 4):
                    sig_bad += 1
            nb = [list(rot[v]) for v in range(n)]
            if not _extendable(n, nb, {0: 0, 2: 0, 1: 1, 3: 1}):
                bf[n].append(idx)
    report(bad == 0, "all %d stored rotation systems are sphere embeddings with outer face 0123 "
                     "and satisfy the 4-candidate definition" % total, "%.0fs" % (time.time() - t0))
    report(sig_bad == 0, "Theorem 3(ii): each of the %d stored 4-candidates with external degrees {4,4,4,5}, "
                         "bichromatic-forbidding or not, is the annulus glued onto a 5-candidate with "
                         "induced outer cycle and deg v3 >= 4" % sig)
    got = {n: len(v) for n, v in bf.items()}
    want = {n: TABLE1_BF[n] for n in got}
    report(got == want, "numbers of bichromatic-forbidding 4-candidates match Table 1 (1 at n=4; 1,3,10,29 at n=16,19,20,21)",
           ", ".join("%d:%d" % (n, got[n]) for n in sorted(got) if got[n]))
    return bf


def strict_successors(c, limit):
    """outputs of A, B, C on the 4-candidate c that are again 4-candidates"""
    out = []
    n = c.n()
    if n + 12 <= limit:
        a = op_A(c)
        if is_candidate(a):
            out.append(("A", a))
    if induced_outer(c):
        if n + 4 <= limit:
            b = op_B(c)
            if is_candidate(b):
                out.append(("B", b))
        if n + 3 <= limit:
            for i in range(4):
                g = op_C(c, i)
                if g is not None and is_candidate(g):
                    out.append(("C", g))
    return out


def loose_successors(c, limit, need_induced=True):
    """outputs of the three constructions on an arbitrary canvas (reading R3);
    with need_induced=False, B and C are also applied when the outer cycle has
    a chord (C only if the apex of the chosen edge is not on the outer cycle)"""
    out = []
    n = c.n()
    if n + 12 <= limit:
        out.append(("A", op_A(c)))
    if induced_outer(c) or not need_induced:
        if n + 4 <= limit:
            out.append(("B", op_B(c)))
        if n + 3 <= limit:
            for i in range(4):
                g = op_C(c, i)
                if g is not None:
                    out.append(("C", g))
    return out


def _iso_key(g):
    return (g.n(), g.signature(), tuple(sorted(len(nb) for nb in g.adj.values())))


def closure(successors, limit):
    """all canvases obtainable from the diamond, up to plane isomorphism;
    returns list of (word, canvas)"""
    found = [("", diamond())]
    buckets = {_iso_key(found[0][1]): [found[0][1]]}
    queue = [found[0]]
    while queue:
        word, c = queue.pop()
        for op, g in successors(c, limit):
            bucket = buckets.setdefault(_iso_key(g), [])
            if any(plane_iso(g, h) for h in bucket):
                continue
            bucket.append(g)
            found.append((word + op, g))
            queue.append((word + op, g))
    return found


def check_generation(data, bf, M):
    print("== The generated family (Theorem 1, Lemma 6, readings R1-R3) ==")
    canv = {n: {i: canvas_from_rot(data[n][i], {0, 1, 2, 3}) for i in bf[n]} for n in bf}
    # non-isomorphism sanity check of the stored b-f candidates
    ok = True
    for n in canv:
        items = sorted(canv[n].items())
        for (i, a), (j, b) in combinations(items, 2):
            if plane_iso(a, b):
                ok = False
    report(ok, "the stored bichromatic-forbidding candidates are pairwise non-isomorphic (reflections allowed)")
    # isomorphism convention of the enumeration: chiral candidates are stored once
    small = {n: [canvas_from_rot(rot, {0, 1, 2, 3}) for rot in data[n]] for n in data if 4 < n <= 16 and len(data[n])}
    n_small = sum(len(v) for v in small.values())
    chiral_small = {n: [c for c in v if is_chiral(c)] for n, v in small.items()}
    n_chiral = sum(len(v) for v in chiral_small.values())
    no_pairs = not any(plane_iso(a, b) for v in small.values() for a, b in combinations(v, 2))
    bf_chiral = sum(1 for n in canv for c in canv[n].values() if is_chiral(c))
    report(no_pairs and n_small == 186 and n_chiral == 130 and bf_chiral == 33,
           "the enumeration identifies mirror images: %d of the %d candidates on 12..16 vertices and %d of the "
           "44 bichromatic-forbidding candidates are chiral, and none is stored together with its mirror image"
           % (n_chiral, n_small, bf_chiral))

    def locate(g):
        return [i for i, h in sorted(canv.get(g.n(), {}).items()) if plane_iso(g, h)]

    # ---- strict generation up to 21
    gen21 = closure(strict_successors, 21)
    by_order = {}
    for word, g in gen21:
        by_order.setdefault(g.n(), []).append((word, g))
    report(sorted((n, len(v)) for n, v in by_order.items()) == [(4, 1), (16, 1), (19, 2), (20, 1)],
           "Theorem 1: the generated family has exactly five members with <= 21 vertices (orders 4,16,19,19,20)",
           "; ".join("%d: %s" % (n, ",".join(w for w, _ in v)) for n, v in sorted(by_order.items())))
    g16 = by_order[16][0][1]
    loc16 = locate(g16)
    report(len(bf[16]) == 1 and loc16 == bf[16], "A(diamond) is the unique b-f 4-candidate on 16 vertices",
           "index %s" % loc16)
    report(induced_outer(g16) and g16.signature() == (5, 5, 5, 5),
           "outer cycle of G16 is induced with all external degrees five")
    c_out = [op_C(g16, i) for i in range(4)]
    classes = []
    for g in c_out:
        if not any(plane_iso(g, h) for h in classes):
            classes.append(g)
    loc19 = sorted(sum((locate(g) for g in classes), []))
    report(len(classes) == 2 and loc19 == IDX_GEN_19 and all(g.signature() == (4, 4, 4, 7) for g in classes),
           "Operation C on G16: four edge choices, two classes, = indices 3577, 3578 (signature {4,4,4,7})",
           "indices %s" % loc19)
    loc20 = locate(op_B(g16))
    report(loc20 == IDX_GEN_20 and op_B(g16).signature() == (4, 4, 4, 4),
           "Operation B on G16 = index 17594 (signature {4,4,4,4})", "index %s" % loc20)
    gen_idx = {16: set(loc16), 19: set(loc19), 20: set(loc20)}
    # ---- the 39 counterexamples
    cex = {}
    sig_ok = True
    for n in (16, 19, 20, 21):
        cex[n] = [i for i in bf[n] if i not in gen_idx.get(n, set())]
        for i in cex[n]:
            if canv[n][i].signature() != (4, 4, 4, 5):
                sig_ok = False
    report(cex[16] == [] and {n: cex[n] for n in (19, 20, 21)} == IDX_CEX,
           "Appendix D: the non-generated b-f candidates are exactly the 1 + 9 + 29 listed indices")
    report(sig_ok and sum(len(v) for v in cex.values()) == 39,
           "all 39 counterexamples have external degree multiset {4,4,4,5}")
    report(plane_iso(M, canv[19][IDX_M]) is not None and data[19][IDX_M] == M_ROT,
           "M is the stored candidate with index 5711 on 19 vertices (identical rotation system)")
    # ---- backward closure, reading R3
    t0 = time.time()
    for flag, name in ((True, "R3"), (False, "R3 without the inducedness requirement")):
        gen = {}
        for n in sorted(canv):
            for i, g in sorted(canv[n].items()):
                if loosely_generated(g, flag):
                    gen.setdefault(n, []).append(i)
        want = {4: [0], 16: loc16, 19: IDX_GEN_19, 20: IDX_GEN_20}
        report(gen == want, "backward closure (%s): among the 44 b-f candidates with <= 21 vertices "
                            "exactly the diamond, G16, 3577, 3578, 17594 are generated" % name)
    extra = 0
    scanned = 0
    for n in sorted(data):
        for i, rot in enumerate(data[n]):
            if n in canv and i in canv[n]:
                continue
            scanned += 1
            degs = sorted(len(rot[v]) for v in (0, 1, 2, 3))
            if degs == [5, 5, 5, 5] or degs[:3] == [4, 4, 4]:
                g = canvas_from_rot(rot, {0, 1, 2, 3})
                if loosely_generated(g, False):
                    extra += 1
    report(extra == 0, "backward closure: none of the %d non-forbidding 4-candidates with <= 21 vertices "
                       "is generated (consistent with Lemmas 27-29)" % scanned, "%.0fs" % (time.time() - t0))
    return canv, cex, g16


def check_decomposition(canv, cex, M):
    print("== Annulus decomposition (Theorem 3, Lemma 14) ==")
    sizes = {}
    ok = True
    hyp = True
    for n in (19, 20, 21):
        for i in cex[n]:
            g = canv[n][i]
            dec = decompose(g)
            if dec is None:
                ok = False
                continue
            u, v, F = dec
            if not (induced_outer(F) and is_candidate(F) and paired_forbidding(F)):
                ok = False
            if not (F.degree(v[2]) >= 4 and all(F.degree(v[t]) >= 3 for t in (0, 1, 3, 4))):
                hyp = False
            sizes.setdefault(n, set()).add(F.n())
    report(ok, "all 39 counterexamples are the annulus glued onto a paired-forbidding 5-candidate "
               "with induced outer 5-cycle")
    report(hyp, "the cores satisfy the degree hypotheses of Lemma 14")
    report(sizes == {19: {15}, 20: {16}, 21: {17}}, "the cores have 15, 16, 17 vertices for n = 19, 20, 21")
    others = [canv[16][i] for i in canv[16]] + [canv[19][i] for i in IDX_GEN_19] + [canv[20][i] for i in IDX_GEN_20]
    report(len(others) == 4 and all(decompose(g) is None for g in others),
           "none of the four nontrivial generated graphs has the annulus as its outer ring")
    # the cores of the 19-vertex counterexample is K, and cores are pairwise non-isomorphic per order
    cores = {}
    for n in (19, 20, 21):
        cores[n] = [decompose(canv[n][i])[2] for i in cex[n]]
    distinct = all(plane_iso(a, b) is None for n in cores for a, b in combinations(cores[n], 2))
    report(distinct, "the 39 cores are pairwise non-isomorphic")


def check_family(M, S, K):
    print("== The infinite family and Operation D (Sections 6, 7) ==")
    G1 = op_B(M)
    report(G1.n() == 23 and is_candidate(G1) and bichromatic_forbidding(G1) and G1.signature() == (4, 4, 4, 4),
           "G1 = B(M) is a bichromatic-forbidding 4-candidate on 23 vertices with external degrees 4,4,4,4")
    pred = inv_B(G1)
    report(len(pred) == 1 and same_canvas(pred[0], M) and inv_A(G1) == [] and inv_C(G1) == [],
           "peeling G1: the only predecessor under A, B, C is M (via B)")
    G = M
    ok = True
    for k in range(1, 4):
        G = op_B(G)
        ok = ok and G.n() == 19 + 4 * k and is_candidate(G) and bichromatic_forbidding(G) \
            and not loosely_generated(G, False)
    report(ok, "G1, G2, G3 are b-f 4-candidates on 23, 27, 31 vertices and are not generated (backward closure)")
    # Operation D = Lemma 29 applied to a non-candidate canvas
    for name, g in (("M", M), ("S", S)):
        u, v, F = decompose(g)
        z = u[1]
        Fplus = Canvas((v[3], v[1], v[0], v[4]),
                       list(F.faces) + [(z, v[1], v[2]), (z, v[2], v[3]), (z, v[1], v[3])])
        okp = is_canvas(Fplus) and not is_candidate(Fplus) and Fplus.degree(z) == 3
        g2 = op_C(Fplus, 0, (u[2], u[3], u[0]))
        okp = okp and g2 is not None and same_canvas(g2, g)
        preds = inv_C(g)
        okp = okp and len(preds) == 1 and same_canvas(preds[0], Fplus) and inv_A(g) == [] and inv_B(g) == []
        nogen = inv_A(Fplus) == [] and inv_B(Fplus) == [] and inv_C(Fplus) == [] and not is_diamond(Fplus)
        report(okp, "Remark (Operation D): %s = C(F+), F+ = core + chord v2v4 + degree-3 vertex; "
                    "F+ is the only predecessor of %s" % (name, name),
               "outer degrees of F+: %s" % (tuple(Fplus.degree(w) for w in Fplus.outer),))
        report(nogen, "F+ of %s is not the output of any operation, so %s is not generated under R3" % (name, name))
        if name == "M":
            Mminus = Canvas((17, 14, 15, 16),
                            [f for f in M.faces if not (f & {1, 2, 3})] + [(0, 14, 17)])
            report(same_canvas(Mminus, Fplus) and tuple(Fplus.degree(w) for w in (17, 14, 15, 16)) == (5, 5, 5, 6),
                   "for M: F+ = (M - {1,2,3}) + edge 14-17, outer cycle 17,14,15,16 of degrees 5,5,5,6")


def check_orders():
    print("== Orders and the generated family up to 28 vertices (Lemma 6, Theorem 4) ==")
    t0 = time.time()
    strict = closure(strict_successors, 28)
    by = {}
    for word, g in strict:
        by.setdefault(g.n(), []).append(word)
    want_orders = {4: 1, 16: 1, 19: 2, 20: 1, 23: 2, 24: 1, 27: 2, 28: 2}
    report({n: len(v) for n, v in by.items()} == want_orders,
           "the generated family has exactly 11 non-diamond members with <= 28 vertices, pairwise non-isomorphic",
           "; ".join("%d: %s" % (n, ",".join(v)) for n, v in sorted(by.items())))
    report(not any(is_chiral(g) for _, g in strict),
           "every generated graph with <= 28 vertices has an orientation-reversing automorphism "
           "(so the count 11 does not depend on whether mirror images are identified)")
    words_ok = all(w == "" or (w[0] == "A" and all(w[i - 1] == "A" for i in range(len(w)) if w[i] == "C"))
                   for w, _ in strict)
    report(words_ok, "in every generating word found, each C is immediately preceded by A")
    formula = {4} | {4 + 12 * a + 4 * b + 3 * c for a in range(1, 3) for b in range(0, 7)
                     for c in range(0, a + 1) if 4 + 12 * a + 4 * b + 3 * c <= 28}
    report(set(by) == formula == {4, 16, 19, 20, 23, 24, 27, 28},
           "Lemma 6: orders <= 28 are 4,16,19,20,23,24,27,28 = {4} u {4+12a+4b+3c : a>=1, b>=0, 0<=c<=a}")
    report(all(bichromatic_forbidding(g) for _, g in strict),
           "all generated graphs with <= 28 vertices are bichromatic-forbidding (exhaustive)")
    LIM = 32
    strict2 = closure(strict_successors, LIM)
    loose = closure(loose_successors, LIM)
    cands = [(w, g) for w, g in loose if is_candidate(g)]
    same = len(cands) == len(strict2) and all(any(g.n() == h.n() and plane_iso(g, h) for _, h in strict2)
                                              for _, g in cands)
    valid = all(is_canvas(g) for _, g in loose)
    report(valid and same, "reading R3 up to %d vertices: %d canvases are generated, and the 4-candidates "
                           "among them are exactly the %d strictly generated ones" % (LIM, len(loose), len(strict2)),
           "%.0fs" % (time.time() - t0))
    mono = True
    revive = True
    for w, c in loose:
        for op, g in loose_successors(c, LIM):
            if bad_internal(g) < bad_internal(c):
                mono = False
            if is_candidate(g) and not is_candidate(c):
                revive = False
    report(mono and revive, "reading R3 up to %d vertices: the number of internal vertices of degree < 5 never "
                            "decreases, and no non-candidate has a candidate successor" % LIM)
    sigs = set(g.signature() for _, g in loose if g.n() > 4)
    apex_ok = all(g.degree(g.apex(g.outer[i], g.outer[(i + 1) % 4])) >= 4
                  for _, g in loose if g.n() > 4 for i in range(4))
    report(apex_ok and all(s == (5, 5, 5, 5) or s == (4, 4, 4, 4) or (s[:3] == (4, 4, 4) and s[3] >= 6) for s in sigs),
           "reading R3 up to %d vertices: every signature is {5,5,5,5}, {4,4,4,4} or {4,4,4,d} with d >= 6, "
           "and every apex of an outer edge has degree >= 4" % LIM,
           str(sorted(sigs)))
    t1 = time.time()
    looser = closure(lambda c, lim: loose_successors(c, lim, False), 28)
    lc = [g for _, g in looser if is_candidate(g)]
    report(all(is_canvas(g) for _, g in looser) and len(lc) == len(strict)
           and all(any(g.n() == h.n() and plane_iso(g, h) for _, h in strict) for g in lc)
           and all(induced_outer(g) for _, g in looser if g.n() > 4),
           "reading R3 without the inducedness requirement, up to 28 vertices: %d canvases are generated, "
           "the diamond is the only one with a chord, and the 4-candidates among them are the same %d"
           % (len(looser), len(strict)), "%.0fs" % (time.time() - t1))
    unreachable = [n for n in range(16, 29) if n not in by]
    total = sum(TABLE1_BF[n] for n in range(16, 29))
    per = {n: TABLE1_BF[n] - len(by.get(n, [])) for n in range(16, 29) if TABLE1_BF[n]}
    report(unreachable == [17, 18, 21, 22, 25, 26] and total == 475380
           and sum(TABLE1_BF[n] for n in (21, 22, 25, 26)) == 32697
           and sum(per.values()) == 475369
           and per == {16: 0, 19: 1, 20: 9, 21: 29, 22: 122, 23: 488, 24: 1850, 25: 6915, 26: 25631,
                       27: 94321, 28: 346003},
           "arithmetic with Table 1: 32,697 b-f candidates on unreachable orders 21,22,25,26; "
           "475,380 - 11 = 475,369 counterexamples on 16..28 vertices",
           ", ".join("%d:%d" % kv for kv in sorted(per.items())))


def main(argv):
    if len(argv) != 2:
        print(__doc__)
        return 2
    t0 = time.time()
    M, K, S = check_explicit_graphs()
    check_annulus()
    check_orders()
    check_family(M, S, K)
    print("loading %s ..." % argv[1])
    data = load_data(argv[1])
    bf = check_census(data)
    canv, cex, g16 = check_generation(data, bf, M)
    report(plane_iso(S, canv[21][IDX_S]) is not None,
           "App C: S is isomorphic (outer face to outer face) to the stored candidate with index 74276 on 21 vertices")
    check_decomposition(canv, cex, M)
    nfail = RESULTS.count(False)
    print("-" * 72)
    print("%d checks, %d passed, %d failed  (%.0fs)" % (len(RESULTS), len(RESULTS) - nfail, nfail, time.time() - t0))
    return 1 if nfail else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
