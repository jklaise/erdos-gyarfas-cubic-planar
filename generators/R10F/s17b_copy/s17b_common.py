"""S17B common helpers: type data from types_frozen (read-only), U7, small geometry utilities.

Written by agent S17B from the spec text and the type data only (independent implementation).

R10F COPY (2026-12-08, Step 12; original S17B/s17b_common.py sha256 c853c981...). Changes:
  C1. TYPES_PATH is absolute (the copy lives in R10F/s17b_copy/, so '..' would point to R10F/).
  C2. CLASS_KEY has 8 more classes (type keys from S17R's rows17.KEY): S365 12, S36633 7, S39335 15, S539335C 31,
      S5C39335C 32, S636633 9, T653 24, T6656 25 (classes of the LC extra points that S17B's 118 points do not have).
"""
import os
import runpy

HERE = os.path.dirname(os.path.abspath(__file__))
TYPES_PATH = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/types_frozen_2026-11-29.py'

U7 = frozenset([4, 8, 16, 32, 64, 128])

_T = runpy.run_path(TYPES_PATH)
SPECS = {s['key']: s for s in _T['SPECS']}
TEXT_OMEGA = _T['TEXT_OMEGA']
APP_OMEGA = _T['APP_OMEGA']

# class name -> type key (spec section 1)
CLASS_KEY = {
    'S3a': 1, 'S3b': 1, 'S3c': 1,
    'S35a': 2, 'S35b': 2,
    'S5': 3, 'S35C': 21, 'S353': 4, 'S636': 5, 'S6365': 6, 'S3563': 8,
    'S63653': 10, 'S36': 11, 'S53935': 16, 'T66566': 26,
    # R10F change C2:
    'S365': 12, 'S36633': 7, 'S39335': 15, 'S539335C': 31, 'S5C39335C': 32, 'S636633': 9, 'T653': 24, 'T6656': 25,
}


def ek(a, b):
    return frozenset((a, b))


def face_edges(cyc):
    n = len(cyc)
    return [ek(cyc[i], cyc[(i + 1) % n]) for i in range(n)]


class TypeGeo:
    """Derived geometry of one type: faces, chain, adjacency, outer walk, forced arcs, common end."""

    def __init__(self, key):
        s = SPECS[key]
        self.key = key
        self.text = s['text']
        self.P = list(s['P'])
        self.Q = list(s['Q'])
        self.faces = {nm: list(vs) for nm, sz, vs in s['faces']}
        self.size = {nm: sz for nm, sz, vs in s['faces']}
        self.chain = list(s['chain'])
        self.csizes = list(s['csizes'])
        self.tops = [nm for nm in self.faces if nm not in self.chain]
        # edges -> faces
        self.edge_faces = {}
        for nm, cyc in self.faces.items():
            for e in face_edges(cyc):
                self.edge_faces.setdefault(e, []).append(nm)
        self.outer_edges = set(ek(self.P[i], self.P[i + 1]) for i in range(len(self.P) - 1))
        self.outer_edges |= set(ek(self.Q[i], self.Q[i + 1]) for i in range(len(self.Q) - 1))
        alle = set(self.edge_faces) | self.outer_edges
        self.nbr = {}
        for e in alle:
            a, b = tuple(e)
            self.nbr.setdefault(a, set()).add(b)
            self.nbr.setdefault(b, set()).add(a)
        self.deg = {v: len(ns) for v, ns in self.nbr.items()}
        # faces containing a vertex
        self.vfaces = {}
        for nm, cyc in self.faces.items():
            for v in cyc:
                self.vfaces.setdefault(v, []).append(nm)
        # face adjacency in the type (share an edge)
        self.adj = {nm: set() for nm in self.faces}
        for e, fl in self.edge_faces.items():
            if len(fl) == 2:
                a, b = fl
                self.adj[a].add(b)
                self.adj[b].add(a)
        self.arcs = {'L': self._arc('L'), 'R': self._arc('R')}

    def _arc(self, side):
        """Forced arc at a path end (spec R-e): walk from the end of P along Q; continue through
        vertices of type degree 3; stop at the first vertex of type degree 2.  side 'R' = end P[-1]
        (Q runs from P[-1]); side 'L' = end P[0] (Q read backwards).  Returns the vertex list
        (start = path end, last = the degree-2 stop vertex) and, for every type-degree-3 vertex of
        the arc, the list of type faces it lies on."""
        walk = self.Q if side == 'R' else list(reversed(self.Q))
        arc = [walk[0]]
        i = 1
        while True:
            v = walk[i]
            arc.append(v)
            if self.deg[v] == 2:
                break
            if self.deg[v] != 3:
                raise ValueError('bad degree on Q')
            i += 1
            if i >= len(walk) - 1:
                raise ValueError('arc reached the other path end')
        deg3 = [(v, sorted(self.vfaces.get(v, []))) for v in arc[1:-1]]
        return dict(verts=arc, deg3=deg3, end=arc[-1], end_faces=sorted(self.vfaces.get(arc[-1], [])))

    def common_end(self):
        return self.arcs['L']['end'] == self.arcs['R']['end']


_GEO = {}


def geo(key):
    if key not in _GEO:
        _GEO[key] = TypeGeo(key)
    return _GEO[key]


def mirror_automorphism(key):
    """Search a bijection of the type's vertices that maps P[i] -> P[-1-i], every face to a face
    (cyclic vertex order, up to reversal), hence the chain to the reversed chain.  Returns the
    vertex map or None."""
    g = geo(key)
    n = len(g.P)
    if g.csizes != list(reversed(g.csizes)):
        return None
    fixed = {g.P[i]: g.P[n - 1 - i] for i in range(n)}
    face_names = list(g.faces)

    def cyc_variants(cyc):
        k = len(cyc)
        out = []
        for r in range(k):
            out.append([cyc[(r + i) % k] for i in range(k)])
            out.append([cyc[(r - i) % k] for i in range(k)])
        return out

    # chain faces map to reversed chain faces
    target = {g.chain[i]: g.chain[len(g.chain) - 1 - i] for i in range(len(g.chain))}

    def extend(mp, used, idx, ftarget):
        if idx == len(face_names):
            return mp
        nm = face_names[idx]
        cands = [ftarget[nm]] if nm in ftarget else [t for t in face_names
                                                      if t not in g.chain and g.size[t] == g.size[nm]
                                                      and t not in ftarget.values()]
        for t in cands:
            if g.size[t] != g.size[nm]:
                continue
            for var in cyc_variants(g.faces[t]):
                mp2 = dict(mp)
                ok = True
                for a, b in zip(g.faces[nm], var):
                    if a in mp2:
                        if mp2[a] != b:
                            ok = False
                            break
                    else:
                        mp2[a] = b
                if not ok:
                    continue
                if len(set(mp2.values())) != len(mp2):
                    continue
                ft2 = dict(ftarget)
                ft2[nm] = t
                r = extend(mp2, used, idx + 1, ft2)
                if r is not None:
                    return r
        return None

    return extend(dict(fixed), None, 0, target)
