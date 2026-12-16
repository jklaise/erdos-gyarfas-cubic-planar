"""S17B stage 1: arrangements of the 118 IP points around f (|f| = 17), spec section 2.

Own implementation from the spec text and the type data.  An arrangement = cyclic order of the clusters along f,
orientation of each cluster (both orientations always enumerated), gap lengths (>= 1), size class of every gap face
in {6, 7, 9, 10, B}; restricted by R-a .. R-f and L5 (domain).  Canonical form: 17 tokens '<class>/<size>' (chain
face) or 'g/<size>' (gap face), lexicographically smallest rotation of the token list, joined by single spaces.
"""
import sys
import os
import json
import gzip
import time
import itertools

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import s17b_common as C

K = 17
U7 = C.U7
GAPS = (6, 7, 9, 10, 'B')


def known(s):
    return s != 'B'


def load_points():
    # R10F change A1 (2026-12-08, Step 12; original S17B/s17b_arr.py sha256 c4c143f7...): the points are the LC
    # extra points of R10F run 93 (wd9/r10f_s17_extra_points.json), not S17R2's 118. Only the mains use this.
    d = json.load(open('/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/wd9/r10f_s17_extra_points.json'))
    return [p['x'] for p in d['extra']]


class ClusterKind:
    """Per class: chain names/sizes in type order, arcs, flank class, common end."""

    def __init__(self, cls):
        self.cls = cls
        self.key = C.CLASS_KEY[cls]
        g = C.geo(self.key)
        self.g = g
        self.chain = g.chain
        self.csizes = g.csizes
        self.L = len(g.chain)
        # R-e: for each end, the list of (|A| + |B|) sums at type-degree-3 arc vertices on exactly two type faces
        self.arc_sums = {}
        for side in ('L', 'R'):
            sums = []
            for v, fl in g.arcs[side]['deg3']:
                if len(fl) == 2:
                    sums.append(g.size[fl[0]] + g.size[fl[1]])
                else:
                    raise ValueError('arc vertex on %d type faces' % len(fl))
            self.arc_sums[side] = sums
        self.common_end = g.common_end()
        self.ce_faces = g.arcs['L']['end_faces'] if self.common_end else None
        self.palin = (self.csizes == list(reversed(self.csizes)))


KINDS = {}


def kind(cls):
    if cls not in KINDS:
        KINDS[cls] = ClusterKind(cls)
    return KINDS[cls]


def canonical(tokens, with_offset=False):
    best = None
    bestr = None
    n = len(tokens)
    for r in range(n):
        s = ' '.join(tokens[r:] + tokens[:r])
        if best is None or s < best:
            best = s
            bestr = r
    return (best, bestr) if with_offset else best


def multiset_perms(items):
    """Distinct permutations of a list (sorted output order)."""
    items = sorted(items)
    used = [False] * len(items)
    out = []
    cur = []

    def rec():
        if len(cur) == len(items):
            out.append(list(cur))
            return
        prev = None
        for i, it in enumerate(items):
            if used[i] or it == prev:
                continue
            used[i] = True
            cur.append(it)
            rec()
            cur.pop()
            used[i] = False
            prev = it
    rec()
    return out


def compositions(total, parts):
    if parts == 1:
        if total >= 1:
            yield (total,)
        return
    for first in range(1, total - parts + 2):
        for rest in compositions(total - first, parts - 1):
            yield (first,) + rest


def build_template(order, orients, gaps):
    """Lay out clusters along f.  Returns (cells, clusters): cells[p] = ('c', ci, face, size) or ('g',),
    clusters[ci] = dict(cls, start, L, o, pos (positions in type chain order), left, right (gap positions next to
    the P[0] end and the P[-1] end))."""
    cells = [None] * K
    clusters = []
    p = 0
    for ci, (cls, o, gl) in enumerate(zip(order, orients, gaps)):
        kd = kind(cls)
        L = kd.L
        pos = [(p + j) % K for j in range(L)] if o == 1 else [(p + L - 1 - j) % K for j in range(L)]
        for j in range(L):
            cells[pos[j]] = ('c', ci, kd.chain[j], kd.csizes[j])
        before, after = (p - 1) % K, (p + L) % K
        # P[0] end: the end at the start of the type chain
        if o == 1:
            endP0, endPL = before, after
        else:
            endP0, endPL = after, before
        clusters.append(dict(cls=cls, start=p, L=L, o=o, pos=pos, endP0=endP0, endPL=endPL,
                             before=before, after=after))
        p += L
        for j in range(gl):
            cells[(p + j) % K] = ('g',)
        p += gl
    assert p == K
    return cells, clusters


def constraints(cells, clusters):
    """Return list of constraints (kind, positions, data) over the 17 positions; chain sizes fixed."""
    cons = []
    size_fixed = [c[3] if c[0] == 'c' else None for c in cells]
    for i in range(K):
        j = (i + 1) % K
        cons.append(('pair', (i, j), None))                       # R-a
    for i in range(K):
        cons.append(('rb', ((i - 1) % K, i, (i + 1) % K), None))     # R-b (chain AND gap 6-faces)
        if size_fixed[i] == 3:
            a, b = (i - 1) % K, (i + 1) % K
            cons.append(('pair', (a, b), None))                   # R-c flanks share the apex edge
            cons.append(('tri', (a, b), 3))                       # R-c item22_two at the apex
    for ci, cl in enumerate(clusters):
        kd = kind(cl['cls'])
        # R-d flank classes
        if kd.key == 1:
            a, b = cl['before'], cl['after']
            cons.append(('flank1', (a, b), cl['cls']))
        if kd.key == 2:
            # T = chain[0] (type order); its far flank = the P[0]-end gap
            cons.append(('flank2', (cl['endP0'],), cl['cls']))
        # R-e forced arcs
        for side, gp in (('L', cl['endP0']), ('R', cl['endPL'])):
            for sAB in kd.arc_sums[side]:
                cons.append(('arc', (gp,), sAB))
        # R-f common end
        if kd.common_end:
            a, b = cl['endP0'], cl['endPL']
            cons.append(('pair', (a, b), None))
            if len(kd.ce_faces) == 1:
                cons.append(('tri', (a, b), kd.g.size[kd.ce_faces[0]]))
    return cons


def check(con, sz):
    kd, ps, data = con
    if kd == 'pair':
        a, b = sz[ps[0]], sz[ps[1]]
        if known(a) and known(b):
            return (a + b - 2) not in U7
        return True
    if kd == 'rb':
        return not (sz[ps[1]] == 6 and sz[ps[0]] == 3 and sz[ps[2]] == 3)
    if kd == 'tri':
        a, b = sz[ps[0]], sz[ps[1]]
        if known(a) and known(b):
            return (a + b + data - 6) not in U7
        return True
    if kd == 'arc':
        e = sz[ps[0]]
        if known(e):
            return (e + data - 6) not in U7
        return True
    if kd == 'flank1':
        a, b = sz[ps[0]], sz[ps[1]]
        if data == 'S3a':
            return (a == 9 and b == 'B') or (a == 'B' and b == 9)
        if data == 'S3b':
            return (a == 10 and b == 'B') or (a == 'B' and b == 10)
        if data == 'S3c':
            return (a == 10 and b == 10) or (a == 'B' and b == 'B')
        raise ValueError(data)
    if kd == 'flank2':
        e = sz[ps[0]]
        if data == 'S35a':
            return e == 9
        if data == 'S35b':
            return e == 10 or e == 'B'
        raise ValueError(data)
    raise ValueError(kd)


def enumerate_point(x, both_orient=True, keep=True):
    """Return dict canonical string -> (cells, clusters, sizes) [first representative], and the number of
    (template, gap-size) solutions generated (with repetitions)."""
    classes = []
    for c in sorted(x):
        classes += [c] * x[c]
    m = len(classes)
    Ltot = sum(kind(c).L for c in classes)
    G = K - Ltot
    first = classes[0]
    rest = list(classes)
    rest.remove(first)
    out = {}
    nsol = 0
    for perm in multiset_perms(rest):
        order = [first] + perm
        orient_opts = []
        for c in order:
            kd = kind(c)
            orient_opts.append((1, -1) if (both_orient or not kd.palin) else (1,))
        for orients in itertools.product(*orient_opts):
            for gaps in compositions(G, m):
                cells, clusters = build_template(order, orients, gaps)
                cons = constraints(cells, clusters)
                sz = [c[3] if c[0] == 'c' else None for c in cells]
                gpos = [p for p in range(K) if cells[p][0] == 'g']
                # constraints by the last gap position they involve (fixed-only constraints checked first)
                rank = {p: r for r, p in enumerate(gpos)}
                bylast = [[] for _ in gpos]
                ok = True
                for con in cons:
                    gp = [rank[p] for p in con[1] if p in rank]
                    if not gp:
                        if not check(con, sz):
                            ok = False
                            break
                    else:
                        bylast[max(gp)].append(con)
                if not ok:
                    continue

                def dfs(r):
                    nonlocal nsol
                    if r == len(gpos):
                        nsol += 1
                        toks = []
                        for p in range(K):
                            c = cells[p]
                            if c[0] == 'c':
                                toks.append('%s/%d' % (clusters[c[1]]['cls'], c[3]))
                            else:
                                toks.append('g/%s' % sz[p])
                        s, rot = canonical(toks, True)
                        if s not in out:
                            out[s] = (cells, clusters, list(sz), rot) if keep else None
                        return
                    p = gpos[r]
                    for v in GAPS:
                        sz[p] = v
                        if all(check(con, sz) for con in bylast[r]):
                            dfs(r + 1)
                    sz[p] = None
                dfs(0)
    return out, nsol


def main():
    pts = load_points()
    t0 = time.time()
    outp = os.path.join(C.HERE, 's17b_enum.jsonl.gz')
    tot = 0
    totsol = 0
    with gzip.open(outp, 'wt') as fh:
        for i, x in enumerate(pts):
            arrs, nsol = enumerate_point(x, both_orient=True, keep=False)
            tot += len(arrs)
            totsol += nsol
            fh.write(json.dumps({'i': i, 'x': x, 'n': len(arrs), 'nsol': nsol, 'strings': sorted(arrs)}) + '\n')
            print(i, x, len(arrs), nsol, '%.0fs' % (time.time() - t0), flush=True)
    print('TOTAL distinct', tot, 'solutions', totsol, '%.0fs' % (time.time() - t0))


if __name__ == '__main__':
    main()
