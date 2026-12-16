"""S17B stage 3: local models (L9) and chord-pattern refutation (own implementation from the spec text).

Model of a WINDOW W (consecutive positions) of an arrangement:
  * f-vertices 'v<p>' (vertex v_p starts f-edge e_p);
  * every face (chain and top) of every cluster meeting W, labels 'c<ci>:<type label>', path labels = f-vertices;
  * every gap face of known size at a position of W: cycle [v_p, v_{p+1}, arc of the cluster end at v_{p+1} (or the
    spoke vertex 's<p+1>' if p+1 is a gap position), fresh 'g<p>:<k>', arc at v_p reversed (or 's<p>')];
    a gap face whose two arcs do not fit (|E| < 2 + m + m') is left out (logged);
  * forced identifications: consecutive faces share the spoke (built in: arcs / spoke labels), the two end flanks of a
    common-end cluster (types 1, 4, 21; for type 1 this is the apex edge of the 3-face) share z and the third edge
    z-z' (identify the two z' labels), type structure inside each cluster (shared labels);
  * faces of size B are left out.
Pair status of two model faces: FA (share an edge in the base model), CNA (K3 for f-neighbour 3-faces; K3t for
qualifying 3-face tops; pair rule on sizes; same cluster without common vertex), UNC (chords enumerated).  A base
model in which two faces share exactly one vertex or two non-edge vertices is reported as BASE_INCONSISTENT (never a
kill: it would indicate a missing forced identification).
Pattern search (DFS over UNC pairs: 'none' or one common edge = free edge of each face, both orientations), with
union-find identifications and monotone tests at every node: T1 a face repeats a vertex; two f-vertices merged;
T5 a face meets f outside its own f-edge; a vertex on > 3 faces; T4 for decided pairs (non-adjacent pairs share no
vertex; adjacent pairs share only the ends of their edge); T2 an edge on > 2 faces.  At complete patterns: T3 degree,
T6 (third faces at degree-3 vertices on two model faces: two edges with one model face, two f-edges, closed with a
U7 length or a size below 11 for a B face, lemma13 for closed ones), T7 (simple cycle of length 4, 8, 16, 32 in the
model graph, node-capped).  A cap means NOT refuted.
"""
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import s17b_common as C
import s17b_arr as R
import s17b_ext as E

K = 17
U7 = C.U7
_K3T = {}


def k3t(key):
    if key not in _K3T:
        _K3T[key] = E.k3t_allowed(C.geo(key))
    return _K3T[key]


def vmap_of(cl):
    kd = R.kind(cl['cls'])
    g = kd.g
    L = kd.L
    m = {}
    for j in range(L + 1):
        p = (cl['start'] + j) % K if cl['o'] == 1 else (cl['start'] + L - j) % K
        m[g.P[j]] = 'v%d' % p
    return m


def lab(ci, cl, v, vm):
    return vm[v] if v in vm else 'c%d:%s' % (ci, v)


class Model:
    def __init__(self, A, window, contacts=()):
        """A: s17b_kill.Arr.  window: iterable of positions.  contacts: list of (ci_top, top_name, q, orient)
        for point-1 readings: the top of cluster ci_top is the f-neighbour at position q (see build)."""
        self.A = A
        self.W = sorted(set(p % K for p in window))
        W = set(self.W)
        self.notes = []
        cells = A.cells
        names = {}
        self.names = []

        def L_(s):
            if s not in names:
                names[s] = len(self.names)
                self.names.append(s)
            return names[s]
        self.L_ = L_
        faces = []      # dict(id, cyc(list of label idx), size, kind, pos, ci, nm)
        cin = sorted(set(A.cl[p] for p in W if A.cl[p] is not None))
        self.cin = cin
        vms = [vmap_of(cl) for cl in A.clusters]
        self.vms = vms
        contact_of = {(ci, nm): (q, o) for ci, nm, q, o in contacts}
        for ci in cin:
            cl = A.clusters[ci]
            g = R.kind(cl['cls']).g
            for nm in g.faces:
                cyc = [L_(lab(ci, cl, v, vms[ci])) for v in g.faces[nm]]
                if nm in g.chain:
                    j = g.chain.index(nm)
                    pos = cl['pos'][j]
                    faces.append(dict(id='c%d.%s' % (ci, nm), cyc=cyc, size=g.size[nm], kind='chain', pos=pos,
                                      ci=ci, nm=nm))
                else:
                    faces.append(dict(id='c%d.%s' % (ci, nm), cyc=cyc, size=g.size[nm], kind='top', pos=None,
                                      ci=ci, nm=nm))
        self.skipped_gaps = []
        for p in self.W:
            if cells[p][0] != 'g' or A.sz[p] == 'B':
                continue
            n = A.sz[p]
            q = (p + 1) % K
            right = self._side(p, q, at_next=True)
            left = self._side(p, (p - 1) % K, at_next=False)
            free = n - 2 - len(right) - len(left)
            if free < 0:
                self.skipped_gaps.append(p)
                continue
            cyc = ['v%d' % p, 'v%d' % q] + right + ['g%d:%d' % (p, k) for k in range(free)] + list(reversed(left))
            faces.append(dict(id='g%d' % p, cyc=[L_(s) for s in cyc], size=n, kind='gap', pos=p, ci=None, nm=None))
        self.faces = faces
        self.fid = {f['id']: i for i, f in enumerate(faces)}
        self.pos2face = {f['pos']: i for i, f in enumerate(faces) if f['pos'] is not None}
        self._post_faces(names)

    def _side(self, p, q, at_next):
        """Labels of gap face p beyond the f-vertex it shares with position q (q = p + 1: vertex v_{p+1};
        q = p - 1: vertex v_p): the forced arc of the cluster end there (without the f-vertex), or the spoke label."""
        A = self.A
        if A.cells[q][0] == 'g':
            return ['s%d' % ((p + 1) % K if at_next else p)]
        ci = A.cl[q]
        cl = A.clusters[ci]
        if cl['endP0'] == p:
            side = 'L'
        elif cl['endPL'] == p:
            side = 'R'
        else:
            raise ValueError('gap %d not next to an end of cluster %d' % (p, ci))
        arc = R.kind(cl['cls']).g.arcs[side]['verts']
        return [lab(ci, cl, v, self.vms[ci]) for v in arc[1:]]

    def _post_faces(self, names):
        A = self.A
        faces = self.faces
        vms = self.vms
        L_ = self.L_
        # forced identifications: common-end clusters (both end flanks modelled)
        self.forced = []
        for ci, cl in enumerate(A.clusters):
            kd = R.kind(cl['cls'])
            if not kd.common_end:
                continue
            a, b = cl['endP0'], cl['endPL']
            if a not in self.pos2face or b not in self.pos2face:
                continue
            fa, fb = faces[self.pos2face[a]], faces[self.pos2face[b]]
            if fa['kind'] != 'gap' or fb['kind'] != 'gap':
                continue
            zt = kd.g.arcs['L']['end']
            zl = L_(lab(ci, cl, zt, vms[ci]))
            zs = []
            for f, side in ((fa, 'L'), (fb, 'R')):
                arc = kd.g.arcs[side]['verts']
                prev = L_(lab(ci, cl, arc[-2], vms[ci]))
                cy = f['cyc']
                i = cy.index(zl)
                nb = [cy[i - 1], cy[(i + 1) % len(cy)]]
                other = [x for x in nb if x != prev]
                assert len(other) == 1
                zs.append(other[0])
            self.forced.append((zs[0], zs[1]))
        # f-labels and allowed f-labels per face
        self.nl = len(self.names)
        self.fpos = {}
        for s, i in names.items():
            if s[0] == 'v':
                self.fpos[i] = int(s[1:])
        self.allow = {}
        for fi, f in enumerate(faces):
            if f['pos'] is not None:
                for v in (f['pos'], (f['pos'] + 1) % K):
                    s = 'v%d' % v
                    if s in names:
                        self.allow.setdefault(names[s], 0)
                        self.allow[names[s]] |= 1 << fi
        for i in self.fpos:
            self.allow.setdefault(i, 0)
        # f-edges present
        self.flab_of_pos = {p: i for i, p in self.fpos.items()}
        self.fedges = set()
        for i, p in self.fpos.items():
            s = 'v%d' % ((p + 1) % K)
            if s in names:
                self.fedges.add(frozenset((i, names[s])))


class Search:
    """Union-find with undo + DFS over UNC pairs."""

    def __init__(self, M, cap=100000, forced_chords=(), forbid=(), cyc_cap=200000):
        self.M = M
        n = M.nl
        self.parent = list(range(n))
        self.size = [1] * n
        nf = len(M.faces)
        self.nf = nf
        self.mask = [0] * n
        for fi, f in enumerate(M.faces):
            for x in f['cyc']:
                self.mask[x] |= 1 << fi
        self.flab = [-1] * n
        for i in M.fpos:
            self.flab[i] = i
        self.undo = []
        self.rel = {}
        self.cap = cap
        self.cyc_cap = cyc_cap
        self.nodes = 0
        self.leaves = 0
        self.capped = False
        self.survivor = None
        self.forced_chords = set(forced_chords)     # pairs (fi, fj) that must get a chord
        self.forbid = set(forbid)                   # pairs (fi, fj) that must get no chord
        self.base_bad = None
        self.cyc_capped = False
        self.witness_positions = None
        self.pruned = 0
        self.use_l11 = False
        self.chosen_pos = []

    # ------------------------------------------------------------------ union-find
    def find(self, x):
        while self.parent[x] != x:
            x = self.parent[x]
        return x

    def merge(self, a, b):
        ra, rb = self.find(a), self.find(b)
        if ra == rb:
            return True
        if self.mask[ra] & self.mask[rb]:
            return False                                  # T1
        fa, fb = self.flab[ra], self.flab[rb]
        if fa >= 0 and fb >= 0:
            return False                                  # two f-vertices
        nm = self.mask[ra] | self.mask[rb]
        nfl = fa if fa >= 0 else fb
        if nfl >= 0 and nm & ~self.M.allow[nfl]:
            return False                                  # T5
        if bin(nm).count('1') + (1 if nfl >= 0 else 0) > 3:
            return False                                  # vertex on > 3 faces
        if self.size[ra] < self.size[rb]:
            ra, rb = rb, ra
        self.undo.append((rb, ra, self.mask[ra], self.flab[ra], self.size[ra]))
        self.parent[rb] = ra
        self.mask[ra] = nm
        self.flab[ra] = nfl
        self.size[ra] += self.size[rb]
        # T4 for decided pairs among the faces at the merged vertex
        fl = [i for i in range(self.nf) if nm >> i & 1]
        # T2 at the merged vertex: every edge at ra lies on at most two faces (f counted)
        nb = {}
        for fi in fl:
            cy = self.M.faces[fi]['cyc']
            n = len(cy)
            for k in range(n):
                if self.find(cy[k]) == ra:
                    for w in (cy[k - 1], cy[(k + 1) % n]):
                        rw = self.find(w)
                        nb.setdefault(rw, set()).add(fi)
        if self.flab[ra] >= 0:
            p0 = self.M.fpos[self.flab[ra]]
            for q in ((p0 + 1) % K, (p0 - 1) % K):
                lq = self.M.flab_of_pos.get(q)
                if lq is not None:
                    nb.setdefault(self.find(lq), set()).add(-1)
        for rw, fs in nb.items():
            if len(fs) > 2:
                return False
        for x in range(len(fl)):
            for y in range(x + 1, len(fl)):
                r = self.rel.get((fl[x], fl[y]))
                if r is None:
                    continue
                if r == 'non':
                    return False
                e0, e1 = r
                if self.find(e0) != ra and self.find(e1) != ra:
                    return False
        return True

    def rollback(self, mark):
        while len(self.undo) > mark:
            rb, ra, m, fl, sz = self.undo.pop()
            self.parent[rb] = rb
            self.mask[ra] = m
            self.flab[ra] = fl
            self.size[ra] = sz

    def classes(self, fi):
        return [self.find(x) for x in self.M.faces[fi]['cyc']]

    def common(self, fi, fj):
        a = set(self.classes(fi))
        return [x for x in set(self.classes(fj)) if x in a]

    def edge_ok(self):
        """T2: an edge on more than two faces (f counted)."""
        cnt = {}
        for fi in range(self.nf):
            cy = self.classes(fi)
            n = len(cy)
            for k in range(n):
                e = (cy[k], cy[(k + 1) % n]) if cy[k] < cy[(k + 1) % n] else (cy[(k + 1) % n], cy[k])
                cnt[e] = cnt.get(e, 0) + 1
        for fe in self.M.fedges:
            a, b = tuple(fe)
            a, b = self.find(a), self.find(b)
            e = (a, b) if a < b else (b, a)
            cnt[e] = cnt.get(e, 0) + 1
        return all(v <= 2 for v in cnt.values())

    # ------------------------------------------------------------------ base model
    def prepare(self):
        M = self.M
        for a, b in M.forced:
            if not self.merge(a, b):
                self.base_bad = 'forced identification contradiction'
                return False
        # statuses
        self.unc = []
        nf = self.nf
        for i in range(nf):
            for j in range(i + 1, nf):
                com = self.common(i, j)
                fi, fj = M.faces[i], M.faces[j]
                if len(com) == 2:
                    ci_ = self.classes(i)
                    cj_ = self.classes(j)
                    if self._consec(ci_, com) and self._consec(cj_, com):
                        self.rel[(i, j)] = (com[0], com[1])
                        continue
                    self.base_bad = 'two non-edge common vertices %s %s' % (fi['id'], fj['id'])
                    return False
                if com:
                    self.base_bad = '%d common vertices %s %s' % (len(com), fi['id'], fj['id'])
                    return False
                if self._cna(i, j):
                    self.rel[(i, j)] = 'non'
                else:
                    self.unc.append((i, j))
        if not self.edge_ok():
            self.base_bad = 'edge on >2 faces in base'
            return False
        # free edges per face (base)
        self.free = []
        cnt = {}
        for fi in range(nf):
            cy = self.classes(fi)
            for k in range(len(cy)):
                e = frozenset((cy[k], cy[(k + 1) % len(cy)]))
                cnt[e] = cnt.get(e, 0) + 1
        fset = set(frozenset((self.find(a), self.find(b))) for a, b in (tuple(x) for x in M.fedges))
        for fi in range(nf):
            cyl = M.faces[fi]['cyc']
            n = len(cyl)
            fr = []
            for k in range(n):
                a, b = cyl[k], cyl[(k + 1) % n]
                e = frozenset((self.find(a), self.find(b)))
                if cnt[e] == 1 and e not in fset:
                    fr.append((a, b))
            self.free.append(fr)
        return True

    def _consec(self, cyc, com):
        n = len(cyc)
        a, b = com
        for k in range(n):
            if {cyc[k], cyc[(k + 1) % n]} == {a, b}:
                return True
        return False

    def _cna(self, i, j):
        M = self.M
        A = M.A
        fi, fj = M.faces[i], M.faces[j]
        for x, y in ((fi, fj), (fj, fi)):
            if x['size'] == 3 and x['pos'] is not None:
                if y['pos'] is None or (y['pos'] - x['pos']) % K not in (1, K - 1):
                    return True                                   # K3
            if x['size'] == 3 and x['kind'] == 'top':
                cl = A.clusters[x['ci']]
                kt = k3t(R.kind(cl['cls']).key)
                if x['nm'] in kt:
                    al = kt[x['nm']]
                    ok_nb = ((y['ci'] == x['ci'] and y['nm'] in al) or
                             (y['pos'] is not None and y['pos'] == cl['endP0'] and 'END_L' in al) or
                             (y['pos'] is not None and y['pos'] == cl['endPL'] and 'END_R' in al))
                    if not ok_nb:
                        return True                               # K3t
        if fi['size'] + fj['size'] - 2 in U7:
            return True
        if fi['ci'] is not None and fi['ci'] == fj['ci']:
            return True
        return False

    # ------------------------------------------------------------------ search
    def run(self):
        """Returns 'refuted', 'survivor', 'capped' or 'base_bad'."""
        if not self.prepare():
            return 'base_bad'
        order = sorted(self.unc, key=self._prio)
        for pr in self.forced_chords:
            if pr not in self.unc:
                return 'bad_forced'
        self.order = order
        # candidate labels for future merges at depth k: endpoints of base-free edges of faces of order[k:]
        self.cand = [None] * (len(order) + 1)
        acc = set()
        self.cand[len(order)] = frozenset()
        for k in range(len(order) - 1, -1, -1):
            i, j = order[k]
            for fi in (i, j):
                for a, b in self.free[fi]:
                    acc.add(a)
                    acc.add(b)
            self.cand[k] = frozenset(acc)
        self.witness = None
        if self.witness_positions:
            self.witness = self.boundary_labels(self.witness_positions)
        try:
            ok = self.dfs(0)
        except _Cap:
            self.capped = True
            return 'capped'
        return 'survivor' if ok else 'refuted'

    def _prio(self, pr):
        i, j = pr
        fi, fj = self.M.faces[i], self.M.faces[j]
        forced = 0 if pr in self.forced_chords else 1
        pi = fi['pos'] if fi['pos'] is not None else self.M.A.clusters[fi['ci']]['pos'][0]
        pj = fj['pos'] if fj['pos'] is not None else self.M.A.clusters[fj['ci']]['pos'][0]
        d = min((pi - pj) % K, (pj - pi) % K)
        return (forced, d, fi['size'] * fj['size'])

    def dfs(self, k):
        self.nodes += 1
        if self.nodes > self.cap:
            raise _Cap()
        if self.witness is not None:
            cls = [self.find(x) for x in self.witness]
            if len(set(cls)) == len(cls):
                mg = set(self.find(x) for x in self.cand[k])
                if sum(1 for c in cls if c in mg) < 2:
                    self.pruned += 1
                    return False          # the U7 cycle `witness` survives in every pattern below: all refuted
        if k == len(self.order):
            self.leaves += 1
            if self.leaf_ok():
                self.survivor = self.snapshot()
                return True
            return False
        i, j = self.order[k]
        pr = (i, j)
        # option: no chord
        if pr not in self.forced_chords:
            if not self.common(i, j):
                self.rel[pr] = 'non'
                r = self.dfs(k + 1)
                del self.rel[pr]
                if r:
                    return True
        if pr in self.forbid:
            return False
        pij = None
        if self.use_l11:
            pi_, pj_ = self.M.faces[i]['pos'], self.M.faces[j]['pos']
            if pi_ is not None and pj_ is not None:
                pij = (pi_, pj_)
                for (c, d) in self.chosen_pos:
                    if len({pi_, pj_, c, d}) == 4 and _inside(pi_, pj_, c) != _inside(pi_, pj_, d):
                        return False          # L11: would cross a chosen chord
        if pij is not None:
            self.chosen_pos.append(pij)
        r = self._chords(k, i, j, pr)
        if pij is not None:
            self.chosen_pos.pop()
        return r

    def _chords(self, k, i, j, pr):
        for (a0, a1) in self.free[i]:
            for (b0, b1) in self.free[j]:
                for (x0, x1) in ((b0, b1), (b1, b0)):
                    mark = len(self.undo)
                    self.rel[pr] = (a0, a1)
                    ok = self.merge(a0, x0) and self.merge(a1, x1)
                    if ok:
                        com = self.common(i, j)
                        ra, rb = self.find(a0), self.find(a1)
                        ok = all(c in (ra, rb) for c in com)
                    if ok:
                        r = self.dfs(k + 1)
                        if r:
                            return True
                    del self.rel[pr]
                    self.rollback(mark)
        return False

    def boundary_labels(self, positions):
        """Boundary cycle (base labels) of the union of the faces at `positions` (a run), or None if it is not a
        single simple cycle."""
        M = self.M
        fis = []
        for p in positions:
            if p not in M.pos2face:
                return None
            fis.append(M.pos2face[p])
        cnt = {}
        rep_ = {}
        for fi in fis:
            cy = M.faces[fi]['cyc']
            n = len(cy)
            for k in range(n):
                a, b = self.find(cy[k]), self.find(cy[(k + 1) % n])
                rep_.setdefault(a, cy[k])
                rep_.setdefault(b, cy[(k + 1) % n])
                e = (a, b) if a < b else (b, a)
                cnt[e] = cnt.get(e, 0) + 1
        bnd = [e for e, c in cnt.items() if c == 1]
        adj = {}
        for a, b in bnd:
            adj.setdefault(a, []).append(b)
            adj.setdefault(b, []).append(a)
        if any(len(v) != 2 for v in adj.values()):
            return None
        start = next(iter(adj))
        cyc = [start]
        prev, cur = None, start
        while True:
            nxts = [w for w in adj[cur] if w != prev]
            nxt = nxts[0] if prev is not None else adj[cur][0]
            if nxt == start:
                break
            cyc.append(nxt)
            prev, cur = cur, nxt
            if len(cyc) > len(adj):
                return None
        if len(cyc) != len(adj) or len(cyc) not in U7:
            return None
        return [rep_[c] for c in cyc]

    def snapshot(self):
        ch = []
        for pr in self.order:
            r = self.rel.get(pr)
            if r is not None and r != 'non':
                ch.append((self.M.faces[pr[0]]['id'], self.M.faces[pr[1]]['id']))
        return ch

    # ------------------------------------------------------------------ complete-pattern tests
    def leaf_ok(self):
        M = self.M
        nf = self.nf
        fcyc = [self.classes(fi) for fi in range(nf)]
        edges = {}
        nbr = {}
        vf = {}
        for fi, cy in enumerate(fcyc):
            n = len(cy)
            for k in range(n):
                a, b = cy[k], cy[(k + 1) % n]
                e = (a, b) if a < b else (b, a)
                edges.setdefault(e, set()).add(fi)
                nbr.setdefault(a, set()).add(b)
                nbr.setdefault(b, set()).add(a)
                vf.setdefault(a, set()).add(fi)
        fcls = {}
        for i in M.fpos:
            r = self.find(i)
            fcls[r] = M.fpos[i]
            vf.setdefault(r, set()).add(-1)
        for fe in M.fedges:
            a, b = (self.find(x) for x in fe)
            e = (a, b) if a < b else (b, a)
            edges.setdefault(e, set()).add(-1)
            nbr.setdefault(a, set()).add(b)
            nbr.setdefault(b, set()).add(a)
        # T3 degree
        for v, ns in nbr.items():
            if len(ns) > 3:
                return False
        # T6 third faces
        if not self.t6(edges, nbr, vf, fcyc, fcls):
            return False
        # T7 cycles
        st, cy = find_cycle_capped(nbr, [L for L in (4, 8, 16, 32) if L <= len(nbr)], self.cyc_cap)
        if st == 'found':
            return False
        if st == 'cap':
            self.cyc_capped = True
        return True

    def t6(self, edges, nbr, vf, fcyc, fcls):
        free = [e for e, fs in edges.items() if len(fs) == 1]
        if not free:
            return True
        idx = {e: k for k, e in enumerate(free)}
        par = list(range(len(free)))

        def fnd(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x
        at = {}
        for e in free:
            for v in e:
                at.setdefault(v, []).append(e)
        linked_deg = {}
        for v, es in at.items():
            if len(nbr.get(v, ())) == 3 and len(vf.get(v, ())) == 2:
                if len(es) != 2:
                    continue              # cannot happen for a consistent model; never used as a refutation
                a, b = idx[es[0]], idx[es[1]]
                par[fnd(a)] = fnd(b)
                linked_deg[v] = 2
        comps = {}
        for e in free:
            comps.setdefault(fnd(idx[e]), []).append(e)
        for es in comps.values():
            if len(es) < 2:
                continue
            # two edges of the third face on one known face (f included)
            seen = {}
            for e in es:
                (fi,) = tuple(edges[e])
                if fi in seen:
                    return False
                seen[fi] = e
            verts = set()
            for e in es:
                verts |= set(e)
            closed = all(linked_deg.get(v) == 2 for v in verts) and len(verts) == len(es)
            if closed:
                L = len(es)
                if L in U7 or L < 3:
                    return False
                fe = [e for e in es if -1 in edges[e]]
                # (a free edge on f only: the third face is the f-neighbour at that position, which is unmodelled)
                if fe:
                    a, b = fe[0]
                    pa, pb = fcls.get(a), fcls.get(b)
                    if pa is not None and pb is not None:
                        q = pa if (pb - pa) % K == 1 else pb
                        szq = self.M.A.sz[q]
                        if szq != 'B' and szq != L:
                            return False
                        if szq == 'B' and L < 11:
                            return False
                fv = verts & set(fcls)
                if fv:
                    fe2 = [e for e in es if e[0] in fcls and e[1] in fcls and (fcls[e[0]] - fcls[e[1]]) % K in (1, K - 1)]
                    if len(fv) != 2 or len(fe2) != 1 or set(fe2[0]) != fv:
                        return False      # the closed third face meets f outside one f-edge
                for fi, cy in enumerate(fcyc):
                    com = verts & set(cy)
                    if len(com) == 1 or len(com) >= 3:
                        return False
                    if len(com) == 2:
                        x, y = tuple(com)
                        e = (x, y) if x < y else (y, x)
                        if e not in edges or fi not in edges[e] or e not in set(es):
                            return False
        return True


class _Cap(Exception):
    pass


def _inside(a, b, x):
    """x strictly inside the cyclic interval from a to b (forward)."""
    return 0 < (x - a) % K < (b - a) % K


def find_cycle_capped(adj, lengths, cap):
    """('found', cycle) / ('none', None) / ('cap', None)."""
    if not lengths:
        return 'none', None
    adj = {v: sorted(ns) for v, ns in adj.items()}
    verts = sorted(adj)
    idx = {v: i for i, v in enumerate(verts)}
    nodes = [0]
    for L in sorted(lengths):
        for s in verts:
            si = idx[s]
            dist = {s: 0}
            fr = [s]
            while fr:
                nf = []
                for u in fr:
                    for w in adj[u]:
                        if idx[w] >= si and w not in dist:
                            dist[w] = dist[u] + 1
                            nf.append(w)
                fr = nf
            path = [s]
            onp = {s}

            def dfs(u, d):
                nodes[0] += 1
                if nodes[0] > cap:
                    return None
                for w in adj[u]:
                    if idx[w] < si:
                        continue
                    if w == s:
                        if d + 1 == L:
                            return list(path)
                        continue
                    if w in onp or w not in dist or d + 1 + dist[w] > L:
                        continue
                    path.append(w)
                    onp.add(w)
                    r = dfs(w, d + 1)
                    if r is not None:
                        return r
                    path.pop()
                    onp.discard(w)
                return None
            r = dfs(s, 0)
            if r is not None:
                return 'found', r
            if nodes[0] > cap:
                return 'cap', None
    return 'none', None


def refute(A, window, cap=100000, forced_chords=(), forbid=(), contacts=(), witness_run=None, l11=False):
    """Build the local model of `window` and search all chord patterns.  forced_chords / forbid: pairs of face ids.
    Returns (status, info)."""
    M = Model(A, window, contacts)
    S = Search(M, cap=cap)
    fc = []
    for a, b in forced_chords:
        if a not in M.fid or b not in M.fid:
            return 'bad_forced', None
        i, j = sorted((M.fid[a], M.fid[b]))
        fc.append((i, j))
    fb = []
    for a, b in forbid:
        if a in M.fid and b in M.fid:
            i, j = sorted((M.fid[a], M.fid[b]))
            fb.append((i, j))
    S.forced_chords = set(fc)
    S.forbid = set(fb)
    S.witness_positions = witness_run
    S.use_l11 = l11
    st = S.run()
    info = dict(nodes=S.nodes, leaves=S.leaves, pruned=S.pruned, witness=S.witness is not None, base_bad=S.base_bad, survivor=S.survivor, cyc_capped=S.cyc_capped,
                skipped_gaps=M.skipped_gaps, nfaces=len(M.faces), nunc=len(getattr(S, 'unc', [])))
    return st, info
