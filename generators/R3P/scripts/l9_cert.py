"""L9 certificate pilot (12-09): certificates for refuted local models, checked by L9/LcCert.lean.

Certificate (Lean `LC`): `node kids` (one kid per option of the next UNC pair: the no-chord option unless the pair is
a forced chord, then the chord options unless L11 blocks them), `fm code d` (an option that fails: 0 common class
for the no-chord option; 1 T1, 2 two f-vertices, 3 T5, 4 more than 3 faces, 5 T2, 6 T4 at merge d[0] of a chord;
7 a common class off the chord ends), leaves `t7 cyc ed` (a cycle of U7 length, distinct classes, an edge witness per
edge), `t3 v ws ed` (four neighbours), `t6 r vs d` (third-face test: r = 1 a path of free edges whose end edges lie
on one face; r = 3, 4, 5 a closed cycle of free edges with the size, f or face rule), `pr` (witness prune).
The search is the mirror of S17B's search (scripts/l9_mirror.py); the checker below mirrors LcCert.lean.
Usage: l9_cert.py [export NAME idx,...]"""
import sys, os, json, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l9_mirror as X
sys.path.insert(0, '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S17B')
import s17b_lm as LM

WD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9'
LEAN = '/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/L9/LcZ'
U7S = (4, 8, 16, 32, 64, 128)


# ------------------------------------------------------------------ search with witnesses (list states of the mirror)
def lowbit(x):
    return (x & -x).bit_length() - 1


def edge_pos(m, st, A, B):
    """An edge witness (tag, pos) for the class edge {A, B}: a face position or an f-edge start; else None."""
    for fi, cy in enumerate(m.faces):
        n = len(cy)
        for p in range(n):
            x, y = X.gR(st, cy[p]), X.gR(st, cy[(p + 1) % n])
            if {x, y} == {A, B} and x != y:
                return (fi + 1, p)
    for p in range(m.K):
        lp, lq = m.fLabAt(p), m.fLabAt((p + 1) % m.K)
        if lp is not None and lq is not None and {X.gR(st, lp), X.gR(st, lq)} == {A, B}:
            return (0, p)
    return None


def edge_tags_pos(m, st, A, B):
    out = {}
    for fi, cy in enumerate(m.faces):
        n = len(cy)
        for p in range(n):
            if {X.gR(st, cy[p]), X.gR(st, cy[(p + 1) % n])} == {A, B}:
                out.setdefault(fi + 1, p)
    for p in range(m.K):
        lp, lq = m.fLabAt(p), m.fLabAt((p + 1) % m.K)
        if lp is not None and lq is not None and {X.gR(st, lp), X.gR(st, lq)} == {A, B}:
            out.setdefault(0, p)
    return out


def apply_union(m, st, ra, rb, nm, nfl):
    rep2 = [ra if r == rb else r for r in st.rep]
    fm2 = list(st.fm)
    fm2[ra] = nm
    fl2 = list(st.fl)
    fl2[ra] = nfl
    return st.copy(rep=rep2, fm=fm2, fl=fl2)


def mergeW(m, st, a, b, mi):
    ra, rb = X.gR(st, a), X.gR(st, b)
    if ra == rb:
        return st, None
    ma, mb = st.fm[ra], st.fm[rb]
    if ma & mb:
        return None, (1, [mi, lowbit(ma & mb)])
    fa, fb = st.fl[ra], st.fl[rb]
    if fa and fb:
        return None, (2, [mi])
    nm = ma | mb
    nfl = fa if fa else fb
    if nfl and (nm & m.allow.get(nfl - 1, 0)) != nm:
        return None, (3, [mi, lowbit(nm & ~m.allow.get(nfl - 1, 0))])
    if X.popc(nm, len(m.faces)) + (1 if nfl else 0) > 3:
        return None, (4, [mi])
    st2 = apply_union(m, st, ra, rb, nm, nfl)
    fl = [i for i in range(len(m.faces)) if nm >> i & 1]
    prs = []
    for i in fl:
        prs += X.faceNbrs(m, st2.rep, ra, i)
    if nfl:
        p0 = m.fposd[nfl - 1]
        for q in ((p0 + 1) % m.K, (p0 + m.K - 1) % m.K):
            lq = m.fLabAt(q)
            if lq is not None:
                prs.append((st2.rep[lq], 0))
    if not X.t2At(prs):
        for rw in X.dedup([q[0] for q in prs]):
            tp = edge_tags_pos(m, st2, ra, rw)
            if len(tp) > 2:
                ts = sorted(tp)[:3]
                d = [mi, rw]
                for t in ts:
                    d += [t, tp[t]]
                return None, (5, d)
        raise AssertionError('T2 witness not found')
    for x in fl:
        for y in fl:
            if x < y:
                r = X.relOf(st2, x, y)
                if r is None:
                    continue
                if r[1] is None or not (st2.rep[r[1][0]] == ra or st2.rep[r[1][1]] == ra):
                    return None, (6, [mi, x, y])
    return st2, None


def labs_with_root(m, st, fi, c):
    return [x for x in m.faces[fi] if X.gR(st, x) == c]


# ---- leaf witnesses
def leaf_graph(m, st):
    te = X.tagEdges(m, st)
    es = X.dedup([t[0] for t in te])
    nbr = {}
    for a, b in es:
        nbr.setdefault(a, set()).add(b)
        nbr.setdefault(b, set()).add(a)
    return te, es, nbr


def t7W(m, st, nbr):
    s, cy = LM.find_cycle_capped(nbr, [L for L in (4, 8, 16, 32) if L <= len(nbr)], 200000)
    if s != 'found':
        return None
    ed = []
    n = len(cy)
    for q in range(n):
        e = edge_pos(m, st, cy[q], cy[(q + 1) % n])
        if e is None:
            return None
        ed.append(e)
    return ('t7', list(cy), ed)


def t3W(m, st, nbr):
    for v in sorted(nbr):
        if len(nbr[v]) > 3:
            ws = sorted(nbr[v])[:4]
            return ('t3', v, ws, [edge_pos(m, st, v, w) for w in ws])
    return None


def t6W(m, st, te, nbr):
    """A T6 witness (rule, vertex sequence, data), following X.t6Bad; closed U7 cycles go to t7 (caller)."""
    es = X.dedup([t[0] for t in te])
    free = [e for e in es if len(X.tagsOf(te, e)) == 1]
    if not free:
        return None
    fcls = dict((X.gR(st, a), p) for a, p in m.fpos)

    def vf(v):
        return len(X.dedup([t[1] for t in te if (t[0][0] == v or t[0][1] == v) and t[1] != 0])) + (1 if v in fcls else 0)

    def atv(v):
        return [e for e in free if v in e]
    verts = X.dedup([x for e in free for x in e])
    linked = set(v for v in verts if len(nbr.get(v, ())) == 3 and vf(v) == 2 and len(atv(v)) == 2)
    # components
    comp = {e: e for e in free}

    def fnd(e):
        while comp[e] != e:
            e = comp[e]
        return e
    for v in linked:
        a, b = atv(v)
        ra, rb = fnd(a), fnd(b)
        if ra != rb:
            comp[rb] = ra
    groups = collections.OrderedDict()
    for e in free:
        groups.setdefault(fnd(e), []).append(e)
    for ces in groups.values():
        if len(ces) < 2:
            continue
        tg = [X.tagsOf(te, e)[0] for e in ces]
        # rule 1: two edges on one face: a path of free edges through linked vertices
        seen = {}
        pair = None
        for e, g in zip(ces, tg):
            if g in seen:
                pair = (seen[g], e)
                break
            seen[g] = e
        if pair is not None:
            path = edge_path(pair[0], pair[1], ces, linked)
            if path is not None:
                return (1, path, [])
            raise AssertionError('no linked path')
        cv = X.dedup([x for e in ces for x in e])
        closed = all(v in linked for v in cv) and len(cv) == len(ces)
        if not closed:
            continue
        cyc = cycle_order(ces)
        L = len(ces)
        if X.inU7(L) or L < 3:
            return ('t7cyc', cyc, [])
        fe = [t for t in range(L) if 0 in X.tagsOf(te, X.ordP(cyc[t], cyc[(t + 1) % L]))]
        for t in fe:
            a, b = cyc[t], cyc[(t + 1) % L]
            pa, pb = fcls.get(a), fcls.get(b)
            if pa is not None and pb is not None:
                q = pa if (pb + m.K - pa) % m.K == 1 else pb
                szq = m.szat[q]
                if (szq != 0 and szq != L) or (szq == 0 and L < 11):
                    return (3, cyc, [t])
        fv = [v for v in cyc if v in fcls]
        if fv:
            fe2 = [t for t in range(L) if cyc[t] in fcls and cyc[(t + 1) % L] in fcls and
                   ((fcls[cyc[t]] + m.K - fcls[cyc[(t + 1) % L]]) % m.K == 1 or
                    (fcls[cyc[(t + 1) % L]] + m.K - fcls[cyc[t]]) % m.K == 1)]
            if len(fv) != 2 or len(fe2) != 1 or not ({cyc[fe2[0]], cyc[(fe2[0] + 1) % L]} == set(fv)):
                # 12-11: name the f-label of an f-class (same class, so the checker's Xs is unchanged; lcF4)
                flab = dict((X.gR(st, a2), a2) for a2, p2 in m.fpos)
                return (4, [flab.get(v, v) for v in cyc], [])
        for fi in range(len(m.faces)):
            cy = X.classesOf(m, st, fi)
            com = [v for v in cyc if v in cy]
            if len(com) == 1 or len(com) >= 3:
                return (5, cyc, [fi])
            if len(com) == 2:
                e = X.ordP(com[0], com[1])
                incyc = any(X.ordP(cyc[t], cyc[(t + 1) % L]) == e for t in range(L))
                if (fi + 1) not in X.tagsOf(te, e) or not incyc:
                    return (5, cyc, [fi])
    return None


def edge_path(e1, e2, ces, linked):
    """Vertex sequence x0..xm of a path of edges from e1 to e2 inside the component (interior vertices linked)."""
    prev = {e1: None}
    dq = collections.deque([e1])
    while dq:
        e = dq.popleft()
        if e == e2:
            break
        for v in e:
            if v not in linked:
                continue
            for f in ces:
                if f != e and v in f and f not in prev:
                    prev[f] = (e, v)
                    dq.append(f)
    if e2 not in prev:
        return None
    seq = [e2]
    while prev[seq[-1]] is not None:
        seq.append(prev[seq[-1]][0])
    seq.reverse()
    # vertex sequence
    if len(seq) == 1:
        return None
    shared = [set(seq[t]) & set(seq[t + 1]) for t in range(len(seq) - 1)]
    vs = [(set(seq[0]) - shared[0]).pop()]
    for t in range(len(seq) - 1):
        vs.append(shared[t].pop())
    vs.append((set(seq[-1]) - {vs[-1]}).pop())
    return vs


def cycle_order(ces):
    adj = collections.defaultdict(list)
    for a, b in ces:
        adj[a].append(b)
        adj[b].append(a)
    start = ces[0][0]
    cyc = [start]
    prev, cur = None, start
    while True:
        nx = [w for w in adj[cur] if w != prev]
        nxt = nx[0]
        if nxt == start:
            break
        cyc.append(nxt)
        prev, cur = cur, nxt
    return cyc


def leafW(m, st):
    te, es, nbr = leaf_graph(m, st)
    w = t7W(m, st, nbr)
    if w is not None:
        return w
    w = t3W(m, st, nbr)
    if w is not None:
        return w
    w = t6W(m, st, te, nbr)
    if w is None:
        return None
    if w[0] == 't7cyc':
        cyc = w[1]
        ed = [edge_pos(m, st, cyc[q], cyc[(q + 1) % len(cyc)]) for q in range(len(cyc))]
        return ('t7', cyc, ed)
    return ('t6', w[0], w[1], w[2])


def gen(m, pre, st, k):
    if X.witPrune(m, pre, st, k) and X.inU7(len(m.wit)):
        return ('pr',)
    if k >= len(m.order):
        return leafW(m, st)
    p = m.order[k]
    i, j = p
    kids = []
    if p not in m.forcedCh:
        com = X.commonC(m, st, i, j)
        if com:
            c = com[0]
            kids.append(('fm', 0, [labs_with_root(m, st, i, c)[0], labs_with_root(m, st, j, c)[0]]))
        else:
            sub = gen(m, pre, st.copy(rel=[(p, None)] + st.rel), k + 1)
            if sub is None:
                return None
            kids.append(sub)
    if not X.l11Blocked(m, st, i, j):
        pi, pj = m.fcp[i], m.fcp[j]
        ch2 = st.ch if (pi == 0 or pj == 0) else [(pi, pj)] + st.ch
        for ab in X.chordsOf(pre, i, j):
            st1 = st.copy(rel=[(p, ab[0])] + st.rel, ch=ch2)
            st2, w = mergeW(m, st1, ab[0][0], ab[1][0], 1)
            if w:
                kids.append(('fm', w[0], w[1]))
                continue
            st3, w = mergeW(m, st2, ab[0][1], ab[1][1], 2)
            if w:
                kids.append(('fm', w[0], w[1]))
                continue
            ra, rb = X.gR(st3, ab[0][0]), X.gR(st3, ab[0][1])
            bad = [c for c in X.commonC(m, st3, i, j) if c not in (ra, rb)]
            if bad:
                c = bad[0]
                kids.append(('fm', 7, [labs_with_root(m, st3, i, c)[0], labs_with_root(m, st3, j, c)[0]]))
                continue
            sub = gen(m, pre, st3, k + 1)
            if sub is None:
                return None
            kids.append(sub)
    return ('node', kids)


# ------------------------------------------------------------------ checker (mirror of L9/LcCert.lean)
class PS:
    def __init__(self, par, msk, fl, relN, relE, ch):
        self.par, self.msk, self.fl, self.relN, self.relE, self.ch = par, msk, fl, relN, relE, ch


def pfind(par, x):
    for _ in range(128):
        y = par[x]
        if y == x:
            return x
        x = y
    return x


def umerge(s, a, b):
    ra, rb = pfind(s.par, a), pfind(s.par, b)
    if ra == rb:
        return s
    par = list(s.par)
    par[rb] = ra
    msk = list(s.msk)
    msk[ra] = s.msk[ra] | s.msk[rb]
    fl = list(s.fl)
    fl[ra] = s.fl[ra] if s.fl[ra] else s.fl[rb]
    return PS(par, msk, fl, s.relN, s.relE, s.ch)


def edgeWP(m, s, A, B, t, p):
    if t > 0:
        if t - 1 >= len(m.faces):
            return False
        cy = m.faces[t - 1]
        n = len(cy)
        if p >= n:
            return False
        x, y = pfind(s.par, cy[p]), pfind(s.par, cy[(p + 1) % n])
        return (x == A and y == B) or (x == B and y == A)
    lp, lq = m.fLabAt(p), m.fLabAt((p + 1) % m.K)
    if lp is None or lq is None:
        return False
    x, y = pfind(s.par, lp), pfind(s.par, lq)
    return (x == A and y == B) or (x == B and y == A)


def mergeFail(m, s, a, b, code, d):
    ra, rb = pfind(s.par, a), pfind(s.par, b)
    ma, mb = s.msk[ra], s.msk[rb]
    fa, fb = s.fl[ra], s.fl[rb]
    nm = ma | mb
    nfl = fa if fa else fb
    if code == 1:
        f = d[0]
        return ra != rb and (ma >> f & 1) == 1 and (mb >> f & 1) == 1
    if code == 2:
        return ra != rb and fa != 0 and fb != 0
    if code == 3:
        f = d[0]
        return ra != rb and nfl != 0 and (nm >> f & 1) == 1 and (m.allow.get(nfl - 1, 0) >> f & 1) == 0
    if code == 4:
        return ra != rb and X.popc(nm, len(m.faces)) + (1 if nfl else 0) > 3
    s2 = umerge(s, a, b)
    R = pfind(s2.par, a)
    if code == 5:
        w, t1, p1, t2, p2, t3, p3 = d
        W = pfind(s2.par, w)
        return R != W and X.nodup([t1, t2, t3]) and edgeWP(m, s2, R, W, t1, p1) and edgeWP(m, s2, R, W, t2, p2) \
            and edgeWP(m, s2, R, W, t3, p3)
    if code == 6:
        x, y = d
        if not (x < y and (s2.msk[R] >> x & 1) and (s2.msk[R] >> y & 1)):
            return False
        if (x, y) in s2.relN:
            return True
        e = s2.relE.get((x, y))
        return e is not None and pfind(s2.par, e[0]) != R and pfind(s2.par, e[1]) != R
    return False


def chordPre(m, s, p, ab):
    pi, pj = m.fcp[p[0]], m.fcp[p[1]]
    ch = s.ch if (pi == 0 or pj == 0) else [(pi, pj)] + s.ch
    relE = dict(s.relE)
    relE[p] = ab[0]
    return PS(s.par, s.msk, s.fl, s.relN, relE, ch)


def chordFail(m, s1, p, ab, code, d):
    (a0, a1), (x0, x1) = ab
    if code == 7:
        s3 = umerge(umerge(s1, a0, x0), a1, x1)
        u, v = d
        c = pfind(s3.par, u)
        return u in m.faces[p[0]] and v in m.faces[p[1]] and c == pfind(s3.par, v) and \
            c != pfind(s3.par, a0) and c != pfind(s3.par, a1)
    mi = d[0]
    if mi == 1:
        return mergeFail(m, s1, a0, x0, code, d[1:])
    if mi == 2:
        return mergeFail(m, umerge(s1, a0, x0), a1, x1, code, d[1:])
    return False


def l11B(m, s, i, j):
    pi, pj = m.fcp[i], m.fcp[j]
    if pi == 0 or pj == 0:
        return False
    return any(X.nodup([pi, pj, c, d]) and X.insideC(m.K, pi - 1, pj - 1, c - 1) != X.insideC(m.K, pi - 1, pj - 1, d - 1)
               for c, d in s.ch)


def optsOf(m, pre, s, k):
    p = m.order[k]
    o = [] if p in m.forcedCh else [None]
    if not l11B(m, s, p[0], p[1]):
        o += X.chordsOf(pre, p[0], p[1])
    return o


def leafEdges(m, s):
    out = []
    for fi, cy in enumerate(m.faces):
        n = len(cy)
        for q in range(n):
            out.append((X.ordP(pfind(s.par, cy[q]), pfind(s.par, cy[(q + 1) % n])), fi + 1))
    for a, b in m.fedges:
        out.append((X.ordP(pfind(s.par, a), pfind(s.par, b)), 0))
    return out


def t6Ok(m, s, r, vs, d):
    ae = leafEdges(m, s)

    def tagsE(A, B):
        return X.dedup([t[1] for t in ae if t[0] == X.ordP(A, B)])

    def nbrsV(V):
        return X.dedup([t[0][1] if t[0][0] == V else t[0][0] for t in ae if t[0][0] == V or t[0][1] == V])

    def nfacesV(V):
        return sum(1 for i in range(len(m.faces)) if s.msk[V] >> i & 1) + (1 if s.fl[V] != 0 else 0)

    def linked(V):
        nb = nbrsV(V)
        return len(nb) == 3 and nfacesV(V) == 2 and sum(1 for W in nb if len(tagsE(V, W)) == 1) == 2
    Xs = [pfind(s.par, x) for x in vs]
    if r == 1:
        mm = len(Xs) - 1
        if mm < 2 or not X.nodup(Xs):
            return False
        tg = []
        for t in range(1, mm + 1):
            g = tagsE(Xs[t - 1], Xs[t])
            if len(g) != 1:
                return False
            tg.append(g[0])
        return all(linked(Xs[t]) for t in range(1, mm)) and tg[0] == tg[-1]
    L = len(Xs)
    if L < 3 or not X.nodup(Xs):
        return False
    tg = []
    for t in range(L):
        g = tagsE(Xs[t], Xs[(t + 1) % L])
        if len(g) != 1:
            return False
        tg.append(g[0])
    if not all(linked(V) for V in Xs):
        return False
    fposC = lambda V: m.fposd[s.fl[V] - 1] if s.fl[V] != 0 else None
    if r == 3:
        t = d[0]
        if t >= L or tg[t] != 0:
            return False
        pa, pb = fposC(Xs[t]), fposC(Xs[(t + 1) % L])
        if pa is None or pb is None:
            return False
        q = pa if (pb + m.K - pa) % m.K == 1 else pb
        szq = m.szat[q]
        return (szq != 0 and szq != L) or (szq == 0 and L < 11)
    if r == 4:
        fv = [V for V in Xs if s.fl[V] != 0]
        fe2 = [t for t in range(L) if s.fl[Xs[t]] != 0 and s.fl[Xs[(t + 1) % L]] != 0 and
               ((fposC(Xs[t]) + m.K - fposC(Xs[(t + 1) % L])) % m.K == 1 or
                (fposC(Xs[(t + 1) % L]) + m.K - fposC(Xs[t])) % m.K == 1)]
        if len(fv) != 2 or len(fe2) != 1:
            return True
        t = fe2[0]
        return not (Xs[t] in fv and Xs[(t + 1) % L] in fv)
    if r == 5:
        fi = d[0]
        cyF = [pfind(s.par, x) for x in m.faces[fi]]
        com = [V for V in Xs if V in cyF]
        if len(com) == 1 or len(com) >= 3:
            return True
        if len(com) == 2:
            e = X.ordP(com[0], com[1])
            incyc = any(X.ordP(Xs[t], Xs[(t + 1) % L]) == e for t in range(L))
            return (fi + 1) not in tagsE(com[0], com[1]) or not incyc
        return False
    return False


def chkLC(m, pre, k, s, c):
    if c[0] == 'node':
        if not k < len(m.order):
            return False
        opts = optsOf(m, pre, s, k)
        if len(opts) != len(c[1]):
            return False
        p = m.order[k]
        for o, kid in zip(opts, c[1]):
            if o is None:
                if kid[0] == 'fm' and kid[1] == 0:
                    u, v = kid[2]
                    ok = u in m.faces[p[0]] and v in m.faces[p[1]] and pfind(s.par, u) == pfind(s.par, v)
                else:
                    s2 = PS(s.par, s.msk, s.fl, s.relN | {p}, s.relE, s.ch)
                    ok = chkLC(m, pre, k + 1, s2, kid)
            else:
                s1 = chordPre(m, s, p, o)
                if kid[0] == 'fm':
                    ok = chordFail(m, s1, p, o, kid[1], kid[2])
                else:
                    ok = chkLC(m, pre, k + 1, umerge(umerge(s1, o[0][0], o[1][0]), o[0][1], o[1][1]), kid)
            if not ok:
                return False
        return True
    if c[0] == 'pr':
        if not m.wit or not X.inU7(len(m.wit)):
            return False
        cl = [pfind(s.par, x) for x in m.wit]
        mg = [pfind(s.par, x) for x in pre['cand'][k]]
        return X.nodup(cl) and len([q for q in cl if q in mg]) < 2
    if c[0] == 't7':
        cyc, ed = c[1], c[2]
        n = len(cyc)
        R = [pfind(s.par, x) for x in cyc]
        return k >= len(m.order) and X.inU7(n) and len(ed) == n and X.nodup(R) and \
            all(edgeWP(m, s, R[q], R[(q + 1) % n], ed[q][0], ed[q][1]) for q in range(n))
    if c[0] == 't3':
        v, ws, ed = c[1], c[2], c[3]
        R = [pfind(s.par, x) for x in [v] + ws]
        return k >= len(m.order) and len(ws) == 4 and len(ed) == 4 and X.nodup(R) and \
            all(edgeWP(m, s, R[0], R[q + 1], ed[q][0], ed[q][1]) for q in range(4))
    if c[0] == 't6':
        return k >= len(m.order) and t6Ok(m, s, c[1], c[2], c[3])
    return False


def to_ps(m, pre):
    st = pre['st']
    relN = set(k for k, v in st.rel if v is None)
    relE = dict((k, v) for k, v in st.rel if v is not None)
    return PS(list(st.rep), list(st.fm), list(st.fl), relN, relE, [])


def count(c):
    if c[0] == 'node':
        return 1 + sum(count(k) for k in c[1])
    return 1


def kinds(c, acc):
    acc[c[0] + (str(c[1]) if c[0] in ('fm', 't6') else '')] += 1
    if c[0] == 'node':
        for k in c[1]:
            kinds(k, acc)


# ------------------------------------------------------------------ Lean text
def lst(xs):
    return '[%s]' % ', '.join(str(x) for x in xs)


def prs(ps):
    return '[%s]' % ', '.join('(%d, %d)' % (a, b) for a, b in ps)


def lc_text(c):
    if c[0] == 'node':
        return 'LC.node [%s]' % ', '.join(lc_text(k) for k in c[1])
    if c[0] == 'fm':
        return 'LC.fm %d %s' % (c[1], lst(c[2]))
    if c[0] == 't7':
        return 'LC.t7 %s %s' % (lst(c[1]), prs(c[2]))
    if c[0] == 't3':
        return 'LC.t3 %d %s %s' % (c[1], lst(c[2]), prs(c[3]))
    if c[0] == 't6':
        return 'LC.t6 %d %s %s' % (c[1], lst(c[2]), lst(c[3]))
    return 'LC.pr'


def model_text(idx, d):
    fcp = [0 if p is None else p + 1 for p in d['fpos_face']]
    return '''def lcM_%03d : LModel where
  nl := %d
  faces := [%s]
  fpos := %s
  allow := %s
  fedges := %s
  forced := %s
  cna := %s
  order := %s
  fcp := %s
  forcedCh := %s
  wit := %s
  szat := %s
  hints := []
  K := 17
''' % (idx, d['nl'], ', '.join(lst(f) for f in d['faces']), prs(d['fpos']), prs(d['allow']), prs(d['fedges']),
       prs(d['forced']), prs(d['cna']), prs(d['order']), lst(fcp), prs(d['forced_chords']), lst(d['witness']),
       lst(d['szat']))


def main():
    models = json.load(open(os.path.join(WD, 'models.json')))
    if sys.argv[1:2] == ['export']:
        name = sys.argv[2]
        idxs = [int(x) for x in sys.argv[3].split(',')]
        certs = json.load(open(os.path.join(WD, 'certs.json')))
        os.makedirs(LEAN, exist_ok=True)
        tot = sum(certs[str(i)]['cnodes'] for i in idxs)
        text = '''/-
Erdős Problem 64 for cubic planar graphs: L9 certificate replay of S17B local models %s (agent R3P, generated by
`R3P/scripts/l9_cert.py`; certificate nodes %d).
-/
module

public import Erdos64.Planar.L9.LcCert

@[expose] public section

namespace Erdos64.Planar.L9

''' % (lst(idxs), tot)
        for i in idxs:
            text += model_text(i, models[i]) + '\n'
            text += 'def lcC_%03d : LC := %s\n\n' % (i, lc_text(tuple_of(certs[str(i)]['cert'])))
            text += 'theorem lcC_%03d_ok : lcRefuted lcM_%03d lcC_%03d = true := by decide +kernel\n\n' % (i, i, i)
        text += 'end Erdos64.Planar.L9\n\nend\n'
        open(os.path.join(LEAN, name + '.lean'), 'w').write(text)
        print(name, len(idxs), 'models', tot, 'certificate nodes')
        return
    out = {}
    agg = collections.Counter()
    for idx, d in enumerate(models):
        m = X.M(d)
        pre, why = X.lmPrep(m)
        assert pre is not None, (idx, why)
        cert = gen(m, pre, pre['st'], 0)
        assert cert is not None, idx
        ok = chkLC(m, pre, 0, to_ps(m, pre), cert)
        assert ok, ('checker rejects', idx)
        kc = collections.Counter()
        kinds(cert, kc)
        out[str(idx)] = {'cert': cert, 'cnodes': count(cert), 'snodes': d['stats']['nodes'], 'kinds': dict(kc)}
        agg.update(kc)
        agg['cnodes'] += count(cert)
        agg['snodes'] += d['stats']['nodes']
    json.dump(out, open(os.path.join(WD, 'certs.json'), 'w'))
    print(json.dumps(dict(agg)))
    rows = sorted((v['snodes'], int(k), v['cnodes']) for k, v in out.items())
    for r in rows[::10] + rows[-3:]:
        print('model %d: search nodes %d, certificate nodes %d' % (r[1], r[0], r[2]))


def tuple_of(c):
    if isinstance(c, list) and c and isinstance(c[0], str):
        if c[0] == 'node':
            return ('node', [tuple_of(k) for k in c[1]])
        return tuple(c)
    return c


if __name__ == '__main__':
    main()


def lcf4(m, c):
    """The Lean `lcF4` (12-11): every leaf ('t6', 4, vs, d) names an f-label of the model in vs."""
    fl = set(a for a, p in m.fpos)
    st = [c]
    while st:
        x = st.pop()
        if x[0] == 'node':
            st.extend(x[1])
        elif x[0] == 't6' and x[1] == 4:
            if not any(v in fl for v in x[2]):
                return False
    return True
