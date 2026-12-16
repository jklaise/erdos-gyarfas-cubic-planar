"""L9 pilot (12-08): a line-by-line Python mirror of L9/LmCheck.lean (to find port bugs without the queue).
Usage: l9_mirror.py [idx ...]   (default: all models of wd/l9/models.json); prints the verdict and node count."""
import sys, os, json

WD = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/wd/l9'


def dedup(l):
    r = []
    for x in reversed(l):
        if x not in r:
            r.insert(0, x)
    return r


def nodup(l):
    return len(set(l)) == len(l)


def ordP(a, b):
    return (a, b) if a <= b else (b, a)


def inU7(n):
    return n in (4, 8, 16, 32, 64, 128)


def insideC(K, a, b, x):
    return 0 < (x + K - a) % K < (b + K - a) % K


def consecC(cyc, a, b):
    n = len(cyc)
    return any((cyc[k] == a and cyc[(k + 1) % n] == b) or (cyc[k] == b and cyc[(k + 1) % n] == a) for k in range(n))


def edgesOf(cyc):
    n = len(cyc)
    return [ordP(cyc[k], cyc[(k + 1) % n]) for k in range(n)]


class M:
    def __init__(self, d):
        self.nl = d['nl']
        self.faces = d['faces']
        self.fpos = [tuple(x) for x in d['fpos']]
        self.allow = dict((a, b) for a, b in d['allow'])
        self.fedges = [tuple(x) for x in d['fedges']]
        self.forced = [tuple(x) for x in d['forced']]
        self.cna = [tuple(x) for x in d['cna']]
        self.order = [tuple(x) for x in d['order']]
        self.fcp = [0 if p is None else p + 1 for p in d['fpos_face']]
        self.forcedCh = [tuple(x) for x in d['forced_chords']]
        self.wit = d['witness']
        self.szat = d['szat']
        self.hints = d['hints']
        self.K = 17
        self.fposd = dict(self.fpos)

    def labMask(self, x):
        return sum(1 << i for i, f in enumerate(self.faces) if x in f)

    def fLabAt(self, q):
        for a, p in self.fpos:
            if p == q:
                return a
        return None


NODES = [0]


class LS:
    def __init__(self, rep, fm, fl, rel, ch):
        self.rep, self.fm, self.fl, self.rel, self.ch = rep, fm, fl, rel, ch

    def copy(self, **kw):
        d = dict(rep=self.rep, fm=self.fm, fl=self.fl, rel=self.rel, ch=self.ch)
        d.update(kw)
        return LS(**d)


def initLS(m):
    return LS(list(range(m.nl)), [m.labMask(x) for x in range(m.nl)],
              [x + 1 if x in m.fposd else 0 for x in range(m.nl)], [], [])


def gR(st, x):
    return st.rep[x] if x < len(st.rep) else x


def relOf(st, i, j):
    for k, v in st.rel:
        if k == (i, j):
            return ('some', v)
    return None


def classesOf(m, st, i):
    return [gR(st, x) for x in m.faces[i]]


def commonC(m, st, i, j):
    a = classesOf(m, st, i)
    return [x for x in dedup(classesOf(m, st, j)) if x in a]


def faceNbrs(m, rep, ra, i):
    cy = m.faces[i]
    n = len(cy)
    acc = []
    for k in range(n):
        if rep[cy[k]] == ra:
            acc = [(rep[cy[(k + n - 1) % n]], i + 1), (rep[cy[(k + 1) % n]], i + 1)] + acc
    return acc


def t2At(prs):
    return all(len(dedup([q[1] for q in prs if q[0] == p[0]])) <= 2 for p in prs)


def popc(n, w):
    return sum(1 for i in range(w) if n >> i & 1)


def lmMerge(m, st, a, b):
    ra, rb = gR(st, a), gR(st, b)
    if ra == rb:
        return st
    ma, mb = st.fm[ra], st.fm[rb]
    if ma & mb:
        return None
    fa, fb = st.fl[ra], st.fl[rb]
    if fa and fb:
        return None
    nm = ma | mb
    nfl = fa if fa else fb
    if nfl and (nm & m.allow.get(nfl - 1, 0)) != nm:
        return None
    if popc(nm, len(m.faces)) + (1 if nfl else 0) > 3:
        return None
    rep2 = [ra if r == rb else r for r in st.rep]
    fm2 = list(st.fm)
    fm2[ra] = nm
    fl2 = list(st.fl)
    fl2[ra] = nfl
    st2 = st.copy(rep=rep2, fm=fm2, fl=fl2)
    fl = [i for i in range(len(m.faces)) if nm >> i & 1]
    prs = []
    for i in fl:
        prs += faceNbrs(m, rep2, ra, i)
    prsF = []
    if nfl:
        p0 = m.fposd[nfl - 1]
        for q in ((p0 + 1) % m.K, (p0 + m.K - 1) % m.K):
            lq = m.fLabAt(q)
            if lq is not None:
                prsF.append((rep2[lq], 0))
    if not t2At(prs + prsF):
        return None
    for x in fl:
        for y in fl:
            if x < y:
                r = relOf(st2, x, y)
                if r is None:
                    continue
                if r[1] is None:
                    return None
                e = r[1]
                if not (rep2[e[0]] == ra or rep2[e[1]] == ra):
                    return None
    return st2


def tagEdges(m, st):
    out = []
    for i in range(len(m.faces)):
        out += [(e, i + 1) for e in edgesOf(classesOf(m, st, i))]
    out += [(ordP(gR(st, a), gR(st, b)), 0) for a, b in m.fedges]
    return out


def tagsOf(te, e):
    return dedup([t[1] for t in te if t[0] == e])


def lmPrep(m):
    st = initLS(m)
    for a, b in m.forced:
        st = lmMerge(m, st, a, b)
        if st is None:
            return None, 'forced'
    nf = len(m.faces)
    unc = []
    for i in range(nf):
        for j in range(i + 1, nf):
            com = commonC(m, st, i, j)
            if len(com) == 2:
                c0, c1 = com
                if consecC(classesOf(m, st, i), c0, c1) and consecC(classesOf(m, st, j), c0, c1):
                    st = st.copy(rel=[((i, j), (c0, c1))] + st.rel)
                else:
                    return None, 'nonedge2'
            elif len(com) != 0:
                return None, 'common %d' % len(com)
            elif (i, j) in m.cna:
                st = st.copy(rel=[((i, j), None)] + st.rel)
            else:
                unc.append((i, j))
    te = tagEdges(m, st)
    edgeOK = all(len([u for u in te if u[0] == t[0]]) <= 2 for t in te)
    fset = [ordP(gR(st, a), gR(st, b)) for a, b in m.fedges]
    allfe = []
    for i in range(nf):
        allfe += edgesOf(classesOf(m, st, i))
    free = []
    for i in range(nf):
        cy = m.faces[i]
        n = len(cy)
        fr = []
        for k in range(n):
            ab = (cy[k], cy[(k + 1) % n])
            e = ordP(gR(st, ab[0]), gR(st, ab[1]))
            if allfe.count(e) == 1 and e not in fset:
                fr.append(ab)
        free.append(fr)
    ordOK = all(p in unc for p in m.order) and all(p in m.order for p in unc) and len(m.order) == len(unc) and \
        all(p in unc for p in m.forcedCh)
    wl = len(m.wit)
    witOK = (wl == 0) or all(any(t[0] == ordP(gR(st, m.wit[k]), gR(st, m.wit[(k + 1) % wl])) for t in te)
                             for k in range(wl))
    cand = []
    for k in range(len(m.order) + 1):
        c = []
        for p in m.order[k:]:
            for ab in free[p[0]] + free[p[1]]:
                c += [ab[0], ab[1]]
        cand.append(c)
    if edgeOK and ordOK and witOK:
        return dict(st=st, unc=unc, free=free, cand=cand), None
    return None, 'edgeOK %s ordOK %s witOK %s' % (edgeOK, ordOK, witOK)


def t6Bad(m, st, te, nbrN, vfN, fcls):
    es = dedup([t[0] for t in te])
    free = [e for e in es if len(tagsOf(te, e)) == 1]
    if not free:
        return False
    nfr = len(free)

    def atv(v):
        return [k for k in range(nfr) if free[k][0] == v or free[k][1] == v]
    verts = dedup([x for e in free for x in e])
    linked = [v for v in verts if nbrN(v) == 3 and vfN(v) == 2 and len(atv(v)) == 2]
    comp = list(range(nfr))
    for v in linked:
        ks = atv(v)
        a, b = comp[ks[0]], comp[ks[1]]
        if a != b:
            comp = [a if x == b else x for x in comp]
    ids = dedup(comp)
    fd = dict(fcls)
    for cid in ids:
        ces = [free[k] for k in range(nfr) if comp[k] == cid]
        if len(ces) < 2:
            continue
        tg = [tagsOf(te, e)[0] for e in ces]
        if not nodup(tg):
            return True
        cv = dedup([x for e in ces for x in e])
        closed = all(v in linked for v in cv) and len(cv) == len(ces)
        if not closed:
            continue
        L = len(ces)
        if inU7(L) or L < 3:
            return True
        fe = [e for e in ces if 0 in tagsOf(te, e)]
        if fe:
            e = fe[0]
            pa, pb = fd.get(e[0]), fd.get(e[1])
            if pa is not None and pb is not None:
                q = pa if (pb + m.K - pa) % m.K == 1 else pb
                szq = m.szat[q]
                if (szq != 0 and szq != L) or (szq == 0 and L < 11):
                    return True
        fv = [v for v in cv if v in fd]
        if fv:
            fe2 = [e for e in ces if e[0] in fd and e[1] in fd and
                   ((fd[e[0]] + m.K - fd[e[1]]) % m.K == 1 or (fd[e[1]] + m.K - fd[e[0]]) % m.K == 1)]
            if len(fv) != 2 or len(fe2) != 1 or not (fe2[0][0] in fv and fe2[0][1] in fv):
                return True
        for fi in range(len(m.faces)):
            cy = classesOf(m, st, fi)
            com = [v for v in cv if v in cy]
            if len(com) == 1 or len(com) >= 3:
                return True
            if len(com) == 2:
                e = ordP(com[0], com[1])
                if (fi + 1) not in tagsOf(te, e) or e not in ces:
                    return True
    return False


def lmLeafBad(m, st):
    te = tagEdges(m, st)
    es = dedup([t[0] for t in te])

    def nbrs(v):
        return dedup([e[1] if e[0] == v else e[0] for e in es if e[0] == v or e[1] == v])
    vs = dedup([x for e in es for x in e])
    if any(len(nbrs(v)) > 3 for v in vs):
        return 'T3'
    fcls = [(gR(st, a), p) for a, p in m.fpos]

    def vfN(v):
        return len(dedup([t[1] for t in te if (t[0][0] == v or t[0][1] == v) and t[1] != 0])) + \
            (1 if any(p[0] == v for p in fcls) else 0)
    if t6Bad(m, st, te, lambda v: len(nbrs(v)), vfN, fcls):
        return 'T6'
    for h in [m.wit] + m.hints:
        cl = [gR(st, x) for x in h]
        n = len(cl)
        if n > 0 and inU7(n) and n <= 32 and nodup(cl) and \
                all(ordP(cl[k], cl[(k + 1) % n]) in es for k in range(n)):
            return 'T7'
    return None


def chordsOf(pre, i, j):
    out = []
    for a in pre['free'][i]:
        for b in pre['free'][j]:
            out += [(a, b), (a, (b[1], b[0]))]
    return out


def l11Blocked(m, st, i, j):
    pi, pj = m.fcp[i], m.fcp[j]
    if pi == 0 or pj == 0:
        return False
    return any(nodup([pi, pj, c, d]) and insideC(m.K, pi - 1, pj - 1, c - 1) != insideC(m.K, pi - 1, pj - 1, d - 1)
               for c, d in st.ch)


def witPrune(m, pre, st, k):
    if not m.wit:
        return False
    cl = [gR(st, x) for x in m.wit]
    mg = [gR(st, x) for x in pre['cand'][k]]
    return nodup(cl) and len([c for c in cl if c in mg]) < 2


SURV = [None]


def lmDfs(m, pre, fuel, k, st):
    NODES[0] += 1
    if fuel == 0:
        return False
    if witPrune(m, pre, st, k):
        return True
    if k >= len(m.order):
        r = lmLeafBad(m, st)
        if r is None:
            SURV[0] = st
            return False
        return True
    p = m.order[k]
    i, j = p
    pi, pj = m.fcp[i], m.fcp[j]
    ch2 = st.ch if (pi == 0 or pj == 0) else [(pi, pj)] + st.ch
    if p in m.forcedCh:
        noneOK = True
    elif not commonC(m, st, i, j):
        noneOK = lmDfs(m, pre, fuel - 1, k + 1, st.copy(rel=[(p, None)] + st.rel))
    else:
        noneOK = True
    if not noneOK:
        return False
    if l11Blocked(m, st, i, j):
        return True
    for ab in chordsOf(pre, i, j):
        st1 = st.copy(rel=[(p, ab[0])] + st.rel, ch=ch2)
        st2 = lmMerge(m, st1, ab[0][0], ab[1][0])
        if st2 is None:
            continue
        st3 = lmMerge(m, st2, ab[0][1], ab[1][1])
        if st3 is None:
            continue
        ra, rb = gR(st3, ab[0][0]), gR(st3, ab[0][1])
        if all(c == ra or c == rb for c in commonC(m, st3, i, j)):
            if not lmDfs(m, pre, fuel - 1, k + 1, st3):
                return False
    return True


def lmRefuted(m):
    pre, why = lmPrep(m)
    if pre is None:
        return False, why
    return lmDfs(m, pre, len(m.order) + 2, 0, pre['st']), None


def main():
    models = json.load(open(os.path.join(WD, 'models.json')))
    idxs = [int(x) for x in sys.argv[1:]] or list(range(len(models)))
    bad = []
    for i in idxs:
        NODES[0] = 0
        SURV[0] = None
        r, why = lmRefuted(M(models[i]))
        if not r:
            bad.append(i)
        print(i, models[i]['kind'], 'refuted' if r else 'NOT refuted', why or '', 'nodes', NODES[0], 'py', models[i]['stats']['nodes'])
    print('bad', bad)


if __name__ == '__main__':
    main()
