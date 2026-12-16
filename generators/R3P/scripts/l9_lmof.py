"""R3P STEP C (12-10): Python mirror of the Lean model builder `lmOf` (lean/Erdos64/Planar/L9/LmModel.lean) and a
comparison with S17B's Model (fullproof/lean/S17B/s17b_lm.py, read only, imported) on S17B's own arrangements.

The Lean types come from H3I's generator (gen_typedata.build + label_map on the frozen type file), so the vertex
numbers are the Lean `Fin n` numbers. S17B's internal positions equal R10F's `Arr` positions (both lay out slot 0
from position 0, chains forward or backward, gaps after each slot).

Comparison per (arrangement, window): face list (same order: cluster faces of the window slots, then gap faces of
W in order), each face cycle up to rotation and reversal after the label map (S17B 'v<p>' -> f p, 'c<ci>:<v>' ->
c ci lab(v), 's<p>' -> sp p, 'g<p>:<k>' -> g p (free-1-k)), the CNA pairs, the forced pairs (as label pairs).
Usage: l9_lmof.py NPOINTS NARR NWIN SEED
"""
import sys, os, random, importlib.util, itertools
S17B = '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S17B'
sys.path.insert(0, S17B)
import s17b_common as C   # noqa: E402
import s17b_arr as R      # noqa: E402
import s17b_lm as LM      # noqa: E402
import s17b_kill as KL    # noqa: E402

K = 17
spec = importlib.util.spec_from_file_location('gtd', '/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/H3I/gen_typedata.py')
gtd = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gtd)
FROZEN = gtd.load_frozen()
BYKEY = {s['key']: s for s in FROZEN.SPECS}
TYPES, LABMAP = {}, {}
for key in range(1, 37):
    s = BYKEY[key] if key != 17 else FROZEN.VARIANT17
    d = gtd.build(s, s['text'], s['faces'], s['P'], s['Q'], s['chain'], s['tops'], s['csizes'])
    TYPES[key] = dict(n=d['n'], faces=d['faces'], path=d['path'], outer=d['outer'], rows=d['rows'])
    LABMAP[key] = gtd.label_map(s['P'], [(nm, sz, vs) for nm, sz, vs in s['faces']], s['Q'])

CODE = {'S3a': 0, 'S3b': 1, 'S3c': 2, 'S35a': 3, 'S35b': 4, 'S5': 5, 'S35C': 6, 'S353': 7, 'S636': 8,
        'S6365': 9, 'S3563': 10, 'S63653': 11, 'S36': 12, 'S53935': 13, 'T66566': 14}
CHAIN = {0: [3], 1: [3], 2: [3], 3: [3, 5], 4: [3, 5], 6: [3, 5], 5: [5], 7: [3, 5, 3], 8: [6, 3, 6],
         9: [6, 3, 6, 5], 10: [3, 5, 6, 3], 11: [6, 3, 6, 5, 3], 12: [3, 6], 13: [5, 3, 9, 3, 5], 18: [5, 3, 9, 3, 5],
         19: [5, 3, 9, 3, 5], 14: [6, 5, 6], 15: [3, 6, 5], 16: [3, 6, 6, 3], 17: [3, 9, 3, 5], 20: [6, 3, 6, 6, 3],
         21: [6, 6, 5, 3], 22: [6, 6]}
KEYOFCODE = {0: 1, 1: 1, 2: 1, 3: 2, 4: 2, 5: 3, 6: 21, 7: 4, 8: 5, 9: 6, 10: 8, 11: 10, 12: 11, 13: 16, 14: 26,
             15: 12, 16: 7, 17: 15, 18: 31, 19: 32, 20: 9, 21: 24, 22: 25}
U7 = {4, 8, 16, 32, 64, 128}


# ---------------------------------------------------------------- Lean helpers
def mirror(T):
    return dict(n=T['n'], faces=[list(reversed(F)) for F in T['faces']], path=T['path'][::-1],
                outer=T['outer'][::-1], rows=T['rows'][::-1])


def tdxKeyT(k, m):
    i = k - 1 if k >= 1 else 0
    T = TYPES[i + 1] if i < 36 else TYPES[1]
    return mirror(T) if m else T


def getD(l, i, d):
    return l[i] if 0 <= i < len(l) else d


def tnbrs(T, v):
    out = []
    for F in T['faces']:
        n = len(F)
        for k in range(n):
            a, b = F[k], F[(k + 1) % n]
            if a == v:
                out.append(b)
            elif b == v:
                out.append(a)
    return set(out)


def takeArc(T, vs):
    out = []
    for v in vs:
        out.append(v)
        if len(tnbrs(T, v)) != 3:
            break
    return out


def arcR(T):
    o = T['outer']
    return [] if not o else [o[0]] + takeArc(T, o[1:])


def arcL(T):
    o = T['outer'][::-1]
    return [] if not o else [o[0]] + takeArc(T, o[1:])


def pairAt(T, m, i, x, y):
    if m >= len(T['faces']):
        return False
    F = T['faces'][m]
    return i < len(F) and F[i] == x and F[(i + 1) % len(F)] == y


def findPair(T, m, x, y):
    F = T['faces'][m] if m < len(T['faces']) else []
    for i in range(len(F)):
        if pairAt(T, m, i, x, y):
            return i
    return None


def findTri(T, x, w, u):
    for m, F in enumerate(T['faces']):
        n = len(F)
        for k in range(n):
            if F[k] == x and F[(k + 1) % n] == w and F[(k + 2) % n] == u:
                return (m, k)
    return None


def posIn(l, v):
    for i, x in enumerate(l):
        if x == v:
            return i
    return None


def dedupL(l):
    out, seen = [], set()
    for x in l:
        if x not in seen:
            seen.add(x)
            out.append(x)
    return out


# ---------------------------------------------------------------- the arrangement (R10F Arr)
class Arr:
    def __init__(self, cls, ori, gl, word):
        self.cls, self.ori, self.gl, self.word = cls, ori, gl, word
        self.st = []
        p = 0
        for c, g in zip(cls, gl):
            self.st.append(p)
            p += len(CHAIN.get(c, [])) + g
        tw = {}
        p = 0
        for c, o, g in zip(cls, ori, gl):
            ch = CHAIN.get(c, [])
            L = len(ch)
            for j, s in enumerate(ch):
                tw[p + j if o else p + L - 1 - j] = s
            p += L + g
        self.tw = tw

    def getW(self, p):
        return (self.word >> (4 * p)) & 15

    def isGap(self, p):
        return self.tw.get(p, 1) == 1

    def slotT(self, s):
        return tdxKeyT(KEYOFCODE.get(getD(self.cls, s, 99), 0), not getD(self.ori, s, True))

    def slotL(self, s):
        return len(CHAIN.get(getD(self.cls, s, 99), []))

    def startOf(self, s):
        return self.st[s] if s < len(self.st) else sum(len(CHAIN.get(c, [])) + g for c, g in zip(self.cls, self.gl))

    def endAt(self, p):
        for s in range(len(self.cls)):
            if (self.startOf(s) + self.slotL(s)) % K == p:
                return s
        return None

    def startAt(self, q):
        for s in range(len(self.cls)):
            if self.startOf(s) % K == q:
                return s
        return None

    def labOf(self, s, v):
        i = posIn(self.slotT(s)['path'], v)
        return ('f', (self.startOf(s) + i) % K) if i is not None else ('c', s, v)


def leftSide(a, p):
    if a.isGap((p + 16) % K):
        return [('sp', p)]
    s = a.endAt(p)
    return None if s is None else [a.labOf(s, v) for v in arcR(a.slotT(s))[1:]]


def rightSide(a, p):
    if a.isGap((p + 1) % K):
        return [('sp', (p + 1) % K)]
    s = a.startAt((p + 1) % K)
    return None if s is None else [a.labOf(s, v) for v in arcL(a.slotT(s))[1:]]


def gapCyc(a, p):
    l, r = leftSide(a, p), rightSide(a, p)
    if l is None or r is None:
        return None
    n = a.getW(p)
    if 2 + len(l) + len(r) > n:
        return None
    return [('f', (p + 1) % K), ('f', p)] + l + [('g', p, k) for k in range(n - 2 - len(l) - len(r))] + r[::-1]


def wBase(W):
    return W[0] if W else 0


def relP(W, p):
    return (p + 17 - wBase(W)) % 17


def cinOf(a, W):
    l = [s for s in range(len(a.cls)) if any(((a.startOf(s) + k) % K) in W for k in range(a.slotL(s)))]
    return sorted(l, key=lambda s: (a.startOf(s) + 17 - wBase(W)) % 17)


def gapIn(a, p):
    return a.isGap(p) and a.getW(p) != 0 and gapCyc(a, p) is not None


def descs(a, W):
    return [('cl', s, m) for s in cinOf(a, W) for m in range(len(a.slotT(s)['faces']))] + \
        [('gp', p) for p in W if gapIn(a, p)]


def fdCyc(a, d):
    if d[0] == 'cl':
        T = a.slotT(d[1])
        return [a.labOf(d[1], v) for v in getD(T['faces'], d[2], [])]
    c = gapCyc(a, d[1])
    return c if c is not None else []


def fdPos(a, d):
    if d[0] == 'cl':
        k = posIn(a.slotT(d[1])['rows'], d[2])
        return None if k is None else (a.startOf(d[1]) + k) % K
    return d[1]


def k3Rule(a, x, y):
    if len(fdCyc(a, x)) != 3:
        return False
    q, q2 = fdPos(a, x), fdPos(a, y)
    if q is None:
        return False
    if q2 is None:
        return True
    return (q2 + 17 - q) % 17 not in (1, 16)


def k3tEdge(T, m, x, y):
    for m2 in range(len(T['faces'])):
        if m2 != m and findPair(T, m2, y, x) is not None:
            return m2 + 3
    A = arcL(T)
    if any(getD(A, j, 0) == x and getD(A, j + 1, 0) == y for j in range(len(A) - 1)):
        return 1
    B = arcR(T)
    if any(getD(B, j + 1, 0) == x and getD(B, j, 0) == y for j in range(len(B) - 1)):
        return 2
    return None


def k3tData(T, m):
    F = getD(T['faces'], m, [])
    if len(F) == 3 and m not in T['rows']:
        es = [k3tEdge(T, m, F[k], F[(k + 1) % 3]) for k in range(3)]
        return None if any(e is None for e in es) else es
    return None


def k3tRule(a, x, y):
    if x[0] != 'cl':
        return False
    s, m = x[1], x[2]
    es = k3tData(a.slotT(s), m)
    if es is None:
        return False
    for e in es:
        if e >= 3 and y == ('cl', s, e - 3):
            return False
        if e == 1 and fdPos(a, y) == (a.startOf(s) + 16) % K:
            return False
        if e == 2 and fdPos(a, y) == (a.startOf(s) + a.slotL(s)) % K:
            return False
    return True


def pairRule(a, x, y):
    return (len(fdCyc(a, x)) + len(fdCyc(a, y)) - 2) in U7


def sameRule(a, x, y):
    if x[0] == 'cl' and y[0] == 'cl' and x[1] == y[1]:
        cy = set(fdCyc(a, y))
        return not any(l in cy for l in fdCyc(a, x))
    return False


def cnaRule(a, x, y):
    return (k3Rule(a, x, y) or k3Rule(a, y, x) or k3tRule(a, x, y) or k3tRule(a, y, x) or pairRule(a, x, y)
            or sameRule(a, x, y))


def ceOK(T):
    A, B = arcL(T), arcR(T)
    return (len(A) >= 2 and len(B) >= 2 and A[-1] == B[-1] and findTri(T, A[-2], A[-1], B[-2]) is not None)


def forcedPairs(a, W, ds):
    out = []
    for s in cinOf(a, W):
        T = a.slotT(s)
        st = a.startOf(s)
        pA, pB = (st + 16) % K, (st + a.slotL(s)) % K
        if (ceOK(T) and ('gp', pA) in ds and ('gp', pB) in ds and not a.isGap(st % K) and a.startAt(st % K) == s
                and not a.isGap((pB + 16) % K) and a.endAt(pB) == s):
            cA, cB = gapCyc(a, pA), gapCyc(a, pB)
            if cA is not None and cB is not None:
                out.append((getD(cB, len(arcR(T)) + 1, ('f', 0)), getD(cA, len(cA) - len(arcL(T)), ('f', 0))))
    return out


def lmOf(a, W, guide=None):
    ds = descs(a, W)
    fl = [fdCyc(a, d) for d in ds]
    names = dedupL([x for cy in fl for x in cy])
    idx = {x: i for i, x in enumerate(names)}
    faces = [[idx[x] for x in cy] for cy in fl]
    fp = [(i, relP(W, x[1])) for i, x in enumerate(names) if x[0] == 'f']
    fcp = [(relP(W, fdPos(a, d)) + 1) if fdPos(a, d) is not None else 0 for d in ds]
    allow = []
    for i, p in fp:
        mask = 0
        for j, q in enumerate(fcp):
            if q != 0 and (p == q - 1 or p == q % 17):
                mask |= 1 << j
        allow.append((i, mask))
    fedges = []
    for i, p in fp:
        for j, q in fp:
            if q == (p + 1) % 17:
                fedges.append((i, j))
                break
    fz = [(idx.get(x, 0), idx.get(y, 0)) for x, y in forcedPairs(a, W, ds)]

    def rep(x):
        r = x
        for e in fz:
            if r == e[1]:
                r = e[0]
        return r
    cna = []
    for i in range(len(ds)):
        ci = set(rep(x) for x in faces[i])
        for j in range(i + 1, len(ds)):
            cj = set(rep(x) for x in faces[j])
            if not (ci & cj) and cnaRule(a, ds[i], ds[j]):
                cna.append((i, j))
    g = guide or dict(order=[], forcedCh=[], wit=[], hints=[])
    return dict(nl=len(names), faces=faces, fpos=fp, allow=allow, fedges=fedges, forced=fz, cna=cna,
                order=g['order'], fcp=fcp, forcedCh=g['forcedCh'], wit=g['wit'],
                szat=[a.getW((q + wBase(W)) % 17) if (any(t[1] == q for t in fp) and any(t[1] == (q + 1) % 17 for t in fp))
                      else 0 for q in range(17)], hints=g['hints'], K=17, names=names, descs=ds)


# ---------------------------------------------------------------- comparison with S17B
def arr_of_s17b(cells, clusters, sz):
    cls = [CODE[cl['cls']] for cl in clusters]
    ori = [cl['o'] == 1 for cl in clusters]
    gl = []
    for ci, cl in enumerate(clusters):
        nxt = clusters[ci + 1]['start'] if ci + 1 < len(clusters) else K
        gl.append(nxt - cl['start'] - cl['L'])
    word = 0
    for p in range(K):
        v = 0 if sz[p] == 'B' else sz[p]
        word |= v << (4 * p)
    return Arr(cls, ori, gl, word)


def canon_cycle(cy):
    n = len(cy)
    best = None
    for seq in (cy, cy[::-1]):
        for r in range(n):
            t = tuple(seq[r:] + seq[:r])
            if best is None or t < best:
                best = t
    return best


def map_label(nm, A, freeof):
    if nm[0] == 'v':
        return ('f', int(nm[1:]))
    if nm[0] == 's':
        return ('sp', int(nm[1:]))
    if nm[0] == 'g':
        p, k = nm[1:].split(':')
        p, k = int(p), int(k)
        return ('g', p, freeof[p] - 1 - k)
    ci, v = nm[1:].split(':')
    ci = int(ci)
    key = C.CLASS_KEY[A.clusters[ci]['cls']]
    return ('c', ci, LABMAP[key][v])


def compare(A, W):
    """Return (ok, message)."""
    M = LM.Model(A, W)
    S = LM.Search(M, cap=10)
    okp = S.prepare()
    a = arr_of_s17b(A.cells, A.clusters, A.sz)
    W2 = sorted(set(p % K for p in W))
    mine = lmOf(a, W2)
    if len(M.faces) != len(mine['descs']):
        return False, 'face count %d vs %d' % (len(M.faces), len(mine['descs']))
    freeof = {}
    for f in M.faces:
        if f['kind'] == 'gap':
            freeof[f['pos']] = sum(1 for x in f['cyc'] if M.names[x][0] == 'g')
    for i, f in enumerate(M.faces):
        cyS = [map_label(M.names[x], A, freeof) for x in f['cyc']]
        cyL = [mine['names'][x] for x in mine['faces'][i]]
        if canon_cycle(cyS) != canon_cycle(cyL):
            return False, 'face %d %s: %s vs %s' % (i, f['id'], cyS, cyL)
    if okp:
        cnaS = set(k for k, r in S.rel.items() if r == 'non')
        cnaL = set(mine['cna'])
        if cnaS != cnaL:
            return False, 'cna differ: S17B-only %s, Lean-only %s' % (sorted(cnaS - cnaL)[:5], sorted(cnaL - cnaS)[:5])
    fS = set(frozenset((map_label(M.names[x], A, freeof), map_label(M.names[y], A, freeof))) for x, y in M.forced)
    fL = set(frozenset((mine['names'][x], mine['names'][y])) for x, y in mine['forced'])
    if fS != fL:
        return False, 'forced differ %s vs %s' % (fS, fL)
    return True, 'ok' if okp else 'ok (base_bad: %s)' % S.base_bad


def main():
    npts, narr, nwin, seed = (int(x) for x in sys.argv[1:5])
    rnd = random.Random(seed)
    pts = R.load_points()
    idxs = list(range(len(pts)))
    rnd.shuffle(idxs)
    # points with a top cluster first (K3t, common ends)
    idxs.sort(key=lambda i: 0 if any(C.CLASS_KEY[c] in (21, 26, 4, 1) for c in pts[i]) else 1)
    tot = bad = 0
    msgs = []
    for i in idxs[:npts]:
        arrs, _ = R.enumerate_point(pts[i], keep=True)
        keys = sorted(arrs)
        rnd.shuffle(keys)
        for s in keys[:narr]:
            cells, clusters, sz, rot = arrs[s]
            A = KL.Arr(cells, clusters, sz)
            for _ in range(nwin):
                st = rnd.randrange(K)
                ln = rnd.randrange(2, 9)
                W = [(st + j) % K for j in range(ln)]
                ok, msg = compare(A, W)
                tot += 1
                if not ok:
                    bad += 1
                    if len(msgs) < 12:
                        msgs.append((i, s, W, msg))
    print('compared', tot, 'models; differing', bad)
    for m in msgs:
        print(m)


if __name__ == '__main__':
    main()


# ---------------------------------------------------------------- lmOK (mirror of LmModel.lmOK)
def rowOK(T):
    if len(T['rows']) + 1 != len(T['path']):
        return False
    for k in range(len(T['rows'])):
        m = T['rows'][k]
        if m >= len(T['faces']) or findPair(T, m, T['path'][k + 1], T['path'][k]) is None:
            return False
    return True


def innerNbr(T, u, w, w2):
    for x in tnbrs(T, w):
        if x != u and x != w2:
            return x
    return None


def arcOKR(T):
    A, P = arcR(T), T['path']
    if len(A) < 2 or len(P) < 2 or any(v >= T['n'] for v in A) or A[0] != P[-1] or P[-2] >= T['n']:
        return False
    if findTri(T, A[1], A[0], P[-2]) is None:
        return False
    for j in range(len(A) - 2):
        x = innerNbr(T, A[j], A[j + 1], A[j + 2])
        if x is None or x >= T['n'] or findTri(T, x, A[j + 1], A[j]) is None or findTri(T, A[j + 2], A[j + 1], x) is None:
            return False
    return True


def arcOKL(T):
    A, P = arcL(T), T['path']
    if len(A) < 2 or len(P) < 2 or any(v >= T['n'] for v in A) or A[0] != P[0] or P[1] >= T['n']:
        return False
    if findTri(T, P[1], A[0], A[1]) is None:
        return False
    for j in range(len(A) - 2):
        x = innerNbr(T, A[j], A[j + 1], A[j + 2])
        if x is None or x >= T['n'] or findTri(T, A[j], A[j + 1], x) is None or findTri(T, x, A[j + 1], A[j + 2]) is None:
            return False
    return True


def lmOK(a, W):
    if not all(p < 17 for p in W) or len(set(W)) != len(W):
        return False, 'W'
    for s in range(len(a.cls)):
        T = a.slotT(s)
        if not (getD(a.cls, s, 99) < 23 and len(T['path']) == a.slotL(s) + 1 and rowOK(T) and arcOKR(T) and arcOKL(T)):
            return False, 'slot %d' % s
    ts = [s for s in cinOf(a, W) if any(m not in a.slotT(s)['rows'] for m in range(len(a.slotT(s)['faces'])))]
    if len(ts) > 1:
        return False, 'tops'
    for s in ts:
        T = a.slotT(s)
        for m in range(len(T['faces'])):
            for m2 in range(len(T['faces'])):
                if m != m2 and m not in T['rows'] and m2 not in T['rows'] and set(T['faces'][m2]) <= set(T['faces'][m]):
                    return False, 'top sets'
    ds = descs(a, W)
    if len(set(ds)) != len(ds):
        return False, 'nodup'
    pos = [fdPos(a, d) for d in ds if fdPos(a, d) is not None]
    if len(set(pos)) != len(pos):
        return False, 'pos'
    if any(len(fdCyc(a, d)) >= 129 for d in ds):
        return False, 'len'
    if any(a.getW(p) not in (6, 7, 9, 10) for p in W if gapIn(a, p)):
        return False, 'gap known'
    for p in range(17):
        if a.isGap(p) and a.getW(p) in (6, 7, 9, 10, 0):
            continue
        ok = False
        for s in range(len(a.cls)):
            T = a.slotT(s)
            for k in range(a.slotL(s)):
                if (a.startOf(s) + k) % 17 == p and k < len(T['rows']) and a.getW(p) == len(T['faces'][T['rows'][k]]):
                    ok = True
        if not ok:
            return False, 'size %d' % p
    return True, 'ok'
