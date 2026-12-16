"""S3L emitter. For one (6,12) run (orientation, K, a) it walks the closure tree as sweep12.collect10 does
and writes the XCert tree of Lean TreeX.lean as text. Leaves: Cert m2/t3/l13, XCert t1, sub (SUB leaf at
complete survivors), and (phase 2) h231, h232, h234 at partial nodes and h22 at complete survivors.
Usage: python3 -I emit_xcert.py ORIENT K A [phase]   (phase 1 = SUB/T1/Cert kinds only)."""
import collections, json, math, sys
SURVEY = '/private/tmp/claude-501/-Users-janis-klaise-git-collatz/39a370fc-91a0-42cb-9c28-f0b2dc2d6cbf/scratchpad/s3t/survey'
sys.path.insert(0, SURVEY)
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import sweep12 as s12
g = s12.g
T = s12.T
TARGETS = {2, 6, 14, 30, 62, 126}


def mkP(k1, k2, oo, K, a):
    t1o = g.mirror(T[k1]) if oo[0] == 'm' else T[k1]
    t2o = g.mirror(T[k2]) if oo[1] == 'm' else T[k2]
    return g.LPair(t1o, t2o, K, a)


def lean_ct(k, oo_char):
    base = 'hk%02d' % k
    return '(%s).mirror' % base if oo_char == 'm' else base


def labs(P, st, i):
    return g.lab_face(P, st, i)


def face_done(P, st, i):
    return all(x is not None for x in labs(P, st, i))


def edge_at_py(P, st, i, p):
    l = labs(P, st, i)
    n = len(l)
    a, b = l[p], l[(p + 1) % n]
    if a is None or b is None:
        return None
    return (a, b)


def label_edges_py(P, st, i):
    n = len(P.faces[i][1])
    out = []
    for p in range(n):
        e = edge_at_py(P, st, i, p)
        if e is not None:
            out.append(e)
    return out


def has_edge_py(P, st, x, y, j):
    """Lean edgeHas P st x y j q for some q: some position of face j carries the pair {x, y}."""
    n = len(P.faces[j][1])
    for q in range(n):
        e = edge_at_py(P, st, j, q)
        if e is not None and ((e[0] == x and e[1] == y) or (e[0] == y and e[1] == x)):
            return True
    return False


def not_sub_py(P, st, i, j):
    """Lean notSub P st i j: some label edge of face i is not a label edge of face j."""
    for (x, y) in label_edges_py(P, st, i):
        if not has_edge_py(P, st, x, y, j):
            return True
    return False


def fedge_pos(P, st, i):
    """Lean fEdgeAt values of face i: f-label k -> first position p."""
    l = labs(P, st, i)
    n = len(l)
    out = {}
    for p in range(n):
        x, y = l[p], l[(p + 1) % n]
        if x is None or y is None:
            continue
        if x < P.L and y == (x + 1) % P.L:
            out.setdefault(x, p)
        elif y < P.L and x == (y + 1) % P.L:
            out.setdefault(y, p)
    return out


def sub_witness(P, st):
    """SUB leaf, smaller side 2 (Lean subChk). Returns (cov, i0) or None."""
    nf = len(P.faces)
    side1 = [i for i in range(nf) if P.faces[i][0] == 1]
    side2 = [i for i in range(nf) if P.faces[i][0] == 2]
    if any(not face_done(P, st, j) for j in side2):
        return None
    fp = {i: fedge_pos(P, st, i) for i in range(nf)}
    cov = []
    for j in side2:
        found = None
        for i in side1:
            common = sorted(set(fp[i]) & set(fp[j]))
            if common:
                k = common[0]
                found = (j, i, fp[i][k], fp[j][k])
                break
        if found is None:
            return None
        cov.append(found)
    for i0 in side1:
        if all(not_sub_py(P, st, i0, j) for j in side2):
            return cov, i0
    return None


def t22_witness(P, st, cap=200000):
    """HK 2.2 (1) (Lean h22 check): an ordered list of distinct faces, each new face sharing a label edge
    with exactly one earlier face, with sum of lengths 2(n) + 2^m where n + 1 = length, m in 2..7."""
    nf = len(P.faces)
    if any(not face_done(P, st, i) for i in range(nf)):
        pass
    cand = {}
    for i in range(nf):
        if not face_done(P, st, i):
            continue
        l = labs(P, st, i)
        n = len(l)
        es = frozenset(frozenset((l[p], l[(p + 1) % n])) for p in range(n))
        if es not in cand:
            cand[es] = i
    if not cand:
        return None
    keys = list(cand)
    idxs = [cand[k] for k in keys]
    W = [len(P.faces[i][1]) - 2 for i in idxs]
    adj = [set() for _ in keys]
    for a_ in range(len(keys)):
        for b_ in range(a_ + 1, len(keys)):
            if keys[a_] & keys[b_]:
                adj[a_].add(b_)
                adj[b_].add(a_)
    maxw = max(TARGETS)
    frontier = [(v,) for v in range(len(keys)) if W[v] <= maxw]
    seen = set(frozenset(t) for t in frontier)
    count = 0
    while frontier:
        nxt = []
        for S in frontier:
            Sset = set(S)
            wS = sum(W[v] for v in S)
            if wS in TARGETS:
                m = int(round(math.log2(wS + 2)))
                return m, [idxs[v] for v in S]
            for u in range(len(keys)):
                if u in Sset or wS + W[u] > maxw:
                    continue
                if len(adj[u] & Sset) != 1:
                    continue
                S2 = S + (u,)
                fs = frozenset(S2)
                if fs in seen:
                    continue
                seen.add(fs)
                nxt.append(S2)
                count += 1
                if count > cap:
                    return None
        frontier = nxt
    return None


def find_t23(P, st, n):
    """HK 2.3 (1) (n = 3) and (2) (n = 5): distinct faces i, j of length n sharing a label edge.
    Returns (i, j, p, q): edge at p of i and edge at q of j carry the same label pair."""
    nf = len(P.faces)
    E = []
    for i in range(nf):
        d = {}
        for p in range(len(P.faces[i][1])):
            e = edge_at_py(P, st, i, p)
            if e is not None and e[0] != e[1]:
                d.setdefault(frozenset(e), p)
        E.append(d)
    for i in range(nf):
        if len(P.faces[i][1]) != n:
            continue
        for j in range(i + 1, nf):
            if len(P.faces[j][1]) != n or not g.distinct(P, i, j):
                continue
            common = sorted(sorted(e) for e in (set(E[i]) & set(E[j])))
            if common:
                e = frozenset(common[0])
                return (i, j, E[i][e], E[j][e])
    return None


def find_t234(P, st):
    """HK 2.3 (4) (Lean h234 check): a label x and faces of lengths 3, 5, 6 carrying x at positions."""
    nf = len(P.faces)
    labsl = [labs(P, st, i) for i in range(nf)]
    verts = sorted(set(l for lab in labsl for l in lab if l is not None))
    for x in verts:
        pick = {}
        for i in range(nf):
            n = len(P.faces[i][1])
            if n in (3, 5, 6) and n not in pick and x in labsl[i]:
                pick[n] = (i, labsl[i].index(x))
        if all(k in pick for k in (3, 5, 6)):
            return (x, pick[3][0], pick[3][1], pick[5][0], pick[5][1], pick[6][0], pick[6][1])
    return None


def find_t233(P, st):
    """HK 2.3 (3) (Lean h233): a 6-face f with two distinct 3-faces g, h that share label edges with f.
    Returns (f, g, h, p, q, p2, s): the edge at p of f and at q of g, and the edge at p2 of f and at s of h."""
    nf = len(P.faces)
    E = []
    for i in range(nf):
        d = {}
        for p in range(len(P.faces[i][1])):
            e = edge_at_py(P, st, i, p)
            if e is not None and e[0] != e[1]:
                d.setdefault(frozenset(e), p)
        E.append(d)
    for f in range(nf):
        if len(P.faces[f][1]) != 6:
            continue
        adj3 = [h for h in range(nf) if len(P.faces[h][1]) == 3 and set(E[f]) & set(E[h])]
        for x_i, a_ in enumerate(adj3):
            for b_ in adj3[x_i + 1:]:
                if not g.distinct(P, a_, b_):
                    continue
                ea = sorted(set(E[f]) & set(E[a_]), key=lambda z: sorted(z))[0]
                eb = sorted(set(E[f]) & set(E[b_]), key=lambda z: sorted(z))[0]
                return (f, a_, b_, E[f][ea], E[a_][ea], E[f][eb], E[b_][eb])
    return None


def sub1_witness(P, st):
    """SUB leaf, smaller side 1 (Lean subChk1). Returns (cov, i0) or None."""
    nf = len(P.faces)
    side1 = [i for i in range(nf) if P.faces[i][0] == 1]
    side2 = [i for i in range(nf) if P.faces[i][0] == 2]
    if any(not face_done(P, st, j) for j in side1):
        return None
    fp = {i: fedge_pos(P, st, i) for i in range(nf)}
    cov = []
    for j in side1:
        found = None
        for i in side2:
            common = sorted(set(fp[i]) & set(fp[j]))
            if common:
                k = common[0]
                found = (j, i, fp[i][k], fp[j][k])
                break
        if found is None:
            return None
        cov.append(found)
    for i0 in side2:
        if all(not_sub_py(P, st, i0, j) for j in side1):
            return cov, i0
    return None


def partial_leaf(P, st2, phase):
    w = g.find_m2(P, st2)
    if w is not None:
        return ('leaf', 'Cert.m2 ' + ' '.join(str(x) for x in w))
    w = g.find_t3(P, st2)
    if w is not None:
        return ('leaf', 'Cert.t3 ' + ' '.join(str(x) for x in w))
    w = g.find_l13(P, st2)
    if w is not None:
        return ('leaf', 'Cert.l13 ' + ' '.join(str(x) for x in w))
    if phase >= 2:
        w = find_t23(P, st2, 3)
        if w is not None:
            return ('h231', 'XCert.h231 %d %d %d %d' % w)
        w = find_t23(P, st2, 5)
        if w is not None:
            return ('h232', 'XCert.h232 %d %d %d %d' % w)
        w = find_t233(P, st2)
        if w is not None:
            return ('h233', 'XCert.h233 %d %d %d %d %d %d %d' % w)
        w = find_t234(P, st2)
        if w is not None:
            return ('h234', 'XCert.h234 ' + ' '.join(str(x) for x in w))
    w = s12.t1_witness(P, st2)
    if w is not None:
        cyc = w['cyc']
        edges = w['edges']
        return ('t1', 'XCert.t1 { cyc := [%s], edges := [%s] }' % (
            ', '.join(str(x) for x in cyc), ', '.join('(%d, %d)' % (e[0], e[1]) for e in edges)))
    return None


PREF = ['sub']


def survivor_leaf(P, st2, phase):
    order = ['sub', 'sub1', 'h22'] if PREF[0] == 'sub' else ['h22', 'sub', 'sub1']
    for kind in order:
        if kind == 'sub1':
            w = sub1_witness(P, st2)
            if w is not None:
                cov, i0 = w
                return ('sub1', 'XCert.sub1 [%s] %d' % (', '.join('(%d, %d, %d, %d)' % t for t in cov), i0))
        if kind == 'sub':
            w = sub_witness(P, st2)
            if w is not None:
                cov, i0 = w
                return ('sub', 'XCert.sub [%s] %d' % (', '.join('(%d, %d, %d, %d)' % t for t in cov), i0))
        elif phase >= 2:
            w = t22_witness(P, st2)
            if w is not None:
                m, idx = w
                return ('h22', 'XCert.h22 %d [%s]' % (m, ', '.join(str(i) for i in idx)))
    return None


def emit(P, st, depth, phase, stats):
    s, v = P.order[depth]
    kids = []
    for lab in g.cands(P, st, s, depth):
        st2 = [((s, v), lab)] + st
        leaf = partial_leaf(P, st2, phase)
        if leaf is not None:
            stats[leaf[0]] += 1
            kids.append(('XCert.leaf (%s)' % leaf[1]) if leaf[0] == 'leaf' else leaf[1])
            continue
        if depth + 1 == len(P.order):
            surv = survivor_leaf(P, st2, phase)
            if surv is None:
                raise RuntimeError('unclosed survivor at depth %d' % depth)
            stats[surv[0]] += 1
            kids.append(surv[1])
            continue
        stats['nodes'] += 1
        kids.append(emit(P, st2, depth + 1, phase, stats))
    return 'XCert.node [%s]' % ', '.join(kids)


def order_list_text(P):
    return '[%s]' % ', '.join('(%d, %d)' % sv for sv in P.order)


def main():
    oo, K, a = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    phase = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    if len(sys.argv) > 6 and sys.argv[6] == 'h22':
        PREF[0] = 'h22'
    k1, k2 = 6, 12
    P = mkP(k1, k2, oo, K, a)
    st0 = g.init_state(P)
    stats = collections.Counter()
    tree = emit(P, st0, 0, phase, stats)
    order = ', '.join('(%d, %d)' % sv for sv in P.order)
    tag = '%s_%d_%d' % (oo, K, a)
    out = []
    out.append('module')
    out.append('')
    out.append('public import Erdos64.Planar.HK.S3.HKItemsInst')
    out.append('')
    out.append('@[expose] public section')
    out.append('')
    out.append('namespace Erdos64.Planar.HK.S3.Tree')
    out.append('')
    out.append('open Erdos64.Planar.HK.S3 Erdos64.Planar.HK.S3.Tree')
    out.append('')
    out.append('set_option profiler true')
    out.append('set_option profiler.threshold 1')
    out.append('')
    out.append('def Q612_%s : Pair := pairOf %s %s %d %d [%s]' % (
        tag, lean_ct(k1, oo[0]), lean_ct(k2, oo[1]), K, a, order))
    out.append('')
    out.append('def Tr612_%s : XCert := %s' % (tag, tree))
    out.append('')
    out.append('theorem chk612_%s : chkTopX Q612_%s Tr612_%s = true := by decide +kernel' % (tag, tag, tag))
    out.append('')
    out.append('#print axioms Erdos64.Planar.HK.S3.Tree.chk612_%s' % tag)
    out.append('')
    out.append('theorem final612_%s {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}' % tag)
    out.append('    [DecidableRel G.Adj] {H : HK.HKData G} {f : H.ρ.Face} (c1 c2 : Cluster H f)')
    out.append('    (hc1 : c1.T = %s) (hc2 : c2.T = %s) (hL : H.ρ.faceLen f = %d)' % (lean_ct(k1, oo[0]), lean_ct(k2, oo[1]), K))
    out.append('    (hd : c2.d₀ = H.ρ.fdart c1.d₀ %d) (hm1 : c1.T.path.length ≤ %d) (hm2 : c2.T.path.length ≤ %d)' % (a, K, K))
    out.append('    (hL128 : %d ≤ 128) (hPi1 : c1 ∈ PiF H f) (hPi2 : c2 ∈ PiF H f) : False := by' % K)
    out.append('  have h : chkTopX (pairOf c1.T c2.T %d %d %s) Tr612_%s = true := by' % (K, a, order_list_text(P), tag))
    out.append('    rw [hc1, hc2]')
    out.append('    exact chk612_%s' % tag)
    out.append('  exact chkTopX_sound_pi2 c1 c2 %d %d %s hL hd hm1 hm2 hL128 hPi1 hPi2 (hkItemsOf H) Tr612_%s h' % (K, a, order_list_text(P), tag))
    out.append('')
    out.append('#print axioms Erdos64.Planar.HK.S3.Tree.final612_%s' % tag)
    out.append('')
    out.append('end Erdos64.Planar.HK.S3.Tree')
    out.append('')
    dest = sys.argv[5] if len(sys.argv) > 5 else None
    text = '\n'.join(out)
    if dest:
        open(dest, 'w').write(text)
    else:
        sys.stdout.write(text)
    sys.stderr.write('STATS %s %s\n' % (tag, dict(stats)))


if __name__ == '__main__':
    main()
