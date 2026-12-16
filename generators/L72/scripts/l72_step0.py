"""L72 Step 0 (a), (b): per-type I-72 check at faces of length n >= 72 (COMPUTED).

(a) Lean-cheap bounds per oriented type (72): tab (S1315), tab2 (S14, OT4-C), tab72 (tab14-style at n >= 72:
    own amounts read from the rows and from the end faces X0, Xk; 3-rows by the Lean table T3 at p = n >= 72;
    5-rows by dirB2; links by lnkB), maximised jointly with the R10 end weights w(X) = 1/6 if X = 10 (Exc10).
    The end faces X0 (before the path) and Xk (after the path) range over the sizes allowed by n-independent
    local facts only (no face of length in U7; sums of adjacent faces; vertex sums at cluster vertices whose three
    faces are two cluster faces and X; item23_three). Exclusion level L1 adds the attribution facts that need the
    pairs (kc, k'): X != 3 at an end (endX_ne3), X != 5 at an end whose row is not 5 (face35_attr), W1 (X != 6
    next to an end 3-row), W2 (X != 9 next to an end 3-row followed by a 6-row).
(b) check72 without the group-B restriction: every end where a 10-face is locally admissible, with
    M = min(listed Table 5.4 u, R10D chf_engine maximum with that 10-flank) (flank10_table.json, read only).
Writes wd/l72_step0.json and prints a compact table.
"""
import sys, json, itertools
from fractions import Fraction as F
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10D")
from types_parse import oriented_types
from local_struct import build

OUT = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/L72/wd/l72_step0.json"
U7 = {4, 8, 16, 32, 64, 128}
BIGN = 1000  # the receiver f, n >= 72 (only the class ">= 11" of the rule tables matters)
XS = [s for s in range(3, 141) if s not in U7]
# Table 5.4 listed values per key (s3_tab14.py list; key 17 = 22/3 is the VARIANT17 candidate, hkip_spec has 20/3)
T54 = [None, F(3, 2), F(8, 3), 1, F(8, 3), F(10, 3), 4, F(11, 3), 4, 5, F(16, 3), 2, F(8, 3), F(11, 3), F(29, 6),
       F(25, 6), F(16, 3), F(22, 3), F(13, 3), F(8, 3), F(23, 6), F(8, 3), 2, F(8, 3), 4, F(7, 6), 2, F(11, 3),
       F(19, 6), F(13, 3), F(23, 6), F(11, 2), F(17, 3), 3, F(25, 6), F(20, 3), F(5, 3)]
T54 = [None] + [F(x) for x in T54[1:]]


def arr(x, y, z, p, q, r):
    return any(p(u) and q(v) and r(w) for u, v, w in itertools.permutations((x, y, z)))


ge = lambda k: (lambda t: t >= k)
eq = lambda k: (lambda t: t == k)


def T3max(p, q, r):
    """Lean T3 (Three3.lean) at receiver p, max over v4 <= 5/6 (v4_le) and the Rule 5(b) flag."""
    if arr(p, q, r, ge(11), ge(11), ge(11)) or arr(p, q, r, eq(10), eq(10), ge(10)):
        return F(1, 3)
    if arr(p, q, r, eq(10), ge(11), ge(11)):
        return F(1, 5) if p == 10 else (F(2, 5) if p >= 11 else F(0))
    if arr(p, q, r, eq(9), ge(11), ge(11)):
        return F(1, 2) if p >= 11 else F(0)
    if arr(p, q, r, eq(5), ge(10), ge(10)):
        return F(5, 6) if p >= 10 else F(0)
    if arr(p, q, r, eq(5), eq(9), ge(11)):
        return max(F(0) if p == 9 else (F(1) if p >= 11 else F(0)), F(1, 6) if p == 9 else (F(5, 6) if p >= 11 else F(0)))
    if arr(p, q, r, eq(6), eq(9), ge(11)):
        return F(1, 6) if p == 9 else (F(5, 6) if p >= 11 else F(0))
    if arr(p, q, r, eq(6), ge(10), ge(10)):
        return F(1, 2) if p >= 10 else F(0)
    if arr(p, q, r, eq(6), eq(6), ge(10)):
        return F(4, 3) if p >= 10 else F(0)
    if arr(p, q, r, eq(6), eq(6), eq(9)):
        return F(2, 3) if p == 9 else F(0)
    return F(0)


def ownmax(a, b, c):
    """Lean ownVal (Rules.lean), max over the Rule 14(b) flag."""
    def P12(a, b, c):
        return (a == 3 and b >= 9 and c >= 9) or (b == 3 and c >= 9 and a >= 9) or (c == 3 and a >= 9 and b >= 9)

    def P13(a, b, c):
        return ((a == 3 and ((b == 6 and c >= 9) or (c == 6 and b >= 9))) or
                (b == 3 and ((c == 6 and a >= 9) or (a == 6 and c >= 9))) or
                (c == 3 and ((a == 6 and b >= 9) or (b == 6 and a >= 9))))

    def P14(a, b, c):
        return ((a == 3 and ((b == 5 and c >= 9) or (c == 5 and b >= 9))) or
                (b == 3 and ((c == 5 and a >= 9) or (a == 5 and c >= 9))) or
                (c == 3 and ((a == 5 and b >= 9) or (b == 5 and a >= 9))))
    if P12(a, b, c):
        return F(1, 2) if a >= 9 else F(0)
    if P13(a, b, c):
        return F(1, 3) if a == 6 else (F(2, 3) if a >= 9 else F(0))
    if P14(a, b, c):
        return max(F(2, 3) if a >= 9 else (F(1, 3) if a == 5 else F(0)), F(1) if a >= 9 else F(0))
    return F(1, 3)


def spokefree(t, i):
    """Lean spokeFreeB (S1315Spoke.lean); same as s3_tab14.spokefree."""
    fs, P = t['faces'], t['path']
    for m, Fm in enumerate(fs):
        if any(v in Fm for v in P) or len(Fm) not in (3, 5):
            continue
        for x in Fm:
            if not any(h != m and x in fs[h] and P[i] not in fs[h] for h in range(len(fs))):
                return False
    return True


def ot4(t, k):
    """Lean ot4ChkB (S14OT4.lean); same as s3_tab14.ot4."""
    fs, P = t['faces'], t['path']
    pk, pk1 = P[k], P[k + 1]
    for r, Fr in enumerate(fs):
        if len(Fr) == 5 and pk in Fr and pk1 in Fr:
            if not [x for x in Fr if x not in (pk, pk1) and sum(1 for m, G in enumerate(fs) if m != r and x in G) <= 1]:
                return False
    return True


def no_len_through(t, v, s):
    return all(not (v in Fm) or len(Fm) != s for Fm in t['faces'])


def end_constraints(t, L, X):
    """Local n-independent constraints on the size of the outside face X ('X0' or 'Xk'): returns a predicate."""
    faces = t['faces']
    adjc = [m for m, lst in L['nbrs'].items() if X in lst]  # cluster faces adjacent to X
    vtx = []  # vertex triples (two cluster faces + X)
    for v, fs in L['vfaces'].items():
        if X in fs and 'G' not in fs:
            cl = [x for x in fs if isinstance(x, int)]
            if len(cl) == 2:
                vtx.append((len(faces[cl[0]]), len(faces[cl[1]])))
    six_with3 = [m for m in adjc if len(faces[m]) == 6 and any(isinstance(y, int) and len(faces[y]) == 3
                                                                for y in L['nbrs'][m])]
    n3adj = len([m for m in adjc if len(faces[m]) == 3])

    def ok(x):
        if x in U7 or x < 3:
            return False
        for m in adjc:
            s = len(faces[m])
            if (x + s - 2) in U7:
                return False
        for (a, b) in vtx:
            if (x + a + b - 6) in U7:
                return False
        if x == 3 and six_with3:
            return False  # item23_three: the cluster 6-face would touch two 3-faces
        if x == 6 and n3adj >= 2:
            return False  # item23_three
        return True
    return ok, dict(adj=[len(faces[m]) for m in adjc], vtx=vtx, six_with3=bool(six_with3))


def joint_constraint(t, L):
    """If X0 and Xk are adjacent (two outside segments), their sum and the vertex sum at the boundary vertex."""
    if L['nseg'] != 2:
        return lambda a, b: True, None
    bv = L['boundary_vertices'][0]
    cl = [x for x in L['vfaces'][bv] if isinstance(x, int)]
    assert len(cl) == 1
    s = len(t['faces'][cl[0]])
    return (lambda a, b: (a + b - 2) not in U7 and (a + b + s - 6) not in U7), s


def analyse(t):
    L = build(t)
    P, R = t['path'], t['rowSizes']
    m = len(P)
    key = int(t['key'][2:4])
    mir = t['key'].endswith('m')
    res = dict(key=key, mirror=mir, name=t['name'], p=m, rows=R)
    res['row10'] = 10 in R
    res['rows_le9'] = all(r <= 9 for r in R)
    lnk = [F(0) if spokefree(t, i) else F(1) for i in range(m)]
    o4 = [ot4(t, k) for k in range(m - 1)]
    dirB = [F(2, 3) if R[k] == 5 else F(0) for k in range(m - 1)]
    dirB2 = [(F(1, 3) if o4[k] else F(2, 3)) if R[k] == 5 else F(0) for k in range(m - 1)]
    has3 = 3 in R
    res['lnkB'] = [str(x) for x in lnk]
    res['tab'] = str(m * F(1, 3) + sum(lnk) + sum(dirB)) if not has3 else None
    res['tab2'] = str(m * F(1, 3) + sum(lnk) + sum(dirB2)) if not has3 else None
    res['end3'] = [R[0] == 3, R[-1] == 3]
    res['int3'] = [k for k in range(m - 1) if R[k] == 3 and 0 < k < m - 2]
    ok0, info0 = end_constraints(t, L, 'X0')
    okk, infok = end_constraints(t, L, 'Xk')
    jok, js = joint_constraint(t, L)
    res['X0info'], res['Xkinfo'], res['joint'] = info0, infok, js
    res['ten0'] = ok0(10)
    res['tenk'] = okk(10)

    def nb(j, X0, Xk):
        return X0 if j < 0 else (Xk if j >= m - 1 else R[j])

    def bound(X0, Xk):
        own = [ownmax(BIGN, nb(i - 1, X0, Xk), nb(i, X0, Xk)) for i in range(m)]
        dr = []
        for k in range(m - 1):
            if R[k] == 3:
                dr.append(T3max(BIGN, nb(k - 1, X0, Xk), nb(k + 1, X0, Xk)))
            else:
                dr.append(dirB2[k])
        return sum(own) + sum(lnk) + sum(dr), own, dr

    def attr_ok(X, end, level):
        if level == 0:
            return True
        er = R[0] if end == 0 else R[-1]
        nr = (R[1] if m >= 3 else None) if end == 0 else (R[-2] if m >= 3 else None)
        pv = P[0] if end == 0 else P[-1]
        if X == 3 and no_len_through(t, pv, 3):
            return False  # endX_ne3
        if X == 5 and no_len_through(t, pv, 5):
            return False  # face35_attr + noLenB 5
        if er == 3 and X == 6 and no_len_through(t, pv, 6):
            return False  # W1
        if er == 3 and nr == 6 and X == 9 and no_len_through(t, pv, 9):
            return False  # W2
        return True

    target = F(17, 18) * m
    for level in (0, 1):
        best, arg = None, None
        for X0 in XS:
            if not ok0(X0) or not attr_ok(X0, 0, level):
                continue
            for Xk in XS:
                if not okk(Xk) or not attr_ok(Xk, 1, level) or not jok(X0, Xk):
                    continue
                b, own, dr = bound(X0, Xk)
                w = (F(1, 6) if X0 == 10 else 0) + (F(1, 6) if Xk == 10 else 0)
                v = b + w
                if best is None or v > best:
                    best, arg = v, (X0, Xk, [str(x) for x in own], [str(x) for x in dr], str(w))
        res['L%d' % level] = str(best)
        res['L%d_arg' % level] = arg
        res['L%d_slack' % level] = str(target - best)
    # the same without weights (chf bound alone) at level 1
    best = None
    for X0 in XS:
        if not ok0(X0) or not attr_ok(X0, 0, 1):
            continue
        for Xk in XS:
            if not okk(Xk) or not attr_ok(Xk, 1, 1) or not jok(X0, Xk):
                continue
            b = bound(X0, Xk)[0]
            best = b if best is None or b > best else best
    res['chf_L1'] = str(best)
    e = int(res['ten0']) + int(res['tenk'])
    res['e'] = e
    res['target'] = str(target - F(e, 6))
    res['t54'] = str(T54[key])
    return res


def part_b(rows):
    """check72 without the group-B restriction (flank10_table.json from R10D, read only)."""
    ft = json.load(open('/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10D/flank10_table.json'))
    out = []
    for r in ft:
        key = int(r['key'][2:4])
        mir = r['key'].endswith('m')
        if r['chf'] is None:
            continue
        v = 2 if r['end'] == 2 else 1
        eng = F(r['chf'])
        M = min(eng, T54[key])
        slack = F(17, 18) * r['p'] - M - F(v, 6)
        out.append(dict(key=key, mirror=mir, end={0: 'p0', 1: 'pk', 2: 'both'}[r['end']], v=v, engine=str(eng),
                        t54=str(T54[key]), M=str(M), slack=str(slack), ok=slack >= 0, arg=r['arg']))
    return out


if __name__ == '__main__':
    rows = [analyse(t) for t in oriented_types()]
    pb = part_b(rows)
    json.dump(dict(a=rows, b=pb), open(OUT, 'w'), indent=1)
    print('H1 rows of length 10:', [r['key'] for r in rows if r['row10']], ' rows > 9:',
          [r['key'] for r in rows if not r['rows_le9']])
    print('key m  p rows            e  target   tab    tab2   L0(max+w)  L1(max+w)  slackL1  chfL1  t54   ten0/k  args L1')
    for r in rows:
        print('%2d %s %d %-15s %d %-7s %-6s %-6s %-10s %-10s %-7s %-6s %-5s %s/%s %s' % (
            r['key'], 'm' if r['mirror'] else ' ', r['p'], r['rows'], r['e'], r['target'], r['tab'], r['tab2'],
            r['L0'], r['L1'], r['L1_slack'], r['chf_L1'], r['t54'], int(r['ten0']), int(r['tenk']),
            r['L1_arg'][:2]))
    print()
    print('(b) failures (min(listed u, engine) + v/6 > 17/18 p):')
    for x in pb:
        if not x['ok']:
            print('  ', x)
    print('(b) number of (type, end) rows checked:', len(pb), ' failures:', sum(1 for x in pb if not x['ok']))
