"""BR10 Step 6 generator: the triple-exclusion data, with EXACTLY the semantics of the Lean checkers.

Input (read-only): the Lean class lists HK/S4/P27C/P27C_<k1>_<k2>_n<n>_cl.lean (RP27) and HK/S3/TypeData.lean.
* Patterns: patOf k1 k2 n e s (Lean Top/BR10TriBase.lean) for every class entry e and side s in {1, 2}; noCommonF.
* Witnesses: for every ordered pair (i, j) of listed patterns with the same center, a TriW (rule a / t3 / tr) that
  passes the Lean checker wChk (Top/BR10TriRef.lean); for different centers the check is 'center types differ'.
Output: Lean modules Top/BR10TriPats.lean (pattern list, witness table) and Top/BR10TriD_n<n>.lean (data checks per
size), with --write; otherwise only the report.
Usage: /usr/bin/python3 -I -B s6_tri_gen.py [--write] [--sizes 33-69]
"""
import itertools
import json
import os
import re
import sys

LEAN = '/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar'
TD = LEAN + '/HK/S3/TypeData.lean'
CLD = LEAN + '/HK/S4/P27C'
PAIRS = [(2, 5), (2, 8), (5, 5), (28, 30)]
SURV = {(2, 5), (2, 8), (5, 5), (28, 30)}
ALLSIZES = list(range(33, 57)) + list(range(65, 72))
# 12-08 03:10: chunk size per pair for the data checks (kernel memory of one decide is about linear in the entries:
# 28_30 about 11.6 MB, 5_5 about 6.6 MB, 2_x about 3.9 MB per entry; round x). A cell above its size is split.
CHUNK = {(2, 5): 100, (2, 8): 100, (5, 5): 64, (28, 30): 40}


def wfile(path, text):
    """Write only if the content changes; return True if written."""
    if os.path.exists(path) and open(path).read() == text:
        print('unchanged', path)
        return False
    open(path, 'w').write(text)
    print('WROTE', path)
    return True


def survU(a, b):
    return (min(a, b), max(a, b)) in SURV


def parse_types():
    td = open(TD).read()
    out = {}
    for m in re.finditer(r'def hk(\d\d) : ClusterType where(.*?)(?=\n/--|\ndef |\Z)', td, re.S):
        k = int(m.group(1))
        body = m.group(2)
        n = int(re.search(r'\bn := (\d+)', body).group(1))
        faces = json.loads(re.search(r'faces := (\[.*?\]\])', body, re.S).group(1).replace('\n', ' '))
        path = json.loads(re.search(r'path := (\[[^\]]*\])', body).group(1))
        out[k] = {'n': n, 'faces': faces, 'path': path}
    return out


TYP = parse_types()


def T(k, m):
    t = TYP[k]
    if m:
        return {'n': t['n'], 'faces': [f[::-1] for f in t['faces']], 'path': t['path'][::-1]}
    return t


def parse_cl(k1, k2, n):
    s = open('%s/P27C_%d_%d_n%d_cl.lean' % (CLD, k1, k2, n)).read()
    body = s[s.index(':= [') + 3:]
    body = body[:body.rindex(']') + 1]
    entries = []
    for m in re.finditer(r'\((\d+), (\d+), \[(.*?)\]\)', body, re.S):
        o, a = int(m.group(1)), int(m.group(2))
        st = [((int(x), int(y)), int(z)) for x, y, z in re.findall(r'\(\((\d+), (\d+)\), (\d+)\)', m.group(3))]
        entries.append((o, a, st))
    return entries


def lkp(st, key):
    for k, x in st:
        if k == key:
            return x
    return None


def labGe(n, o):
    return o is not None and n <= o


def labLt(n, o):
    return o is not None and o < n


def idsOf(n, n1, n2, s, t, st):
    out = []
    for v in range(n1):
        a = lkp(st, (s, v))
        for w in range(n2):
            if labGe(n, a) and a == lkp(st, (t, w)):
                out.append((v, w))
    return tuple(out)


def onfOf(n, m, s, st):
    return tuple(v for v in range(m) if labLt(n, lkp(st, (s, v))))


def patOf(k1, k2, n, e, s):
    o, a, st = e
    m1, m2 = (2 <= o), (o % 2 == 1)
    n1, n2 = T(k1, m1)['n'], T(k2, m2)['n']
    if s == 1:
        return (k1, m1, k2, m2, idsOf(n, n1, n2, 1, 2, st), onfOf(n, n1, 1, st), onfOf(n, n2, 2, st))
    return (k2, m2, k1, m1, idsOf(n, n2, n1, 2, 1, st), onfOf(n, n2, 2, st), onfOf(n, n1, 1, st))


def noCommonF(n, n1, n2, st):
    for v in range(n1):
        a = lkp(st, (1, v))
        for w in range(n2):
            if labLt(n, a) and a == lkp(st, (2, w)):
                return False
    return True


# ----- the checker semantics (mirror of Top/BR10TriRef.lean) -----

def K(p): return p[0]
def MC(p): return p[1]
def PK(p): return p[2]
def PM(p): return p[3]
def IDS(p): return p[4]
def CONF(p): return p[5]
def PONF(p): return p[6]


def cidOf(p, w):
    for v, ww in IDS(p):
        if ww == w:
            return v
    return None


def canon(p1, p2, r):
    s, x = r
    if s == 1:
        v = cidOf(p1, x)
        return (0, v) if v is not None else (1, x)
    if s == 2:
        v = cidOf(p2, x)
        return (0, v) if v is not None else (2, x)
    return (0, x)


def unsure(p1, p2, a, b):
    """Two partner-private ids that may be one vertex: different partners, both OFF f, survivor partner keys."""
    return survU(PK(p1), PK(p2)) and (
        (a[0] == 1 and b[0] == 2 and a[1] not in PONF(p1) and b[1] not in PONF(p2)) or
        (a[0] == 2 and b[0] == 1 and a[1] not in PONF(p2) and b[1] not in PONF(p1)))


def distC(p1, p2, a, b):
    return a != b and not unsure(p1, p2, a, b)


def tyOf(p1, p2, s):
    if s == 1:
        return T(PK(p1), PM(p1))
    if s == 2:
        return T(PK(p2), PM(p2))
    return T(K(p1), MC(p1))


def validR(p1, p2, r):
    return r[0] <= 2 and r[1] < tyOf(p1, p2, r[0])['n']


def faceOf(p1, p2, s, m):
    fs = tyOf(p1, p2, s)['faces']
    return fs[m] if m < len(fs) else []


def adjB(p1, p2, u, x):
    cu, cx = canon(p1, p2, u), canon(p1, p2, x)
    for s in range(3):
        for m in range(len(tyOf(p1, p2, s)['faces'])):
            F = faceOf(p1, p2, s, m)
            L = len(F)
            for t in range(L):
                a, b = canon(p1, p2, (s, F[t])), canon(p1, p2, (s, F[(t + 1) % L]))
                if (a == cu and b == cx) or (b == cu and a == cx):
                    return True
    return False


def edgesOf(p1, p2, s, m):
    F = faceOf(p1, p2, s, m)
    L = len(F)
    return [(canon(p1, p2, (s, F[t])), canon(p1, p2, (s, F[(t + 1) % L]))) for t in range(L)]


def shareB(p1, p2, A, B):
    for a1, a2 in edgesOf(p1, p2, *A):
        for b1, b2 in edgesOf(p1, p2, *B):
            if (a1 == b1 and a2 == b2) or (a1 == b2 and a2 == b1):
                return True
    return False


def noShareB(p1, p2, A, B):
    for a1, a2 in edgesOf(p1, p2, *A):
        for b1, b2 in edgesOf(p1, p2, *B):
            if not ((distC(p1, p2, a1, b1) or distC(p1, p2, a2, b2)) and
                    (distC(p1, p2, a1, b2) or distC(p1, p2, a2, b1))):
                return False
    return True


def fdistB(p1, p2, A, B):
    FA, FB = faceOf(p1, p2, *A), faceOf(p1, p2, *B)
    if len(FA) != len(FB):
        return True
    return any(all(distC(p1, p2, canon(p1, p2, (A[0], x)), canon(p1, p2, (B[0], y))) for y in FB) for x in FA)


def validF(p1, p2, A):
    return A[0] <= 2 and A[1] < len(tyOf(p1, p2, A[0])['faces'])


def keyIsP(k):
    return k in (1, 2, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35)


def chkA(p1, p2, w):
    v, w1, w2 = w
    return (not survU(PK(p1), PK(p2)) and (v, w1) in IDS(p1) and (v, w2) in IDS(p2) and v not in CONF(p1)
            and v < T(K(p1), MC(p1))['n'] and w1 < T(PK(p1), PM(p1))['n'] and w2 < T(PK(p2), PM(p2))['n']
            and keyIsP(PK(p1)) and keyIsP(PK(p2)))


def chkT3(p1, p2, w):
    u, xs = w[0], w[1:]
    if not (validR(p1, p2, u) and all(validR(p1, p2, x) for x in xs)):
        return False
    if not all(adjB(p1, p2, u, x) for x in xs):
        return False
    return all(distC(p1, p2, canon(p1, p2, a), canon(p1, p2, b)) for a, b in itertools.combinations(xs, 2))


def chkTr(p1, p2, w):
    A, q2, q3 = w[:4], w[4], w[5]
    if not all(validF(p1, p2, X) for X in A):
        return False
    if sum(len(faceOf(p1, p2, *X)) for X in A) != 22:
        return False
    if not shareB(p1, p2, A[1], A[0]):
        return False
    if not (q2 < 2 and shareB(p1, p2, A[2], A[q2]) and noShareB(p1, p2, A[2], A[1 - q2])):
        return False
    if not (q3 < 3 and shareB(p1, p2, A[3], A[q3]) and
            all(noShareB(p1, p2, A[3], A[j]) for j in range(3) if j != q3)):
        return False
    return all(fdistB(p1, p2, A[i], A[j]) for i, j in itertools.combinations(range(4), 2))


def find_witness(p1, p2):
    # rule A
    if not survU(PK(p1), PK(p2)):
        for v, w1 in IDS(p1):
            for vv, w2 in IDS(p2):
                if v == vv and chkA(p1, p2, (v, w1, w2)):
                    return ('a', (v, w1, w2))
    # rule T3: the canonical adjacency of the union
    adjC = {}
    for s in range(3):
        for m in range(len(tyOf(p1, p2, s)['faces'])):
            F = faceOf(p1, p2, s, m)
            L = len(F)
            for t in range(L):
                a, b = canon(p1, p2, (s, F[t])), canon(p1, p2, (s, F[(t + 1) % L]))
                adjC.setdefault(a, set()).add(b)
                adjC.setdefault(b, set()).add(a)
    rep = {}
    for s in range(3):
        for x in range(tyOf(p1, p2, s)['n']):
            rep.setdefault(canon(p1, p2, (s, x)), (s, x))
    for a in sorted(adjC):
        cands = [rep[b] for b in sorted(adjC[a]) if b != a]
        for comb in itertools.combinations(cands, 4):
            w = (rep[a],) + comb
            if chkT3(p1, p2, w):
                return ('t3', w)
    # rule tree4
    faces = [(s, m) for s in range(3) for m in range(len(tyOf(p1, p2, s)['faces']))]
    for S in itertools.permutations(faces, 4):
        if sum(len(faceOf(p1, p2, *X)) for X in S) != 22:
            continue
        for q2 in range(2):
            for q3 in range(3):
                w = tuple(S) + (q2, q3)
                if chkTr(p1, p2, w):
                    return ('tr', w)
    return None


def main(argv):
    write = '--write' in argv
    sizes = ALLSIZES
    if '--sizes' in argv:
        lo, hi = argv[argv.index('--sizes') + 1].split('-')
        sizes = [n for n in ALLSIZES if int(lo) <= n <= int(hi)]
    if write and sizes != ALLSIZES:
        sys.exit('--write needs all sizes (the pattern list is the census over all sizes)')
    pats = []
    seen = set()
    data = {}
    bad = 0
    for n in sizes:
        for k1, k2 in PAIRS:
            path = '%s/P27C_%d_%d_n%d_cl.lean' % (CLD, k1, k2, n)
            if not os.path.exists(path):
                print('MISSING', path)
                continue
            cl = parse_cl(k1, k2, n)
            data[(k1, k2, n)] = len(cl)
            for e in cl:
                o = e[0]
                if not noCommonF(n, T(k1, o >= 2)['n'], T(k2, o % 2 == 1)['n'], e[2]):
                    bad += 1
                for s in (1, 2):
                    p = patOf(k1, k2, n, e, s)
                    if p not in seen:
                        seen.add(p)
                        pats.append(p)
    pats.sort(key=lambda p: (p[0], p[1], p[2], p[3], p[4], p[5], p[6]))
    print('entries', sum(data.values()), 'pairs x sizes', len(data), 'noCommonF failures', bad, 'patterns', len(pats))
    # path check: ponf = partner path set, conf = center path set
    for p in pats:
        assert set(PONF(p)) <= set(T(PK(p), PM(p))['path']), p
        assert set(CONF(p)) <= set(T(K(p), MC(p))['path']), p
        assert keyIsP(PK(p)) and keyIsP(K(p)), p
    tab = {}
    kinds = {}
    for i, p1 in enumerate(pats):
        for j, p2 in enumerate(pats):
            if (K(p1), MC(p1)) != (K(p2), MC(p2)):
                assert T(K(p1), MC(p1))['faces'] != T(K(p2), MC(p2))['faces']
                continue
            w = find_witness(p1, p2)
            if w is None:
                print('NO WITNESS', i, j, p1, p2)
                return
            tab[(i, j)] = w
            kinds[w[0]] = kinds.get(w[0], 0) + 1
    print('ordered same-center pairs', len(tab), kinds)
    if write:
        write_lean(pats, tab, data, sizes)
    if '--top' in argv:
        write_top()


def lb(b):
    return 'true' if b else 'false'


def lpat(p):
    ids = '[%s]' % ', '.join('(%d, %d)' % vw for vw in IDS(p))
    return '(%d, %s, %d, %s, %s, [%s], [%s])' % (K(p), lb(MC(p)), PK(p), lb(PM(p)), ids,
                                                ', '.join(map(str, CONF(p))), ', '.join(map(str, PONF(p))))


def lref(r):
    return '(%d, %d)' % r


def lw(w):
    if w is None:
        return '.a 0 0 0'
    kind, d = w
    if kind == 'a':
        return '.a %d %d %d' % d
    if kind == 't3':
        return '.t3 %s' % ' '.join(lref(r) for r in d)
    A = d[:4]
    return '.tr %s %d %d' % (' '.join(lref(x) for x in A), d[4], d[5])


def write_lean(pats, tab, data, sizes):
    groups = []
    for i, p in enumerate(pats):
        cen = (K(p), MC(p))
        if not groups or groups[-1][0] != cen:
            groups.append((cen, []))
        groups[-1][1].append(i)
    G = len(groups)
    halves = [('A', list(range(0, G // 2))), ('B', list(range(G // 2, G)))]
    for tag, gl in halves:
        L = ["""/-
Erdős Problem 64 for cubic planar graphs: the triple exclusion, generated pattern groups %s (agent BR10, generated by
`BR10/scripts/s6_tri_gen.py`).
-/
module

public import Erdos64.Planar.Top.BR10TriRef

/-!
# Pattern groups %s

The attachment patterns of one center (key, mirror) per group `triG<g>`, the witness table `triT<g>` (one witness for
every ordered pair of patterns of the group) and `triOK<g>`: every pair passes `wChk` (one `decide +kernel` per group,
size-free); `triG<g>_c`: the center of the group.
-/

@[expose] public section

namespace Erdos64.Planar.Top.BR10

open HK.S3 HK.S3.Tree

""" % (tag, tag)]
        for g in gl:
            cen, idx = groups[g]
            L.append('/-- Group %d: center key %d, mirror %s. -/\ndef triG%d : List Pat := [\n  %s]\n' %
                     (g, cen[0], lb(cen[1]), g, ',\n  '.join(lpat(pats[i]) for i in idx)))
            rows = ['[%s]' % ', '.join(lw(tab.get((i, j))) for j in idx) for i in idx]
            L.append('/-- Group %d: the witnesses. -/\ndef triT%d : List (List TriW) := [\n  %s]\n' % (g, g, ',\n  '.join(rows)))
            L.append('/-- **Group %d: every pattern pair passes its witness check.** -/\n'
                     'theorem triOK%d : ∀ i < triG%d.length, ∀ j < triG%d.length,\n'
                     '    wChk (triG%d.getD i dfltPat) (triG%d.getD j dfltPat) ((triT%d.getD i []).getD j (.a 0 0 0)) = true := by\n'
                     '  decide +kernel\n' % (g, g, g, g, g, g, g))
            L.append('theorem triG%d_c : ∀ p ∈ triG%d, patK p = %d ∧ patMc p = %s := by\n  decide\n' %
                     (g, g, cen[0], lb(cen[1])))
        L.append('end Erdos64.Planar.Top.BR10\n\nend\n\n')
        for g in gl:
            L.append('#print axioms Erdos64.Planar.Top.BR10.triOK%d\n' % g)
        wfile(LEAN + '/Top/BR10TriPats%s.lean' % tag, '\n'.join(L))
        print('wrote', LEAN + '/Top/BR10TriPats%s.lean' % tag, gl)
    hdr = """/-
Erdős Problem 64 for cubic planar graphs: the triple exclusion, the pattern list and the pair refutation (agent BR10,
generated by `BR10/scripts/s6_tri_gen.py`).
-/
module

public import Erdos64.Planar.Top.BR10TriPatsA
public import Erdos64.Planar.Top.BR10TriPatsB

/-!
# The attachment patterns and the pair refutation

`triPats`: the %d attachment patterns of RP27's class entries (both sides, all sizes), the concatenation of the %d groups
of `BR10TriPatsA/B`. `triPats_pair_false`: two listed patterns attached to one center cannot occur together (same group:
the group's witness check; different groups: different center types).
-/

@[expose] public section

namespace Erdos64.Planar.Top.BR10

open SimpleGraph HK.S3 HK.S3.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two patterns of one group (a witness table checked by `decide`) cannot occur together. -/
theorem grp_same {H : HK.HKData G} {f : H.ρ.Face} {c c1 c2 : Cluster H f} {p1 p2 : Pat}
    (ctx : TriCtx c c1 c2 p1 p2) {Gr : List Pat} {T : List (List TriW)}
    (hT : ∀ i < Gr.length, ∀ j < Gr.length,
      wChk (Gr.getD i dfltPat) (Gr.getD j dfltPat) ((T.getD i []).getD j (.a 0 0 0)) = true)
    (h1 : p1 ∈ Gr) (h2 : p2 ∈ Gr) : False := by
  obtain ⟨i, hi, he1⟩ := List.mem_iff_getElem.1 h1
  obtain ⟨j, hj, he2⟩ := List.mem_iff_getElem.1 h2
  have h := hT i hi j hj
  rw [getD_of_lt hi, getD_of_lt hj, he1, he2] at h
  exact wChk_sound ctx h

/-- Two patterns of different centers cannot be attached to one center. -/
theorem grp_diff {H : HK.HKData G} {f : H.ρ.Face} {c c1 c2 : Cluster H f} {p1 p2 : Pat}
    (ctx : TriCtx c c1 c2 p1 p2) {Ga Gb : List Pat} {ka kb : ℕ} {ma mb : Bool}
    (hGa : ∀ p ∈ Ga, patK p = ka ∧ patMc p = ma) (hGb : ∀ p ∈ Gb, patK p = kb ∧ patMc p = mb)
    (hne : facesN (tdxKeyT ka ma) ≠ facesN (tdxKeyT kb mb)) (h1 : p1 ∈ Ga) (h2 : p2 ∈ Gb) : False := by
  obtain ⟨ka1, ma1⟩ := hGa p1 h1
  obtain ⟨kb2, mb2⟩ := hGb p2 h2
  apply hne
  have e1 := ctx.h1.1
  have e2 := ctx.h2.1
  rw [ka1, ma1] at e1
  rw [kb2, mb2] at e2
  rw [← e1, ← e2]

""" % (len(pats), G)
    L = [hdr]
    cat = ' ++ ('.join('triG%d' % g for g in range(G)) + ')' * (G - 1)
    L.append('/-- The attachment patterns (all groups). -/\ndef triPats : List Pat := %s\n' % cat)
    L.append('/-- **Data facts of the listed patterns.** -/\ntheorem triPatsOK : ∀ p ∈ triPats, patDataOK p = true := by\n'
             '  decide +kernel\n')
    L.append('/-- The per-entry data check of a class entry of the sorted pair `(k1, k2)` at `n`: no common f-label, and\n'
             'both patterns are listed. -/\n'
             'def entryOK (k1 k2 n : ℕ) (e : ℕ × ℕ × State) : Bool :=\n'
             '  noCommonF n (tdxKeyT k1 (decide (2 ≤ e.1))).n (tdxKeyT k2 (decide (e.1 % 2 = 1))).n e.2.2 &&\n'
             '    (triPats.contains (patOf k1 k2 n e 1) && triPats.contains (patOf k1 k2 n e 2))\n')
    pat_alts = ' | '.join(['h1'] * G)
    pat_alts2 = ' | '.join(['h2'] * G)
    P = ['/-- **Two listed patterns attached to one center cannot occur together.** -/\n'
         'theorem triPats_pair_false {H : HK.HKData G} {f : H.ρ.Face} {c c1 c2 : Cluster H f} {p1 p2 : Pat}\n'
         '    (ctx : TriCtx c c1 c2 p1 p2) (hp1 : p1 ∈ triPats) (hp2 : p2 ∈ triPats) : False := by\n'
         '  simp only [triPats, List.mem_append] at hp1 hp2\n'
         '  rcases hp1 with %s <;> rcases hp2 with %s\n' % (pat_alts, pat_alts2)]
    for a in range(G):
        for b in range(G):
            if a == b:
                P.append('  · exact grp_same ctx triOK%d h1 h2\n' % a)
            else:
                P.append('  · exact grp_diff ctx triG%d_c triG%d_c (by decide) h1 h2\n' % (a, b))
    L.append(''.join(P))
    L.append('end Erdos64.Planar.Top.BR10\n\nend\n\n#print axioms Erdos64.Planar.Top.BR10.triPatsOK\n'
             '#print axioms Erdos64.Planar.Top.BR10.triPats_pair_false\n')
    wfile(LEAN + '/Top/BR10TriPats.lean', '\n'.join(L))
    print('wrote', LEAN + '/Top/BR10TriPats.lean', 'groups', [len(x[1]) for x in groups])
    nchunked = 0
    for n in sizes:
        chunked = any(data[(k1, k2, n)] > CHUNK[(k1, k2)] for k1, k2 in PAIRS)
        nchunked += chunked
        M = ['/-\nErdős Problem 64 for cubic planar graphs: the triple exclusion, data checks at the face length %d (agent BR10,\n'
             'generated by `BR10/scripts/s6_tri_gen.py`).\n-/\nmodule\n\npublic import Erdos64.Planar.Top.BR10TriPats\n' % n]
        if chunked:
            M.append('public import Erdos64.Planar.Top.BR10TriChunk\n')
        for k1, k2 in PAIRS:
            M.append('public import Erdos64.Planar.HK.S4.P27C.P27C_%d_%d_n%d_cl\n' % (k1, k2, n))
        M.append('\n/-!\n# Data checks at %d\n\nEvery class entry of the four survivor pairs at %d passes `entryOK` (both patterns listed).\n-/\n\n'
                 '@[expose] public section\n\nnamespace Erdos64.Planar.Top.BR10\n\nopen HK.S3 HK.S3.Tree\n\n' % (n, n))
        for k1, k2 in PAIRS:
            ln, b = data[(k1, k2, n)], CHUNK[(k1, k2)]
            if ln <= b:
                M.append('theorem triD_%d_%d_n%d : ∀ e ∈ p27C_%d_%d_n%d_cl, entryOK %d %d %d e = true := by\n  decide +kernel\n\n'
                         % (k1, k2, n, k1, k2, n, k1, k2, n))
                continue
            offs = list(range(0, ln, b))
            for i, a in enumerate(offs):
                if i < len(offs) - 1:
                    M.append('theorem triD_%d_%d_n%d_c%d : ((p27C_%d_%d_n%d_cl.drop %d).take %d).all (entryOK %d %d %d) = true := by\n'
                             '  decide +kernel\n\n' % (k1, k2, n, i, k1, k2, n, a, b, k1, k2, n))
                else:
                    M.append('theorem triD_%d_%d_n%d_c%d : (p27C_%d_%d_n%d_cl.drop %d).all (entryOK %d %d %d) = true := by\n'
                             '  decide +kernel\n\n' % (k1, k2, n, i, k1, k2, n, a, k1, k2, n))
            M.append('theorem triD_%d_%d_n%d : ∀ e ∈ p27C_%d_%d_n%d_cl, entryOK %d %d %d e = true := by\n'
                     '  refine triChunk_start (f := entryOK %d %d %d) ?_\n' % (k1, k2, n, k1, k2, n, k1, k2, n, k1, k2, n))
            for i, a in enumerate(offs[:-1]):
                M.append('  refine triChunk_step %d %d %d rfl triD_%d_%d_n%d_c%d ?_\n' % (a, b, a + b, k1, k2, n, i))
            M.append('  exact triD_%d_%d_n%d_c%d\n\n' % (k1, k2, n, len(offs) - 1))
        M.append('end Erdos64.Planar.Top.BR10\n\nend\n\n')
        for k1, k2 in PAIRS:
            M.append('#print axioms Erdos64.Planar.Top.BR10.triD_%d_%d_n%d\n' % (k1, k2, n))
        wfile(LEAN + '/Top/BR10TriD_n%d.lean' % n, ''.join(M))
    print('data modules', len(sizes), 'chunked', nchunked)


def write_top():
    """Top/BR10TriTop.lean: the tri field from RP27's class completeness, R3 and the 124 data checks."""
    M = ["""/-
Erdős Problem 64 for cubic planar graphs: the triple exclusion at every face length of Form B (agent BR10,
generated by `BR10/scripts/s6_tri_gen.py`).
-/
module

public import Erdos64.Planar.Top.BR10TriAsm
public import Erdos64.Planar.Top.RP27ClsMaps
public import Erdos64.Planar.Top.R3AllB
"""]
    for n in ALLSIZES:
        M.append('public import Erdos64.Planar.Top.BR10TriD_n%d\n' % n)
    M.append("""
/-!
# `TripleExclAt H n` at 33..56 and 65..71

`tri_all` (the `tri` field of `Coord.TopInputs5`): `tri_of` with RP27's class completeness
(`p27_r3PairAtCls_all`), R3P's `r3_pairsNS_all` and the per-size data checks `triD_<k1>_<k2>_n<n>`
(124 = 31 sizes × 4 survivor pairs).
-/

@[expose] public section

namespace Erdos64.Planar.Top.BR10

open SimpleGraph HK.S3 HK.S3.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The per-size data checks**: every class entry of every survivor pair at every size of Form B. -/
theorem triD_all (n : ℕ) (hn : (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71)) :
    ∀ k1 k2, survS k1 k2 = true → ∀ e ∈ p27Cls k1 k2 n, entryOK k1 k2 n e = true := by
  intro k1 k2 hs
  rcases survS_cases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> interval_cases n
""")
    for k1, k2 in PAIRS:
        for n in ALLSIZES:
            M.append('  · exact triD_%d_%d_n%d\n' % (k1, k2, n))
    M.append("""
/-- **Class completeness of the four survivor pairs** (RP27). -/
theorem clsAll (H : HK.HKData G) (n : ℕ) (hn : (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71)) :
    ∀ k1 k2, survS k1 k2 = true → R3PairAtCls H n k1 k2 (p27Cls k1 k2 n) := by
  intro k1 k2 hs
  obtain ⟨h25, h28, h55, h2830⟩ := RP27.p27_r3PairAtCls_all H n hn
  rcases survS_cases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h25
  · exact h28
  · exact h55
  · exact h2830

/-- **The triple exclusion at every face length of Form B** (the `tri` field of `Coord.TopInputs5`). -/
theorem tri_all (H : HK.HKData G) : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → TripleExclAt H n :=
  fun n hn => tri_of H n p27Cls (clsAll H n hn) (triD_all n hn) (r3_pairsNS_all H n (by omega) (by omega))

end Erdos64.Planar.Top.BR10

end

#print axioms Erdos64.Planar.Top.BR10.triD_all
#print axioms Erdos64.Planar.Top.BR10.clsAll
#print axioms Erdos64.Planar.Top.BR10.tri_all
""")
    wfile(LEAN + '/Top/BR10TriTop.lean', ''.join(M))
    print('wrote', LEAN + '/Top/BR10TriTop.lean')


if __name__ == '__main__':
    main(sys.argv[1:])
