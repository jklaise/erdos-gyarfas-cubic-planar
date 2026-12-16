"""L72 Step 1: Python mirror of the Lean driver (tabR, AllowP, FinP, DatP data) and generator of the per-key Lean
file (COMPUTED). Usage: gen_keys.py <out.lean> <module-name> <key> [<key> ...]   (keys with optional suffix '+10'
to set the 10-exclusion flags, for key 32). Prints, per oriented type, the data and whether FinP holds.
Mirrors (exact): Top/L72Tab.lean (cl, ownBd, T3Bd, d5Bd, lkBd, eSz, bSz, vBd, eBd, tabR, wv) and
Top/L72Drive.lean (AllowP, FinP, DatP)."""
import sys
from fractions import Fraction as F
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10D")
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/L72/scripts")
from types_parse import oriented_types
import l72_step0 as S


def cl(x):
    return min(x, 11)


def ownBd(a, b):
    if (a == 3 and 9 <= b) or (b == 3 and 9 <= a):
        return F(1, 2)
    if (a == 3 and b == 6) or (b == 3 and a == 6):
        return F(2, 3)
    if (a == 3 and b == 5) or (b == 3 and a == 5):
        return F(1)
    return F(1, 3)


def T3Bd(q, r):
    if (11 <= q and 11 <= r) or (q == 10 and r == 10):
        return F(1, 3)
    if (q == 10 and 11 <= r) or (r == 10 and 11 <= q):
        return F(2, 5)
    if (q == 9 and 11 <= r) or (r == 9 and 11 <= q):
        return F(1, 2)
    if (q == 5 and 10 <= r) or (r == 5 and 10 <= q):
        return F(5, 6)
    if (q == 5 and r == 9) or (q == 9 and r == 5):
        return F(1)
    if (q == 6 and r == 9) or (q == 9 and r == 6):
        return F(5, 6)
    if (q == 6 and 10 <= r) or (r == 6 and 10 <= q):
        return F(1, 2)
    if q == 6 and r == 6:
        return F(4, 3)
    return F(0)


def d5Bd(a, b, o):
    if a == 3 or b == 3:
        return F(0)
    if a != 6 or b != 6 or o:
        return F(1, 3)
    return F(2, 3)


def lkBd(fr, a, b):
    if fr:
        return F(0)
    return F(1) if (a == 6 and b == 6) else F(0)


def getD(l, i, d):
    return l[i] if 0 <= i < len(l) else d


def eSz(rs, p, xk, j):
    return cl(getD(rs, j, 0)) if j + 1 < p else xk


def bSz(rs, p, x0, xk, i):
    return x0 if i == 0 else eSz(rs, p, xk, i - 1)


def wv(x):
    return F(1, 6) if x == 10 else F(0)


def tabR(rs, p, sf, o4, x0, xk):
    v = sum(ownBd(eSz(rs, p, xk, i), bSz(rs, p, x0, xk, i)) +
            lkBd(getD(sf, i, False), bSz(rs, p, x0, xk, i), eSz(rs, p, xk, i)) for i in range(p))
    e = F(0)
    for k in range(p - 1):
        if getD(rs, k, 0) == 3:
            e += T3Bd(bSz(rs, p, x0, xk, k), eSz(rs, p, xk, k + 1))
        elif getD(rs, k, 0) == 5:
            e += d5Bd(bSz(rs, p, x0, xk, k), eSz(rs, p, xk, k + 1), getD(o4, k, False))
    return v + e + wv(x0) + wv(xk)


def allowP(rs, w0, wk, x0, xk):
    g = lambda l, i: getD(l, i, False)
    L = len(rs)
    c = [(not g(w0, 0)) or x0 != 3, (not g(w0, 1)) or x0 != 5,
         (not g(w0, 2)) or getD(rs, 0, 0) != 3 or x0 != 6,
         (not g(w0, 3)) or getD(rs, 0, 0) != 3 or getD(rs, 1, 0) != 6 or x0 != 9,
         (not g(w0, 4)) or x0 != 10,
         (not g(wk, 0)) or xk != 3, (not g(wk, 1)) or xk != 5,
         (not g(wk, 2)) or getD(rs, max(L - 1, 0), 0) != 3 or xk != 6,
         (not g(wk, 3)) or getD(rs, max(L - 1, 0), 0) != 3 or getD(rs, max(L - 2, 0), 0) != 6 or xk != 9,
         (not g(wk, 4)) or xk != 10]
    return all(c)


def finP(rs, sf, o4, w0, wk):
    p = len(rs) + 1
    worst = None
    for a in range(9):
        for b in range(9):
            if allowP(rs, w0, wk, a + 3, b + 3):
                v = tabR(rs, p, sf, o4, a + 3, b + 3)
                if worst is None or v > worst[0]:
                    worst = (v, a + 3, b + 3)
    return worst[0] <= F(17, 18) * p, worst


def nolen(t, s, v):
    return all(not (v in Fm) or len(Fm) != s for Fm in t['faces'])


def data(t, ten=False):
    rs = list(t['rowSizes'])
    P = t['path']
    p = len(P)
    sf = [S.spokefree(t, i) for i in range(p)]
    o4 = [S.ot4(t, k) for k in range(p - 1)]
    w0 = [nolen(t, 3, P[0]), nolen(t, 5, P[0]), nolen(t, 6, P[0]), nolen(t, 9, P[0]) and len(rs) >= 2, ten]
    wk = [nolen(t, 3, P[-1]), nolen(t, 5, P[-1]), nolen(t, 6, P[-1]), nolen(t, 9, P[-1]) and len(rs) >= 2, ten]
    return rs, sf, o4, w0, wk


def lb(l):
    return "[" + ", ".join("true" if x else "false" for x in l) + "]"


def ln(l):
    return "[" + ", ".join(str(x) for x in l) + "]"


if __name__ == '__main__':
    out, modname = sys.argv[1], sys.argv[2]
    specs = sys.argv[3:]
    T = {d['key']: d for d in oriented_types()}
    blocks = []
    allok = True
    for spec in specs:
        ten = spec.endswith('+10')
        k = int(spec.replace('+10', ''))
        for m in (False, True):
            t = T['hk%02d' % k + ('m' if m else '')]
            rs, sf, o4, w0, wk = data(t, ten)
            ok, worst = finP(rs, sf, o4, w0, wk)
            allok &= ok
            print('key %2d %s rs %s sf %s o4 %s w0 %s wk %s FinP %s worst %s at (%d,%d) target %s' % (
                k, 'm' if m else ' ', rs, [int(x) for x in sf], [int(x) for x in o4], [int(x) for x in w0],
                [int(x) for x in wk], ok, worst[0], worst[1], worst[2], F(17, 18) * (len(rs) + 1)))
            tag = '%d%s' % (k, 't' if m else 'f')
            blocks.append((k, m, tag, rs, sf, o4, w0, wk, ten))
    if not allok:
        print('SOME FinP FAIL: no file written')
        sys.exit(1)
    L = []
    L.append('/-\nErdős Problem 64 for cubic planar graphs: I-72 per key from the driver (agent L72, 2026-12-02).\n'
             'Generated by `fullproof/lean/L72/scripts/gen_keys.py`.\n-/')
    L.append('module\n\npublic import Erdos64.Planar.Top.L72Drive\n')
    L.append('/-!\n# I-72 for the keys %s\n\nPer oriented type: the type data `DatP` and the finite check `FinP`, both by '
             '`decide +kernel`; then `i72_drive`.\n-/\n' % ', '.join(s.replace('+10', '') for s in specs))
    L.append('@[expose] public section\n\nnamespace Erdos64.Planar.Top.L72\n\nopen SimpleGraph Finset HK.S5 HK.S3\n\n'
             'variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]\n')
    for (k, m, tag, rs, sf, o4, w0, wk, ten) in blocks:
        args = '%s %s %s %s %s' % (ln(rs), lb(sf), lb(o4), lb(w0), lb(wk))
        L.append('theorem l72dat_%s : DatP (Tree.tdxKeyT %d %s) %s := by\n  decide +kernel\n' % (
            tag, k, 'true' if m else 'false', args))
        L.append('theorem l72fin_%s : FinP %s := by\n  decide +kernel\n' % (tag, args))
    for spec in specs:
        ten = spec.endswith('+10')
        k = int(spec.replace('+10', ''))
        if ten:
            continue
        L.append('/-- **I-72 for key %d** at faces of length at least `72`, given `Exc10`. -/' % k)
        L.append('theorem l72_i72_k%d (H : HK.HKData G) (hE : Exc10 H) (d₀ : G.Dart)\n'
                 '    (hn : 72 ≤ H.ρ.faceLen (H.ρ.face d₀)) (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀))\n'
                 '    (m : Bool) (hT : c.T = Tree.tdxKeyT %d m) : CnsI72 H d₀ c := by\n'
                 '  cases m\n'
                 '  · exact i72_drive H hE d₀ hn c hc %d false hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _\n'
                 '      l72dat_%df l72fin_%df ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩\n'
                 '  · exact i72_drive H hE d₀ hn c hc %d true hT (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _\n'
                 '      l72dat_%dt l72fin_%dt ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩\n' % (
                     k, k, k, k, k, k, k, k))
    L.append('end Erdos64.Planar.Top.L72\n\nend\n')
    for spec in specs:
        if not spec.endswith('+10'):
            L.append('#print axioms Erdos64.Planar.Top.L72.l72_i72_k%d' % int(spec))
    open(out, 'w').write('\n'.join(L) + '\n')
    print('wrote', out)
