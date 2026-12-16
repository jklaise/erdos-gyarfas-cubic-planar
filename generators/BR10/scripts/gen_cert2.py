"""BR10 Step 2: generate Top/BR10Cert2.lean: the certificates of `br10_face_repl` at 33..49 and 65..71.
Lean IP: variables vars_n = [3k + v : 1 <= k <= 36, v <= min 2 (vm_n k)] ++ [111]; objective URr u uA uP - (2/3) pvRr;
rows leaf A [capRow pvRr n, loRow pFormRr 1, pairRow], leaf B [capRow pvRr n, hiRow pFormRr 1, pairRow, mRowWr b].
u per size: uFl (flat uF2), uK1 (key 1: 3/2, 7/5, 4/3), uK1R (uK1 with 16 -> 16/3, 21 -> 8/3; size 33).
(uA, uP) = (2, 13/3). vm per size: the narrowed end tables of br10_ip3.py narrow (default 2).
Usage: gen_cert2.py [--write]"""
import sys
from fractions import Fraction as F

sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/T54M/scripts")
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/BR10/scripts")
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/ip")
import s0_t54m as S  # noqa: E402
from lp_exact import simplex  # noqa: E402
import gen_tabB as TB  # noqa: E402

UF2 = TB.UF2
KAPPA = F(2, 3)
UA, UP = F(2), F(13, 3)
KMW = [4 if k == 8 else S.Mk[k] for k in range(37)]
CFG = {33: ('uK1R', {2: 0, 4: 0, 5: 0, 8: 0, 10: 0, 16: 0, 21: 0, 24: 0, 31: 0, 32: 0}),
       34: ('uK1', {2: 0, 4: 0, 5: 0, 8: 0, 10: 0, 11: 0, 16: 0, 21: 0, 22: 0, 31: 0, 32: 0}),
       35: ('uK1', {2: 0, 4: 0, 5: 0, 8: 0, 10: 0, 16: 0, 21: 0, 31: 0, 32: 0}),
       36: ('uK1', {2: 0, 4: 0, 8: 0, 16: 0, 21: 0}),
       37: ('uK1', {2: 1, 4: 0, 8: 0, 11: 0, 21: 0, 22: 0}),
       38: ('uK1', {2: 1, 4: 0, 8: 0, 21: 0}),
       39: ('uK1', {2: 1, 21: 0}),
       40: ('uK1', {}), 41: ('uK1', {}), 42: ('uK1', {}),
       43: ('uFl', {}), 44: ('uFl', {}), 45: ('uFl', {}), 46: ('uFl', {}), 47: ('uFl', {}), 48: ('uFl', {}),
       49: ('uFl', {}),
       65: ('uK1', {2: 1, 4: 0, 8: 0, 21: 0}),
       66: ('uK1', {2: 1, 8: 0, 21: 0}), 67: ('uK1', {2: 1, 8: 0, 21: 0}),
       68: ('uK1', {2: 1, 21: 0}),
       69: ('uFl', {2: 1, 21: 0, 32: 0}), 70: ('uFl', {2: 1, 21: 0}), 71: ('uFl', {2: 1, 21: 0})}
SIZES = sorted(CFG)


def alpha(n):
    a = 1
    while a <= n:
        a *= 2
    return a


def uval(tab, k, v):
    if tab in ('uK1', 'uK1R') and k == 1:
        return [F(3, 2), F(7, 5), F(4, 3)][v]
    if tab == 'uK1R' and k == 16:
        return F(16, 3)
    if tab == 'uK1R' and k == 21:
        return F(8, 3)
    return UF2[k]


def setup(n):
    tab, caps = CFG[n]
    vm = {k: caps.get(k, 2) for k in range(1, 37)}
    vars_ = sorted([3 * k + v for k in range(1, 37) for v in range(min(2, vm[k]) + 1)] + [111])
    U, p, cnt, M, pair = [], [], [], [], []
    for j in vars_:
        if j == 111:
            U.append(UA); p.append(2); cnt.append(1); M.append(1); pair.append(1)
            continue
        k, v = j // 3, j % 3
        U.append(UP if k == 27 else uval(tab, k, v) + F(v, 6))
        p.append(S.P[k]); cnt.append(1 if S.isP[k] else 0); M.append(KMW[k]); pair.append(-1 if k == 27 else 0)
    g = [U[i] - KAPPA * p[i] for i in range(len(vars_))]
    return tab, vm, vars_, g, p, cnt, M, pair


def base_rows(n, leaf, p, cnt, M, pair):
    A = [[F(x) for x in p]]
    b = [F(n)]
    if leaf == 'A':
        A.append([F(x) for x in cnt]); b.append(F(1))
    else:
        A.append([F(-x) for x in cnt]); b.append(F(-2))
    A.append([F(x) for x in pair]); b.append(F(0))
    if leaf == 'B':
        A.append([F(x) for x in M]); b.append(F(alpha(n) - n - 1))
    return A, b


def cert(n, g, p, A, b, groups, depth=0, mode='val'):
    target = F(n) - 4 - KAPPA * n
    r = simplex(g, A, b)
    if r['status'] == 'infeas':
        yF = r['y']
        bty = sum(yi * bi for yi, bi in zip(yF, b))
        assert bty < 0
        W = max(max(gj / F(pj) for gj, pj in zip(g, p)), F(0))
        t = (F(n) * W - target) / (-bty)
        if t < 0:
            t = F(0)
        y = [t * yi for yi in yF]
        y[0] += W
        return ('dual', y)
    if r['value'] <= target:
        return ('dual', r['y'])
    assert depth < 30, 'B&B too deep'
    x = r['x']
    best = None
    for G in groups:
        s = sum(x[i] for i in G)
        if s.denominator != 1:
            val = sum(g[i] * x[i] for i in G)
            if best is None or val > best[0]:
                best = (val, G, s)
    if best is None:
        frac = [(i, x[i]) for i in range(len(g)) if x[i].denominator != 1]
        assert frac, 'integral LP optimum above target: IP fails at %d' % n
        i, xi = max(frac, key=lambda t: (g[t[0]], t[1]))
        G, s = [i], xi
    else:
        _, G, s = best
        if mode == 'big':
            cands = [(G2, sum(x[i] for i in G2)) for G2 in groups]
            cands = [(G2, s2) for G2, s2 in cands if s2.denominator != 1]
            G, s = max(cands, key=lambda t: len(t[0]))
    k0 = s.numerator // s.denominator
    lo = [F(1) if i in G else F(0) for i in range(len(g))]
    hi = [F(-1) if i in G else F(0) for i in range(len(g))]
    clo = cert(n, g, p, A + [lo], b + [F(k0)], groups, depth + 1, mode)
    chi = cert(n, g, p, A + [hi], b + [F(-(k0 + 1))], groups, depth + 1, mode)
    return ('split', G, k0, clo, chi)


def check_tree(n, g, A, b, c):
    target = F(n) - 4 - KAPPA * n
    if c[0] == 'dual':
        y = c[1]
        assert len(y) == len(A) and all(yi >= 0 for yi in y)
        for i in range(len(g)):
            assert g[i] <= sum(y[r] * A[r][i] for r in range(len(A)))
        assert sum(y[r] * b[r] for r in range(len(A))) <= target
        return 1
    _, G, k0, lo, hi = c
    rl = [F(1) if i in G else F(0) for i in range(len(g))]
    rh = [F(-1) if i in G else F(0) for i in range(len(g))]
    return check_tree(n, g, A + [rl], b + [F(k0)], lo) + check_tree(n, g, A + [rh], b + [F(-(k0 + 1))], hi)


def fq(x):
    return str(x.numerator) if x.denominator == 1 else '%d / %d' % (x.numerator, x.denominator)


def lean_cert(c, vars_):
    if c[0] == 'dual':
        return '.dual [%s]' % ', '.join(fq(y) for y in c[1])
    _, G, k0, lo, hi = c
    return '.split (grpF [%s]) %d (%s) (%s)' % (', '.join(str(vars_[i]) for i in G), k0, lean_cert(lo, vars_),
                                                 lean_cert(hi, vars_))


def depth(c):
    return 0 if c[0] == 'dual' else 1 + max(depth(c[3]), depth(c[4]))


HEAD = '''/-
Erdős Problem 64 for cubic planar graphs: the certificates of the R10 bridge with the (27,27) replacement at faces of
length 33..49 and 65..71 (agent BR10, 2026-12-03). Generated by `fullproof/lean/BR10/scripts/gen_cert2.py`; do not
edit by hand.
-/
module

public import Erdos64.Planar.Top.BR10Repl
public import Erdos64.Planar.Top.BR10TabB
public import Erdos64.Planar.Top.BR10Cert

/-!
# Certificates at 33..49 and 65..71

The integer program of `br10_face_repl` with `(uA, uP) = (2, 13/3)`, the table `uFl` (flat `uF2`), `uK1` (key 1 with
R10 ends: 7/5, 4/3) or `uK1R` (`uK1` with keys 16 at 16/3 and 21 at 8/3; size 33), the end table `br10vm<n>`, the
variables `br10Vars<n>`. LP duals, Farkas vectors, and branch and bound on group counts (`grpF`). Checked by
`decide +kernel`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.BR10

open Top.Brg

/-- The flat table without (27,27). -/
def uFl (k : ℕ) (_ : ℕ) : ℚ := uF2 k

/-- Key 1 with R10 ends (3/2, 7/5, 4/3), the others flat. -/
def uK1 (k v : ℕ) : ℚ := if k = 1 then (if v = 0 then 3 / 2 else if v = 1 then 7 / 5 else 4 / 3) else uF2 k

/-- `uK1` with keys 16 at 16/3 and 21 at 8/3. -/
def uK1R (k v : ℕ) : ℚ := if k = 16 then 16 / 3 else if k = 21 then 8 / 3 else uK1 k v

'''


def main():
    out = [HEAD]
    names = []
    for n in SIZES:
        tab, vm, vars_, g, p, cnt, M, pair = setup(n)
        R = alpha(n) - n - 1
        gf, gp = {}, {}
        for i in range(len(vars_)):
            gf.setdefault((p[i], cnt[i], M[i], pair[i]), []).append(i)
            gp.setdefault((p[i],), []).append(i)
        gfine, gcoarse = list(gf.values()), list(gp.values())
        vml = [vm.get(k, 2) for k in range(37)]
        out.append('/-- The end table at %d (index = key). -/\ndef br10vm%d (k : ℕ) : ℕ := [%s].getD k 2\n'
                   % (n, n, ', '.join(str(x) for x in vml)))
        out.append('def br10Vars%d : List ℕ := [%s]\n' % (n, ', '.join(str(j) for j in vars_)))
        out.append('theorem br10Vars%d_aux : ∀ k < 37, ∀ v < 3, k = 0 ∨ br10vm%d k < v ∨ 3 * k + v ∈ br10Vars%d := by\n'
                   '  decide +kernel\n' % (n, n, n))
        out.append('theorem br10Vars%d_mem (k v : ℕ) (h1 : 1 ≤ k) (h36 : k ≤ 36) (h2 : v ≤ 2) (hv : v ≤ br10vm%d k) :\n'
                   '    3 * k + v ∈ br10Vars%d := by\n'
                   '  rcases br10Vars%d_aux k (by omega) v (by omega) with h | h | h\n'
                   '  · omega\n  · omega\n  · exact h\n' % (n, n, n, n))
        names.append('br10Vars%d_mem' % n)
        stats = []
        for leaf in ('A', 'B'):
            A, b = base_rows(n, leaf, p, cnt, M, pair)
            c1 = cert(n, g, p, A, b, gfine)
            n1 = check_tree(n, g, A, b, c1)
            c = c1
            nl = n1
            if n1 > 1:
                c2 = cert(n, g, p, A, b, gcoarse, 0, 'big')
                n2 = check_tree(n, g, A, b, c2)
                if n2 < n1:
                    c, nl = c2, n2
            stats.append((leaf, nl, depth(c)))
            nm = 'br10Cert%d%s' % (n, leaf)
            rows = ('[capRow pvRr %d, loRow pFormRr 1, pairRow]' % n if leaf == 'A'
                    else '[capRow pvRr %d, hiRow pFormRr 1, pairRow, mRowWr %d]' % (n, R))
            out.append('def %s : Cert :=\n  %s\n' % (nm, lean_cert(c, vars_)))
            out.append('theorem %s_ok : %s.ok br10Vars%d (fun j => URr %s 2 (13 / 3) j - 2 / 3 * (pvRr j : ℚ))\n'
                       '    (((%d : ℕ) : ℚ) - 4 - 2 / 3 * ((%d : ℕ) : ℚ)) %s = true := by\n  decide +kernel\n'
                       % (nm, nm, n, tab, n, n, rows))
            names.append(nm + '_ok')
        out.append('theorem br10_alpha%d : (HK.S4.alpha %d : ℚ) - ((%d : ℕ) : ℚ) - 1 ≤ %d := by\n'
                   '  rw [HK.S4.alpha_eq_of_sandwich (x := %d) (k := %d) (by norm_num) (by norm_num)]\n  norm_num\n'
                   % (n, n, n, R, n, 5 if n < 64 else 6))
        names.append('br10_alpha%d' % n)
        print('n %d (%s, caps %s): %s' % (n, tab, CFG[n][1], stats), flush=True)
    out.append('end Erdos64.Planar.Top.BR10\n\nend\n')
    out.extend('#print axioms Erdos64.Planar.Top.BR10.%s' % nm for nm in names)
    txt = '\n'.join(out) + '\n'
    print(len(txt.splitlines()), 'lines')
    if '--write' in sys.argv:
        path = '/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/Top/BR10Cert2.lean'
        with open(path, 'x') as fh:
            fh.write(txt)
        print('written', path)


if __name__ == '__main__':
    main()
