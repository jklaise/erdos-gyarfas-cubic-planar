"""BR10 Step 1: generate Top/BR10Cert.lean (LP duals / Farkas / grouped branch and bound) for the Lean IP of
`br10_face_of` at the sizes 25..31 and 50..63, flat table uRF (= uW with the PROVED caps), variables 3k+v
(k = 1..36, v = 0..2), rows: leaf A [capRow pvR n, loRow pFormR 1]; leaf B [capRow pvR n, hiRow pFormR 1, mRowW b].
Data from the Lean files through T54M's mirror s0_t54m (P = tdxM, isP = keyIsP, Mk = keyM). Checks: uRF against the
flat u-table of br10_ip.py (driver values with caps); P/isP/M against the HK item table of the Python IPs.
Usage: gen_cert.py [--write]"""
import sys
from fractions import Fraction as F

sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/T54M/scripts")
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/BR10/scripts")
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/ip")
import s0_t54m as S  # noqa: E402
from lp_exact import simplex  # noqa: E402

URF = [F(0), F(3, 2), F(8, 3), F(1), F(10, 3), F(10, 3), F(4), F(11, 3), F(9, 2), F(5), F(35, 6), F(2), F(8, 3),
       F(11, 3), F(29, 6), F(25, 6), F(11, 2), F(20, 3), F(13, 3), F(8, 3), F(23, 6), F(17, 6), F(2), F(8, 3),
       F(9, 2), F(7, 6), F(2), F(11, 3), F(19, 6), F(13, 3), F(23, 6), F(11, 2), F(17, 3), F(19, 6), F(13, 3),
       F(20, 3), F(5, 3)]
KAPPA = F(2, 3)
SIZES = list(range(25, 32)) + list(range(50, 64))
KS = list(range(1, 37))
VARS = [3 * k + v for k in KS for v in range(3)]
assert VARS == list(range(3, 111))
KMW = [4 if k == 8 else S.Mk[k] for k in range(37)]


def checks():
    import br10_ip as P
    ED = P.end_data()
    u = P.u_table(ED, 50)
    for k in KS:
        assert u[k][0] == URF[k], (k, u[k][0], URF[k])
        assert all(x is not None for x in u[k]), k
    info, _, _ = P.key_items_data()
    for k in KS:
        p, M, pi, sig = info[k]
        assert p == S.P[k] and pi == S.isP[k] and (M == S.Mk[k] if pi else True), (k, info[k], S.P[k], S.isP[k],
                                                                                  S.Mk[k])
    print('checks: uRF = flat driver table with caps; p, =P, M = HK item table: OK')


def alpha(n):
    a = 1
    while a <= n:
        a *= 2
    return a


def gains():
    return [URF[j // 3] + F(j % 3, 6) - KAPPA * S.P[j // 3] for j in VARS]


def base_rows(n, leaf):
    A = [[F(S.P[j // 3]) for j in VARS]]
    b = [F(n)]
    if leaf == 'A':
        A.append([F(1) if S.isP[j // 3] else F(0) for j in VARS]); b.append(F(1))
    else:
        A.append([F(-1) if S.isP[j // 3] else F(0) for j in VARS]); b.append(F(-2))
        A.append([F(KMW[j // 3]) for j in VARS]); b.append(F(alpha(n) - n - 1))
    return A, b


def groups():
    g = {}
    for idx, j in enumerate(VARS):
        key = (S.P[j // 3], S.isP[j // 3], KMW[j // 3])
        g.setdefault(key, []).append(idx)
    return list(g.values())


GROUPS = groups()


def cert(n, A, b, depth=0):
    target = F(n) - 4 - KAPPA * n
    g = gains()
    r = simplex(g, A, b)
    if r['status'] == 'infeas':
        yF = r['y']
        bty = sum(yi * bi for yi, bi in zip(yF, b))
        assert bty < 0
        W = max(max(gj / F(S.P[j // 3]) for gj, j in zip(g, VARS)), F(0))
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
    for G in GROUPS:
        s = sum(x[i] for i in G)
        if s.denominator != 1:
            val = sum(g[i] * x[i] for i in G)
            if best is None or val > best[0]:
                best = (val, G, s)
    if best is None:
        frac = [(i, x[i]) for i in range(len(VARS)) if x[i].denominator != 1]
        assert frac, 'integral LP optimum above target: IP fails'
        i, xi = max(frac, key=lambda t: (g[t[0]], t[1]))
        G, s = [i], xi
    else:
        _, G, s = best
    k0 = s.numerator // s.denominator
    lo = [F(1) if i in G else F(0) for i in range(len(VARS))]
    hi = [F(-1) if i in G else F(0) for i in range(len(VARS))]
    clo = cert(n, A + [lo], b + [F(k0)], depth + 1)
    chi = cert(n, A + [hi], b + [F(-(k0 + 1))], depth + 1)
    return ('split', [VARS[i] for i in G], k0, clo, chi)


def check_dual(n, A, b, y):
    """The Lean check dualOK (y >= 0, g <= comb at every variable, combRhs <= target), exact."""
    target = F(n) - 4 - KAPPA * n
    g = gains()
    assert len(y) == len(A) and all(yi >= 0 for yi in y)
    for idx in range(len(VARS)):
        assert g[idx] <= sum(y[r] * A[r][idx] for r in range(len(A))), (n, idx)
    assert sum(y[r] * b[r] for r in range(len(A))) <= target


def check_tree(n, A, b, c):
    if c[0] == 'dual':
        check_dual(n, A, b, c[1])
        return 1
    _, G, k0, lo, hi = c
    Gi = [VARS.index(j) for j in G]
    rl = [F(1) if i in Gi else F(0) for i in range(len(VARS))]
    rh = [F(-1) if i in Gi else F(0) for i in range(len(VARS))]
    return check_tree(n, A + [rl], b + [F(k0)], lo) + check_tree(n, A + [rh], b + [F(-(k0 + 1))], hi)


def fq(x):
    return str(x.numerator) if x.denominator == 1 else '%d / %d' % (x.numerator, x.denominator)


def lean_cert(c):
    if c[0] == 'dual':
        return '.dual [%s]' % ', '.join(fq(y) for y in c[1])
    _, G, k0, lo, hi = c
    return '.split (grpF [%s]) %d (%s) (%s)' % (', '.join(str(j) for j in G), k0, lean_cert(lo), lean_cert(hi))


def depth(c):
    return 0 if c[0] == 'dual' else 1 + max(depth(c[3]), depth(c[4]))


HEAD = '''/-
Erdős Problem 64 for cubic planar graphs: the certificates of the R10 bridge at faces of length 25..31 and 50..63
(agent BR10, 2026-12-03). Generated by `fullproof/lean/BR10/scripts/gen_cert.py`; do not edit by hand.
-/
module

public import Erdos64.Planar.Top.BR10Glue

/-!
# Certificates at 25..31 and 50..63

The integer program of `br10_face_of` with the flat table `uRF` (= `uW` with the PROVED caps of keys 2, 15, 16, 25,
31, 36), the variables `3 k + v` (`br10Vars`), objective `UR (fun k _ => uRF k) - (2/3) pvR`, target
`n - 4 - (2/3) n`. Leaf A: rows `[capRow pvR n, loRow pFormR 1]`; leaf B: `[capRow pvR n, hiRow pFormR 1, mRowW b]`
with `b = alpha(n) - n - 1`. LP duals (Farkas vectors where leaf B is empty), and a branch and bound on group counts
(`grpF`) at 25. Checked by `decide +kernel`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.BR10

open Top.Brg

/-- The flat table: `uW` with the PROVED caps of keys 2, 15, 16, 25, 31, 36 (index = key). -/
def uRF (k : ℕ) : ℚ := [%s].getD k 0

/-- The count of the variables of a list (a branch form). -/
def grpF (l : List ℕ) (j : ℕ) : ℤ := if j ∈ l then 1 else 0

'''


def main():
    checks()
    out = [HEAD % ', '.join(fq(x) for x in URF)]
    names = []
    stats = []
    for n in SIZES:
        R = alpha(n) - n - 1
        for leaf in ('A', 'B'):
            A, b = base_rows(n, leaf)
            c = cert(n, A, b)
            nl = check_tree(n, A, b, c)
            stats.append((n, leaf, nl, depth(c)))
            nm = 'br10Cert%d%s' % (n, leaf)
            rows = ('[capRow pvR %d, loRow pFormR 1]' % n if leaf == 'A'
                    else '[capRow pvR %d, hiRow pFormR 1, mRowW %d]' % (n, R))
            out.append('def %s : Cert :=\n  %s\n' % (nm, lean_cert(c)))
            out.append('theorem %s_ok : %s.ok br10Vars (fun j => UR (fun k _ => uRF k) j - 2 / 3 * (pvR j : ℚ))\n'
                       '    (((%d : ℕ) : ℚ) - 4 - 2 / 3 * ((%d : ℕ) : ℚ)) %s = true := by\n  decide +kernel\n'
                       % (nm, nm, n, n, rows))
            names.append(nm + '_ok')
        out.append('theorem br10_alpha%d : (HK.S4.alpha %d : ℚ) - ((%d : ℕ) : ℚ) - 1 ≤ %d := by\n'
                   '  rw [HK.S4.alpha_eq_of_sandwich (x := %d) (k := %d) (by norm_num) (by norm_num)]\n  norm_num\n'
                   % (n, n, n, R, n, 4 if n < 32 else 5))
        names.append('br10_alpha%d' % n)
    out.append('end Erdos64.Planar.Top.BR10\n\nend\n')
    out.extend('#print axioms Erdos64.Planar.Top.BR10.%s' % nm for nm in names)
    for s in stats:
        print('n %d leaf %s: dual leaves %d, depth %d' % s)
    if '--write' in sys.argv:
        path = '/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/Top/BR10Cert.lean'
        with open(path, 'x') as fh:
            fh.write('\n'.join(out) + '\n')
        print('written', path)


if __name__ == '__main__':
    main()
