"""T54M H8: the generic window table tabW (mirror of the planned Lean driver) and the certificates.

Driver model (Lean `T54M` files, to be written to match exactly):
  vertex i: (if midW wn i then 2/3 else ownBd (eSz i) (bSz i)) + lkBd (sf i) (bSz i) (eSz i)
  edge k:   3-row: (if triW wn k then T3W else T3Bd) (bSz k) (eSz (k+1)); 5-row: d5Bd (bSz k) (eSz (k+1)) (o4 k)
  allowed end lengths: AllowP (L72) and, for every window middle m: not (bSz (m-1) = 9 and eSz (m+2) = 9).
Window flags wn[m] = rows m-1, m, m+1 are 3, 5, 3.
Output: per key tabW (max of both orientations), the table per n (key 2 at n = 20 = 8/3), the IP/LP check, and the
certificates (LP dual or branch and bound) for both leaves at each n, as Lean text (wd/s5_certs.lean.txt)."""
import sys
from fractions import Fraction as F

sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10D")
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/L72/scripts")
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/T54M/scripts")
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/ip")
import gen_keys as G  # noqa: E402
from types_parse import oriented_types  # noqa: E402
from lp_exact import simplex  # noqa: E402
import s0_t54m as S  # noqa: E402

KS = list(range(1, 37))
NS = (20, 21, 22, 23, 24)


def wflags(rs):
    return [(1 <= m <= len(rs) - 2 and rs[m - 1] == 3 and rs[m] == 5 and rs[m + 1] == 3) for m in range(len(rs))]


def midW(wn, i):
    return G.getD(wn, i, False) or (i >= 1 and G.getD(wn, i - 1, False))


def triW(wn, k):
    return G.getD(wn, k + 1, False) or (k >= 1 and G.getD(wn, k - 1, False))


def T3W(q, r):
    if (q == 5 and 10 <= r) or (r == 5 and 10 <= q):
        return F(1, 6)
    if (q == 5 and r == 9) or (q == 9 and r == 5):
        return F(5, 6)
    return G.T3Bd(q, r)


def tabW(rs, p, sf, o4, wn, x0, xk):
    v = F(0)
    for i in range(p):
        a, b = G.eSz(rs, p, xk, i), G.bSz(rs, p, x0, xk, i)
        v += (F(2, 3) if midW(wn, i) else G.ownBd(a, b)) + G.lkBd(G.getD(sf, i, False), b, a)
    for k in range(p - 1):
        r = G.getD(rs, k, 0)
        q1, q2 = G.bSz(rs, p, x0, xk, k), G.eSz(rs, p, xk, k + 1)
        if r == 3:
            v += T3W(q1, q2) if triW(wn, k) else G.T3Bd(q1, q2)
        elif r == 5:
            v += G.d5Bd(q1, q2, G.getD(o4, k, False))
    return v


def allowW(rs, p, wn, w0, wk, x0, xk):
    if not G.allowP(rs, w0, wk, x0, xk):
        return False
    for m in range(len(rs)):
        if G.getD(wn, m, False):
            if G.bSz(rs, p, x0, xk, m - 1) == 9 and G.eSz(rs, p, xk, m + 2) == 9:
                return False
    return True


def worstW(t):
    rs, sf, o4, w0, wk = G.data(t, False)
    p = len(rs) + 1
    wn = wflags(rs)
    best = None
    for a in range(3, 12):
        for b in range(3, 12):
            if allowW(rs, p, wn, w0, wk, a, b):
                v = tabW(rs, p, sf, o4, wn, a, b)
                if best is None or v > best[0]:
                    best = (v, a, b)
    return best, (rs, sf, o4, wn, w0, wk)


def keytable():
    T = {d['key']: d for d in oriented_types()}
    u, data = {}, {}
    for k in KS:
        r = [worstW(T['hk%02d%s' % (k, m)]) for m in ('', 'm')]
        u[k] = max(r[0][0][0], r[1][0][0])
        data[k] = r
    return u, data


def table_n(u, n):
    t = dict(u)
    if n == 20:
        t[2] = F(8, 3)
    return t


def rows(n, leaf):
    A, b = [[F(S.P[k]) for k in KS]], [F(n)]
    if leaf == "A":
        A.append([F(1) if S.isP[k] else F(0) for k in KS]); b.append(F(1))
    else:
        A.append([F(-1) if S.isP[k] else F(0) for k in KS]); b.append(F(-2))
        A.append([F(S.Mk[k]) for k in KS]); b.append(F(S.alpha(n) - n - 1))
    return A, b


def cert(n, u, A, b, depth=0):
    """Branch and bound: returns a nested tuple ('dual', y) or ('split', j, k, lo, hi)."""
    target = F(n) - 4 - F(n, 3)
    g = [u[k] - F(S.P[k], 3) for k in KS]
    r = simplex(g, A, b)
    if r["status"] == "infeas":
        yF = r["y"]
        bty = sum(yi * bi for yi, bi in zip(yF, b))
        assert bty < 0
        W = max(max(gj / F(S.P[k]) for gj, k in zip(g, KS)), F(0))
        t = (F(n) * W - target) / (-bty)
        if t < 0:
            t = F(0)
        y = [t * yi for yi in yF]
        y[0] += W
        return ('dual', y)
    if r["value"] <= target:
        return ('dual', r["y"])
    assert depth < 12, "B&B too deep"
    x = r["x"]
    frac = [(j, x[j]) for j in range(len(KS)) if x[j].denominator != 1]
    assert frac, "integral LP optimum above target: IP fails"
    j, xj = max(frac, key=lambda t: (g[t[0]], t[1]))
    k0 = xj.numerator // xj.denominator
    lo_row = [F(1) if jj == j else F(0) for jj in range(len(KS))]
    hi_row = [F(-1) if jj == j else F(0) for jj in range(len(KS))]
    lo = cert(n, u, A + [lo_row], b + [F(k0)], depth + 1)
    hi = cert(n, u, A + [hi_row], b + [F(-(k0 + 1))], depth + 1)
    return ('split', KS[j], k0, lo, hi)


def fq(x):
    return str(x.numerator) if x.denominator == 1 else "%d / %d" % (x.numerator, x.denominator)


def lean_cert(c):
    if c[0] == 'dual':
        return ".dual [%s]" % ", ".join(fq(y) for y in c[1])
    _, j, k0, lo, hi = c
    return ".split (fun j => if j = %d then 1 else 0) %d (%s) (%s)" % (j, k0, lean_cert(lo), lean_cert(hi))


def count_leaves(c):
    return 1 if c[0] == 'dual' else count_leaves(c[3]) + count_leaves(c[4])


def main():
    u, data = keytable()
    print("key tabW t54max (worst plain @x0,xk ; mirror @x0,xk)")
    for k in KS:
        (wa, da), (wb, db) = data[k]
        flag = "" if u[k] <= S.t54[k] else " OVER"
        print("%2d %6s %6s (%s @%d,%d ; %s @%d,%d) wn %s%s" % (k, u[k], S.t54[k], wa[0], wa[1], wa[2], wb[0], wb[1],
                                                         wb[2], [int(x) for x in da[3]], flag))
    out = []
    for n in NS:
        t = table_n(u, n)
        target = F(n) - 4 - F(n, 3)
        for leaf in ("A", "B"):
            iv = S.ip_val(n, KS, t, leaf)
            A, b = rows(n, leaf)
            c = cert(n, t, A, b)
            print("n=%d leaf %s: IP %s target %s slack %s; cert leaves %d" % (n, leaf, iv, target,
                                                                         target - iv, count_leaves(c)))
            out.append("-- n = %d leaf %s\n%s" % (n, leaf, lean_cert(c)))
    open("/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/T54M/wd/s5_certs.lean.txt", "w").write(
        "\n".join(out) + "\n")
    print("table (index = key):", "[0, " + ", ".join(fq(u[k]) for k in KS) + "]")


if __name__ == '__main__':
    main()
