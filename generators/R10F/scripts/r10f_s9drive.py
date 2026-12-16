"""R10F run 70 (Step 8): the per-key chf bound of T54M's local driver at a face of length 9 (COMPUTED).

Copy of T54M's s24_ten.py model (read-only data: T54M/scripts/datw.txt): per path vertex the own amount (ownBd, valid
for receivers >= 9) plus the link (lkBd, Rule 8, receivers >= 9; key 36 with T54M's link cap 2/3 at the middle spoke),
per path edge the 3-row amount and the 5-row amount (d5Bd). Only the 3-row amount changes at 9 (Lean T3 at p = 9,
HK/S5/Three3.lean): T3Bd9 = 1/6 at (5 or 6, >= 11), 2/3 at (6, 6), else 0 (Rule 4 never sends to a 9-face; Rule 5(a)
and 6(a) send 1/6; Rule 7(b) sends 2/3). Max over the end classes AllowW (flank lengths 3..11, clamped), against u9.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I r10f_s9drive.py DATW
"""
import sys
from fractions import Fraction as F

DAT = sys.argv[1]


def cl(x):
    return min(x, 11)


def ownBd(a, b):
    if (a == 3 and b >= 9) or (b == 3 and a >= 9):
        return F(1, 2)
    if (a == 3 and b == 6) or (b == 3 and a == 6):
        return F(2, 3)
    if (a == 3 and b == 5) or (b == 3 and a == 5):
        return F(1)
    return F(1, 3)


def T3Bd9(q, r):
    if ((q in (5, 6)) and r >= 11) or ((r in (5, 6)) and q >= 11):
        return F(1, 6)
    if q == 6 and r == 6:
        return F(2, 3)
    return F(0)


def d5Bd(a, b, o):
    if a == 3 or b == 3:
        return F(0)
    if a != 6 or b != 6 or o:
        return F(1, 3)
    return F(2, 3)


def lkBd(fr, a, b):
    return F(0) if fr else (F(1) if a == 6 and b == 6 else F(0))


def g(l, i, d):
    return l[i] if 0 <= i < len(l) else d


def eSz(rs, p, xk, j):
    return cl(g(rs, j, 0)) if j + 1 < p else xk


def bSz(rs, p, x0, xk, i):
    return x0 if i == 0 else eSz(rs, p, xk, i - 1)


def midW(wn, i):
    return (i >= 1 and g(wn, i - 1, False)) or (i >= 2 and g(wn, i - 2, False))


def vBd(rs, p, sf, wn, x0, xk, i, lc):
    own = F(2, 3) if midW(wn, i) else ownBd(eSz(rs, p, xk, i), bSz(rs, p, x0, xk, i))
    return own + min(lkBd(g(sf, i, False), bSz(rs, p, x0, xk, i), eSz(rs, p, xk, i)), lc(i))


def eBd(rs, p, o4, x0, xk, k, r5=()):
    if g(rs, k, 0) == 3:
        q, r = bSz(rs, p, x0, xk, k), eSz(rs, p, xk, k + 1)
        if g(r5, k, False) and ((q == 5 and r >= 11) or (r == 5 and q >= 11)):
            return F(0)
        return T3Bd9(q, r)
    if g(rs, k, 0) == 5:
        return d5Bd(bSz(rs, p, x0, xk, k), eSz(rs, p, xk, k + 1), g(o4, k, False))
    return F(0)


def tab(rs, sf, o4, wn, x0, xk, lc, r5=()):
    p = len(rs) + 1
    return (sum(vBd(rs, p, sf, wn, x0, xk, i, lc) for i in range(p)) +
            sum(eBd(rs, p, o4, x0, xk, k, r5) for k in range(p - 1)))


def allowP(rs, w0, wk, x0, xk):
    L = len(rs)
    return ((not g(w0, 0, False) or x0 != 3) and (not g(w0, 1, False) or x0 != 5) and
            (not g(w0, 2, False) or g(rs, 0, 0) != 3 or x0 != 6) and
            (not g(w0, 3, False) or g(rs, 0, 0) != 3 or g(rs, 1, 0) != 6 or x0 != 9) and
            (not g(w0, 4, False) or x0 != 10) and
            (not g(wk, 0, False) or xk != 3) and (not g(wk, 1, False) or xk != 5) and
            (not g(wk, 2, False) or g(rs, L - 1, 0) != 3 or xk != 6) and
            (not g(wk, 3, False) or g(rs, L - 1, 0) != 3 or g(rs, L - 2, 0) != 6 or xk != 9) and
            (not g(wk, 4, False) or xk != 10))


def allowW(rs, wn, w0, wk, x0, xk):
    if not allowP(rs, w0, wk, x0, xk):
        return False
    p = len(rs) + 1
    for s in range(len(rs)):
        if g(wn, s, False) and bSz(rs, p, x0, xk, s) == 9 and eSz(rs, p, xk, s + 3) == 9:
            return False
    return True


def parse(line):
    key, rest = line.split(" ", 1)
    lists, cur, depth = [], "", 0
    for ch in rest:
        if ch == "[":
            depth += 1
            cur = ""
        elif ch == "]":
            depth -= 1
            lists.append(cur)
        elif depth:
            cur += ch
    out = []
    for s in lists:
        items = [t.strip() for t in s.split(",") if t.strip()]
        out.append([int(t) if t.isdigit() else t == "true" for t in items])
    return key, out


U9 = {1: F(1), 2: F(2), 3: F(1), 4: F(7, 3), 5: F(8, 3), 7: F(3), 8: F(10, 3), 11: F(5, 3), 12: F(7, 3), 21: F(2),
      22: F(2), 36: F(5, 3)}

data = {}
for line in open(DAT):
    line = line.strip()
    if line:
        k, v = parse(line)
        data[k] = v

allok = True
for key in sorted(U9):
    for o in "ft":
        rs, sf, o4, wn, w0, wk = data["%d%s" % (key, o)]
        lc = (lambda i: F(2, 3) if i == 1 else F(1)) if key == 36 else (lambda i: F(1))
        pts = [(a, b) for a in range(3, 12) for b in range(3, 12) if allowW(rs, wn, w0, wk, a, b)]
        m = max((tab(rs, sf, o4, wn, a, b, lc), a, b) for a, b in pts)
        worst = sorted(((tab(rs, sf, o4, wn, a, b, lc), a, b) for a, b in pts), reverse=True)[:3]
        ok = m[0] <= U9[key]
        allok &= ok
        print("%d%s rows %s: max %s at flanks %s, u9 %s %s; top %s" % (
            key, o, rs, m[0], (m[1], m[2]), U9[key], "OK" if ok else "OVER",
            [(str(t), a, b) for t, a, b in worst]))
print("ALL REACHED" if allok else "SOME OVER")
# Rule 5(b) ON at both 3-rows of S353 (each is the third 3-face of the other: it touches the 5-row and f)
for o in "ft":
    rs, sf, o4, wn, w0, wk = data["4%s" % o]
    pts = [(a, b) for a in range(3, 12) for b in range(3, 12) if allowW(rs, wn, w0, wk, a, b)]
    m = max((tab(rs, sf, o4, wn, a, b, lambda i: F(1), [True, False, True]), a, b) for a, b in pts)
    print("4%s with Rule 5(b) ON at both 3-rows: max %s at %s, u9 7/3 %s" % (o, m[0], (m[1], m[2]), "OK" if m[0] <= F(7, 3) else "OVER"))
