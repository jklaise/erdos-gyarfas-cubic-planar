"""R10F Step 10 (run 84): the configurations of a key-10 cluster (6,3,6,5,3) on a 17-face and candidate local lemmas.

1. Value per configuration with T54M's local tables at |f| >= 11 (the model of T54M/scripts/s24_ten.py, the data of
   key 10 in datw.txt, the flags of T54MK10: Rule 4(b) and Rule 5(b) off at the end 3-row T2): per flank pair
   (x0 = face before the 6-row A, xk = face beyond the end 3-row T2), allowed by AllowW, the own amounts of the six path
   vertices, the 3-rows T1 (Rule 7(a)), T2 (T3Y), the 5-row F (d5Bd). Prints the value classes.
2. Candidate 2^m-cycle trees at |f| = 17 with the flank faces: leaves among the rows A(6), T1(3), C(6), F(5), T2(3)
   at positions 0..4 and the flank faces x0 (position -1), xk (position 5), pairwise non-adjacent, sum(|L| - 2) = 15.
   Adjacent: consecutive positions; A-C (apex of T1); F-xk (apex of T2). Non-consecutive pairs: SAFE if one face is a
   3-face (tri_adj_pos) or |a| + |b| - 2 is a power of 2 (pair rule); else POCKET (needs a pocket lemma, OPEN).
   For each flank pair (sizes 3..20): does a SAFE (or a POCKET) star exist?
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_k10cfg.py
"""
import itertools
from fractions import Fraction as F


def ownBd(a, b):
    if (a == 3 and b >= 9) or (b == 3 and a >= 9):
        return F(1, 2)
    if (a == 3 and b == 6) or (b == 3 and a == 6):
        return F(2, 3)
    if (a == 3 and b == 5) or (b == 3 and a == 5):
        return F(1)
    return F(1, 3)


def T3Bd(q, r):
    if (q >= 11 and r >= 11) or (q == 10 and r == 10):
        return F(1, 3)
    if (q == 10 and r >= 11) or (r == 10 and q >= 11):
        return F(2, 5)
    if (q == 9 and r >= 11) or (r == 9 and q >= 11):
        return F(1, 2)
    if (q == 5 and r >= 10) or (r == 5 and q >= 10):
        return F(5, 6)
    if (q == 5 and r == 9) or (q == 9 and r == 5):
        return F(1)
    if (q == 6 and r == 9) or (q == 9 and r == 6):
        return F(5, 6)
    if (q == 6 and r >= 10) or (r == 6 and q >= 10):
        return F(1, 2)
    if q == 6 and r == 6:
        return F(4, 3)
    return F(0)


def T3W5(q, r):
    return F(5, 6) if (q == 5 and r == 9) or (q == 9 and r == 5) else T3Bd(q, r)


def T3Y(b4, b5, q, r):
    if b4 and ((q == 5 and r >= 10) or (r == 5 and q >= 10)):
        return F(1, 2)
    return T3W5(q, r) if b5 else T3Bd(q, r)


def value(x0, xk):
    """Key 10 plain [6,3,6,5,3]; flags r4 = r5 = row 4; sf all true (no link); o4 all true; no window."""
    c = lambda x: min(x, 11)  # noqa: E731
    sizes = [c(x0), 6, 3, 6, 5, 3, c(xk)]      # faces before/after the path vertices
    own = sum(ownBd(sizes[i + 1], sizes[i]) for i in range(6))
    t1 = T3Bd(6, 6)
    t2 = T3Y(True, True, 5, c(xk))
    f5 = F(0)                                   # d5Bd(6, 3, o) = 0 (a 3-face neighbour)
    return own + t1 + t2 + f5


def allowed(x0, xk):
    # w0 = [true, true, false, true, false], wk = [false, true, true, true, false] (datw 10f), as AllowP
    if x0 in (3, 5):
        return False
    if xk == 5:
        return False
    if xk == 6:              # rs[L-1] = 3 and xk = 6 (a (3,6) end extends the cluster)
        return False
    return True


def pow2(n):
    return n in (4, 8, 16, 32, 64, 128)


def stars(x0, xk):
    faces = [("x0", -1, x0), ("A", 0, 6), ("T1", 1, 3), ("C", 2, 6), ("F", 3, 5), ("T2", 4, 3), ("xk", 5, xk)]
    adj = {frozenset(("A", "C")), frozenset(("F", "xk"))}

    def rel(a, b):
        if abs(a[1] - b[1]) == 1 or frozenset((a[0], b[0])) in adj:
            return "ADJ"
        if a[2] == 3 or b[2] == 3 or pow2(a[2] + b[2] - 2):
            return "SAFE"
        return "POCKET"
    best = None
    for k in range(1, 8):
        for S in itertools.combinations(faces, k):
            if sum(s[2] - 2 for s in S) != 15:
                continue
            rels = [rel(a, b) for a, b in itertools.combinations(S, 2)]
            if "ADJ" in rels:
                continue
            kind = "POCKET" if "POCKET" in rels else "SAFE"
            if best is None or kind == "SAFE":
                best = (kind, [s[0] for s in S])
            if kind == "SAFE":
                return best
    return best


def main():
    vals = {}
    for x0 in range(3, 21):
        for xk in range(3, 21):
            if allowed(x0, xk):
                vals[(x0, xk)] = value(x0, xk)
    byv = {}
    for k, v in vals.items():
        byv.setdefault(v, set()).add(k[1] if k[1] < 11 else ">=11")
    print("key-10 value by the face xk beyond the end 3-row (any allowed x0):",
          {str(v): sorted(map(str, s)) for v, s in sorted(byv.items())})
    top = [k for k, v in vals.items() if v >= F(16, 3)]
    print("configurations at >= 16/3:", len(top), "of", len(vals))
    safe = [k for k in top if (stars(*k) or ("", []))[0] == "SAFE"]
    pocket = [k for k in top if (stars(*k) or ("", []))[0] == "POCKET"]
    none = [k for k in top if stars(*k) is None]
    print("  killed by a SAFE star: %d; only by a POCKET star: %d; by no star: %d" % (len(safe), len(pocket), len(none)))
    print("  SAFE examples:", [(k, stars(*k)) for k in safe[:4]])
    print("  POCKET examples:", [(k, stars(*k)) for k in pocket[:4]])
    print("  no-star examples:", none[:12])
    print("  smallest value among the configurations that no SAFE star kills:",
          max((vals[k] for k in vals if (stars(*k) or ("", []))[0] != "SAFE"), default=None), "(max, not min)")


if __name__ == "__main__":
    main()
