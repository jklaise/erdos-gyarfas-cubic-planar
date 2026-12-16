"""R10F run 44: Lean-ready certificates of the zero-threshold size-10 program (R10FIP10z.lean).

Leaves = the seven leaves of R10FIP10b.lean (Lean row order) with the row x35R (x3 + x5 <= 1) appended; target 8/3
(chStar <= sum g - 8/3). Data as r10f_cert10.py. At each node: exact LP (ip/lp_exact.simplex); feasible with
max <= 8/3: its dual; infeasible: Y = Mc * cap + K * (Farkas y); max > 8/3: branch on the first fractional
variable j (Cert.split (vform j) k lo hi: lo adds sum x_j <= k, hi adds -sum x_j <= -(k+1)). Every leaf certificate
is re-checked (weights >= 0, comb >= g on all variables, rhs <= 8/3). Prints Lean Cert terms.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I r10f_cert10z.py
"""
import math
import sys
from fractions import Fraction as F

sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/ip")
from lp_exact import simplex  # noqa: E402

VARS = [1, 2, 3, 4, 5, 8, 11, 12, 21, 26, 37]
# j: (pv, u, t3, s60, s6, five, n3, P, M, s3c)
D = {
    1: (2, F(4, 3), 1, 0, 0, 0, 0, 1, 1, 1),
    37: (2, F(6, 5), 1, 0, 0, 0, 0, 1, 1, 0),
    2: (3, F(7, 3), 1, 0, 0, 1, 1, 1, 3, 0),
    3: (2, F(1), 0, 0, 0, 1, 2, 0, 0, 0),
    4: (4, F(8, 3), 2, 0, 0, 1, 0, 1, 3, 0),
    5: (4, F(10, 3), 1, 0, 2, 0, 2, 1, 4, 0),
    8: (5, F(4), 2, 0, 1, 1, 0, 1, 5, 0),
    11: (3, F(2), 1, 0, 1, 0, 1, 0, 0, 0),
    12: (4, F(8, 3), 1, 0, 1, 1, 1, 0, 0, 0),
    21: (3, F(8, 3), 1, 0, 0, 1, 1, 1, 4, 0),
    26: (4, F(2), 0, 2, 2, 1, 2, 0, 0, 0),
}
TARGET = F(8, 3)


def col(k):
    return {j: F(D[j][k]) for j in VARS}


PV, U, T3, S60, S6, FIVE, N3, PF, M, S3C = (col(i) for i in range(10))
G = {j: U[j] - PV[j] / 3 for j in VARS}
NEG = lambda c: {j: -c[j] for j in VARS}  # noqa: E731
IND = lambda js: {j: F(1 if j in js else 0) for j in VARS}  # noqa: E731
ROWS = {
    "capR": (PV, F(10)), "cntLoR": (PF, F(1)), "cntHiR": (NEG(PF), F(-2)), "mrowR": (M, F(5)),
    "item1R": (FIVE, F(1)),
    "p511R": ({j: F(1 if j == 11 else 0) + 3 * F(1 if j == 5 else 0) for j in VARS}, F(3)),
    "p512R": ({j: F(1 if j == 12 else 0) + 2 * F(1 if j == 5 else 0) for j in VARS}, F(2)),
    "t1R": (T3, F(1)), "t2loR": (T3, F(2)), "t2hiR": (NEG(T3), F(-2)), "s0R": (S60, F(0)),
    "t3hiR": (NEG(T3), F(-3)), "sR": (S6, F(0)), "x3R": (IND([3]), F(0)), "t4loR": (T3, F(4)),
    "t5hiR": (NEG(T3), F(-5)), "xs3cR": (S3C, F(0)), "x35R": (IND([3, 5]), F(1)),
}
LEAVES = {
    "A1": ["capR", "cntLoR", "p511R", "p512R", "item1R", "t1R", "x35R"],
    "A2": ["capR", "cntLoR", "p511R", "p512R", "item1R", "t2loR", "t2hiR", "s0R", "x35R"],
    "A3": ["capR", "cntLoR", "p511R", "p512R", "item1R", "t3hiR", "sR", "x3R", "x35R"],
    "B1": ["capR", "cntHiR", "mrowR", "item1R", "t1R", "x35R"],
    "B2": ["capR", "cntHiR", "mrowR", "item1R", "t2loR", "t2hiR", "s0R", "x35R"],
    "B3a": ["capR", "cntHiR", "mrowR", "item1R", "t3hiR", "t4loR", "sR", "x3R", "x35R"],
    "B3b": ["capR", "cntHiR", "mrowR", "item1R", "t5hiR", "sR", "x3R", "xs3cR", "x35R"],
}


def lq(q):
    q = F(q)
    return "%d" % q.numerator if q.denominator == 1 else "%d / %d" % (q.numerator, q.denominator)


def check(rows, y):
    assert len(y) == len(rows) and all(w >= 0 for w in y)
    for j in VARS:
        comb = sum(w * r[0][j] for w, r in zip(y, rows))
        assert comb >= G[j], (j, comb, G[j])
    rhs = sum(w * r[1] for w, r in zip(y, rows))
    assert rhs <= TARGET, rhs
    return rhs


STATS = {"nodes": 0, "dual": 0, "farkas": 0}


def node(rows, depth):
    STATS["nodes"] += 1
    A = [[r[0][j] for j in VARS] for r in rows]
    b = [r[1] for r in rows]
    r = simplex([G[j] for j in VARS], A, b)
    if r["status"] == "opt" and r["value"] <= TARGET:
        y = list(r["y"])
        check(rows, y)
        STATS["dual"] += 1
        return "(.dual [%s])" % ", ".join(lq(w) for w in y)
    if r["status"] != "opt":
        yf = list(r["y"])
        bf = sum(w * bb for w, bb in zip(yf, b))
        assert bf < 0
        Mc = max(max(G[j] / PV[j] for j in VARS), F(0))
        K = max((Mc * 10 - TARGET) / (-bf), F(0))
        y = [K * w for w in yf]
        y[0] += Mc
        check(rows, y)
        STATS["farkas"] += 1
        return "(.dual [%s])" % ", ".join(lq(w) for w in y)
    xs = r["x"]
    fr = [i for i in range(len(VARS)) if xs[i].denominator != 1]
    assert fr, ("integer point above target", {VARS[i]: str(xs[i]) for i in range(len(VARS)) if xs[i]})
    i = fr[0]
    j = VARS[i]
    k = math.floor(xs[i])
    lo = rows + [({jj: F(1 if jj == j else 0) for jj in VARS}, F(k))]
    hi = rows + [({jj: F(-1 if jj == j else 0) for jj in VARS}, F(-(k + 1)))]
    return "(.split (vform %d) %d %s %s)" % (j, k, node(lo, depth + 1), node(hi, depth + 1))


def main():
    for leaf, names in LEAVES.items():
        STATS.update({"nodes": 0, "dual": 0, "farkas": 0})
        rows = [ROWS[nm] for nm in names]
        c = node(rows, 0)
        if c.startswith("(") and c.endswith(")"):
            c = c[1:-1]
        print("LEAF", leaf, dict(STATS), flush=True)
        print("LEAN", leaf, c, flush=True)


if __name__ == "__main__":
    main()
