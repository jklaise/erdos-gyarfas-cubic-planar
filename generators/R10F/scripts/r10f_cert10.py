"""R10F run 18: Lean-ready LP certificates for the Exc10 integer program at |f| = 10.

Index data per variable j (keys of the T-list at 10, plus 37 = key 1 without a 10-flank), rows in the Lean order of
R10FIP10.lean. For every leaf: exact LP (ip/lp_exact.simplex); a feasible leaf gives its optimal dual y (LP max <= 3);
an infeasible leaf gives Y = M * cap + K * (Farkas y) with comb >= g and combRhs <= 3. Leaf A-k2 is a split on x5.
Every certificate is re-checked independently (weights >= 0, comb >= g on vars, combRhs <= target).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I r10f_cert10.py
"""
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
TARGET = F(3)


def col(k):
    return {j: F(D[j][k]) for j in VARS}


PV, U, T3, S60, S6, FIVE, N3, PF, M, S3C = (col(i) for i in range(10))
G = {j: U[j] - PV[j] / 3 for j in VARS}
ROWS = {
    "cap": (PV, F(10)),
    "cntLo": (PF, F(1)),
    "cntHi": ({j: -PF[j] for j in VARS}, F(-2)),
    "mrow": (M, F(5)),
    "item1": (FIVE, F(1)),
    "s3c": ({j: S3C[j] - N3[j] + 2 * PV[j] for j in VARS}, F(20)),
    "p511": ({j: F(1 if j == 11 else 0) + 3 * F(1 if j == 5 else 0) for j in VARS}, F(3)),
    "p512": ({j: F(1 if j == 12 else 0) + 2 * F(1 if j == 5 else 0) for j in VARS}, F(2)),
    "t1": (T3, F(1)),
    "t2lo": (T3, F(2)),
    "t2hi": ({j: -T3[j] for j in VARS}, F(-2)),
    "s0": (S60, F(0)),
    "t3hi": ({j: -T3[j] for j in VARS}, F(-3)),
    "s": (S6, F(0)),
    "x3": ({j: F(1 if j == 3 else 0) for j in VARS}, F(0)),
    "x5lo": ({j: F(1 if j == 5 else 0) for j in VARS}, F(0)),     # split row: x5 <= 0
    "x5hi": ({j: F(-1 if j == 5 else 0) for j in VARS}, F(-1)),   # split row: x5 >= 1
}
BASE_A = ["cap", "cntLo", "p511", "p512", "item1", "s3c"]
BASE_B = ["cap", "cntHi", "mrow", "item1", "s3c"]
LEAVES = {
    "A1": BASE_A + ["t1"],
    "A2lo": BASE_A + ["t2lo", "t2hi", "s0", "x5lo"],
    "A2hi": BASE_A + ["t2lo", "t2hi", "s0", "x5hi"],
    "A3": BASE_A + ["t3hi", "s", "x3"],
    "B1": BASE_B + ["t1"],
    "B2": BASE_B + ["t2lo", "t2hi", "s0"],
    "B3": BASE_B + ["t3hi", "s", "x3"],
}


def check(names, y):
    assert len(y) == len(names) and all(w >= 0 for w in y)
    for j in VARS:
        comb = sum(w * ROWS[nm][0][j] for w, nm in zip(y, names))
        assert comb >= G[j], (names, j, comb, G[j])
    rhs = sum(w * ROWS[nm][1] for w, nm in zip(y, names))
    assert rhs <= TARGET, (names, rhs)
    return rhs


def cert(names):
    A = [[ROWS[nm][0][j] for j in VARS] for nm in names]
    b = [ROWS[nm][1] for nm in names]
    r = simplex([G[j] for j in VARS], A, b)
    if r["status"] == "opt":
        assert r["value"] <= TARGET, (names, r["value"])
        y = list(r["y"])
        return "opt", r["value"], y
    yf = list(r["y"])                      # Farkas: y >= 0, A^T y >= 0, b^T y < 0
    bf = sum(w * bb for w, bb in zip(yf, b))
    assert bf < 0
    ci = names.index("cap")
    Mc = max(max(G[j] / PV[j] for j in VARS), F(0))
    K = max((Mc * 10 - TARGET) / (-bf), F(0))
    y = [K * w for w in yf]
    y[ci] += Mc
    return "infeas", None, y


def lean_q(q):
    q = F(q)
    if q.denominator == 1:
        return "%d" % q.numerator
    return "%d / %d" % (q.numerator, q.denominator)


def main():
    out = {}
    for leaf, names in LEAVES.items():
        kind, val, y = cert(names)
        rhs = check(names, y)
        out[leaf] = (names, y)
        print(leaf, kind, "LP max" if kind == "opt" else "", val, "check combRhs", rhs, "rows", names,
              "y", [str(w) for w in y], flush=True)
    for leaf, (names, y) in out.items():
        print("LEAN", leaf, "[" + ", ".join(lean_q(w) for w in y) + "]")


if __name__ == "__main__":
    main()
