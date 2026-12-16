"""R10F run 27: Lean-ready LP certificates for the size-11 integer program (BoundMidLowAt H 11).

Variables: the keys of the T-list at 11 (value-5 routes): 1, 2, 3, 4, 5, 11, 19, 21, 25, 33. Data per key (run 26):
path length pv, charge bound u = uW (t54m_table), 3-rows t3, 6-rows with no consecutive 3-row in the type s60, all
6-rows s6, 5-rows with no consecutive 3-row f50, 5-rows with at most one f51, all 5-rows f5, =P form P, text M.
Target: sum (u - pv/3) x <= 10/3 (chStar <= 4 - 11 + 11/3 + sum (u - pv/3) x).
Rows (Lean order of R10FIP11.lean): cap (pv <= 11), count (A: P <= 1; B: P >= 2 and M <= 4), the split on the
number t of 3-rows (t <= 4 by the star of five 3-faces): t = 0; t = 1: s60 = 0; t = 2: s6 = 0, f50 = 0;
t = 3: s6 = 0, f51 = 0; t = 4: s6 = 0, f5 = 0. Leaf A t = 0 is a split on x25 (<= 3 / >= 4).
A feasible leaf gives its optimal dual (LP max <= 10/3); an infeasible leaf gives Y = M * cap + K * (Farkas y).
Every certificate is re-checked (weights >= 0, comb >= g on vars, combRhs <= target).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I r10f_cert11.py
"""
import sys
from fractions import Fraction as F

sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/ip")
from lp_exact import simplex  # noqa: E402

VARS = [1, 2, 3, 4, 5, 11, 19, 21, 25, 33]
# j: (pv, u, t3, s60, s6, f50, f51, f5, P, M)
D = {
    1: (2, F(3, 2), 1, 0, 0, 0, 0, 0, 1, 1),
    2: (3, F(17, 6), 1, 0, 0, 0, 1, 1, 1, 3),
    3: (2, F(1), 0, 0, 0, 1, 1, 1, 0, 0),
    4: (4, F(10, 3), 2, 0, 0, 0, 0, 1, 1, 3),
    5: (4, F(10, 3), 1, 0, 2, 0, 0, 0, 1, 4),
    11: (3, F(2), 1, 0, 1, 0, 0, 0, 0, 0),
    19: (4, F(8, 3), 1, 0, 1, 0, 0, 0, 1, 7),
    21: (3, F(17, 6), 1, 0, 0, 0, 1, 1, 1, 4),
    25: (3, F(2), 0, 2, 2, 0, 0, 0, 0, 0),
    33: (4, F(19, 6), 1, 0, 0, 0, 1, 1, 1, 9),
}
TARGET = F(10, 3)
N = 11


def col(k):
    return {j: F(D[j][k]) for j in VARS}


PV, U, T3, S60, S6, F50, F51, F5, PF, M = (col(i) for i in range(10))
G = {j: U[j] - PV[j] / 3 for j in VARS}
NEG = lambda c: {j: -c[j] for j in VARS}  # noqa: E731
ROWS = {
    "cap": (PV, F(N)),
    "cntLo": (PF, F(1)),
    "cntHi": (NEG(PF), F(-2)),
    "mrow": (M, F(4)),
    "t0": (T3, F(0)),
    "t1lo": (T3, F(1)), "t1hi": (NEG(T3), F(-1)),
    "t2lo": (T3, F(2)), "t2hi": (NEG(T3), F(-2)),
    "t3lo": (T3, F(3)), "t3hi": (NEG(T3), F(-3)),
    "t4lo": (T3, F(4)), "t4hi": (NEG(T3), F(-4)),
    "s60": (S60, F(0)), "s6": (S6, F(0)),
    "f50": (F50, F(0)), "f51": (F51, F(0)), "f5": (F5, F(0)),
    "x25lo": ({j: F(1 if j == 25 else 0) for j in VARS}, F(3)),
    "x25hi": ({j: F(-1 if j == 25 else 0) for j in VARS}, F(-4)),
}
BA = ["cap", "cntLo"]
BB = ["cap", "cntHi", "mrow"]
TT = {0: ["t0"], 1: ["t1lo", "t1hi", "s60"], 2: ["t2lo", "t2hi", "s6", "f50"], 3: ["t3lo", "t3hi", "s6", "f51"],
      4: ["t4lo", "t4hi", "s6", "f5"]}
LEAVES = {}
for t in range(5):
    LEAVES["A%d" % t] = BA + TT[t]
    LEAVES["B%d" % t] = BB + TT[t]
SPLIT = {"A0": ("x25lo", "x25hi")}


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
        if r["value"] > TARGET:
            return "above", r["value"], None
        return "opt", r["value"], list(r["y"])
    yf = list(r["y"])                      # Farkas: y >= 0, A^T y >= 0, b^T y < 0
    bf = sum(w * bb for w, bb in zip(yf, b))
    assert bf < 0
    ci = names.index("cap")
    Mc = max(max(G[j] / PV[j] for j in VARS), F(0))
    K = max((Mc * N - TARGET) / (-bf), F(0))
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
        if kind == "above":
            assert leaf in SPLIT, (leaf, val)
            lo, hi = SPLIT[leaf]
            subs = []
            for extra in (lo, hi):
                nm2 = names + [extra]
                k2, v2, y2 = cert(nm2)
                assert k2 != "above", (leaf, extra, v2)
                rhs = check(nm2, y2)
                subs.append((extra, k2, v2, rhs, y2))
                print(leaf, "+", extra, k2, "LP max" if k2 == "opt" else "", v2, "check combRhs", rhs, "y",
                      [str(w) for w in y2], flush=True)
            out[leaf] = ("split", names, subs)
            print(leaf, "LP max", val, "> target: split on x25", flush=True)
            continue
        rhs = check(names, y)
        out[leaf] = ("dual", names, y)
        print(leaf, kind, "LP max" if kind == "opt" else "", val, "check combRhs", rhs, "rows", names,
              "y", [str(w) for w in y], flush=True)
    for leaf, rec in out.items():
        if rec[0] == "dual":
            print("LEAN", leaf, ".dual [" + ", ".join(lean_q(w) for w in rec[2]) + "]")
        else:
            subs = rec[2]
            print("LEAN", leaf, ".split x25form 3 (.dual [" + ", ".join(lean_q(w) for w in subs[0][4]) +
                  "]) (.dual [" + ", ".join(lean_q(w) for w in subs[1][4]) + "])")


if __name__ == "__main__":
    main()
