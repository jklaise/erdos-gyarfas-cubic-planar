"""s39 (Step 16, COMPUTED): is the named input Pts17At true with the Lean data? (read-only on CA, ip, RTS, S17R, R10F)

1. Compare CA's =F M-row data at 17 (m_coef "C" column (18), =F membership, the six-types) with the Lean tables
   keyMF, keyFN, keySix (Top/T54M18IP.lean) per name (name -> key from S17R rows17).
2. Enumerate the no-case IP at 17 (CA's build: capacity (13), =F split, M-row (18), w = 6) with the Lean values u17
   (= R10F's LC with S353 8/3, S3c 4/3, S3563 4, S63653 16/3, S53935 16/3) for the leaves F1 A, F2 A, F2 B, once with
   CA's M column and once with the Lean keyMF; apply S17R's rows (R1, R5, R35, MX) as R10F's mx_points; check that
   every survivor is one of the 120 points (T54M17Pts).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B s39_pts17check.py
"""
import json
import sys
from fractions import Fraction as F

sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/scripts")
import r10f_s17lean3 as L3  # noqa: E402

M, EP, R, RB = L3.M, L3.EP, L3.R, L3.RB
S = M.S
KMF = [0, 1, 3, 0, 3, 4, 6, 6, 5, 8, 7, 3, 4, 8, 8, 7, 7, 10, 8, 7, 7, 4, 0, 0, 8, 0, 0, 9, 8, 8, 7, 8, 9, 8, 9, 14, 0]
KFN = [0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0]
KSIX = [0] * 37
for k in (22, 23, 36):
    KSIX[k] = 1

LC = L3.lean_table()
LCp = dict(LC, S353=F(8, 3), S3c=F(4, 3), S3563=F(4), S63653=F(16, 3), S53935=F(16, 3))

print("1. M-row data, CA (name) vs Lean (key):")
diff = []
for nm in S.NAMES:
    k = R.KEY[nm]
    mc = S.m_coef("C", nm, 18)
    fn = nm not in S.NOT_F
    six = nm in M.SIGMA
    if (mc or 0) != KMF[k] or fn != bool(KFN[k]) or six != bool(KSIX[k]):
        diff.append((nm, k, mc, KMF[k], fn, KFN[k], six, KSIX[k]))
for d in diff:
    print("  DIFF %-10s key %2d: m CA %s Lean %s | =F CA %s Lean %s | six CA %s Lean %s" % d)
print("  names with a difference: %d of %d" % (len(diff), len(S.NAMES)))

ex = json.load(open("/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/wd9/r10f_s17_extra_points.json"))
P120 = [dict(x) for x in ex["C"]] + [{"S3a": 2, "S3b": 4, "T653": 1}, {"S3a": 2, "S3b": 3, "S3c": 1, "T653": 1}]
key = lambda x: tuple(sorted((k, v) for k, v in x.items() if v))  # noqa: E731
S120 = set(map(key, P120))
ORIG_M = S.m_coef


def lean_m(variant, nm, which):
    if which != 18:
        return ORIG_M(variant, nm, which)
    return KMF[R.KEY[nm]] if nm not in S.NOT_F else ORIG_M(variant, nm, which)


def run(split, branch, mfun):
    S.u_coef = L3.patched(LCp)
    S.m_coef = mfun
    try:
        mm = M.build(17, [], which=18, w=6, split=split, branch=branch, cx=True)
        rows = [(nm, {j: F(c) for j, c in co.items()}, F(b)) for (nm, (co, b)) in mm["rows"]]
        m = {"f": 17, "names": list(S.NAMES), "rows": rows, "obj": mm["obj"], "n": len(S.NAMES)}
        pts = [{k: v for k, v in p["x"].items() if v} for p in EP.enumerate_points(m, 17)["points"]]
    finally:
        S.u_coef = L3.ORIG
        S.m_coef = ORIG_M
    a = [x for x in pts if not R.rows_ok(x)]
    b = [x for x in a if RB.r1_assign(x, mx=False)]
    c = [x for x in b if RB.r1_assign(x, mx=True)]
    return pts, c


print("2. no-case IP at 17 with the Lean values (w = 6):")
tot_bad = 0
for mlabel, mfun in (("CA M", ORIG_M), ("Lean keyMF", lean_m)):
    for split, branch in (("F1", "A"), ("F2", "A"), ("F2", "B")):
        pts, surv = run(split, branch, mfun)
        bad = [x for x in surv if key(x) not in S120]
        tot_bad += len(bad)
        print("  %-10s %s %s: IP points %4d, after rows %4d, not among the 120: %d" % (mlabel, split, branch,
                                                                                      len(pts), len(surv), len(bad)))
        for x in bad[:10]:
            print("     NOT IN LIST:", x)
print("total survivors not among the 120:", tot_bad)
