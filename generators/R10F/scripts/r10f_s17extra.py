"""R10F Step 12 (run 93): the extra points of CA's =F model at w = 6 (F2 A, which 18, cx) with T54M's table LC.

Points after R1 + R5 + R35 + MX (S17R rows) for the tables C (CA variant C), LC and LC + K10-9 (functions of
r10f_s17lean3.py, run 91). Writes wd9/r10f_s17_extra_points.json: the 118 C points, the LC points not in C (with a
flag "lk" if the point is also an LC + K10-9 point), and a census of the cluster classes (type key from S17R's
R.KEY; classes that S17B's CLASS_KEY does not know; contact types 24, 26, 27).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_s17extra.py
"""
import collections
import json
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import r10f_s17lean3 as L3  # noqa: E402

W = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/"
S17B_KNOWN = {"S3a", "S3b", "S3c", "S35a", "S35b", "S5", "S35C", "S353", "S636", "S6365", "S3563", "S63653", "S36",
              "S53935", "T66566"}
CONTACT_KEYS = {24, 26, 27}


def mx_points(tab, w=6):
    M = L3.M
    M.S.u_coef = L3.patched(tab)
    mm = M.build(17, [], which=18, w=w, split="F2", branch="A", cx=True)
    rows = [(nm, {j: F(c) for j, c in co.items()}, F(b)) for (nm, (co, b)) in mm["rows"]]
    m = {"f": 17, "names": list(M.S.NAMES), "rows": rows, "obj": mm["obj"], "n": len(M.S.NAMES)}
    pts = [{k: v for k, v in p["x"].items() if v} for p in L3.EP.enumerate_points(m, 17)["points"]]
    M.S.u_coef = L3.ORIG
    a = [x for x in pts if not L3.R.rows_ok(x)]
    b = [x for x in a if L3.RB.r1_assign(x, mx=False)]
    c = [x for x in b if L3.RB.r1_assign(x, mx=True)]
    return c


def main():
    ca = {nm: F(L3.ORIG("C", nm)) for nm in L3.M.S.NAMES}
    LC = L3.lean_table()
    LK = dict(LC, S63653=F(16, 3))
    key = lambda x: tuple(sorted(x.items()))  # noqa: E731
    pc = mx_points(ca)
    plc = mx_points(LC)
    plk = mx_points(LK)
    sc = set(map(key, pc))
    slk = set(map(key, plk))
    extra = [x for x in plc if key(x) not in sc]
    print("C %d, LC %d, LC+K10-9 %d; extra (LC not C) %d, of them in LC+K10-9 %d; C subset of LC: %s; LK subset of LC: %s"
          % (len(pc), len(plc), len(plk), len(extra), sum(1 for x in extra if key(x) in slk),
             sc <= set(map(key, plc)), slk <= set(map(key, plc))), flush=True)
    cls = collections.Counter()
    for x in extra:
        for nm in x:
            cls[nm] += 1
    unknown = sorted(nm for nm in cls if nm not in S17B_KNOWN)
    print("classes in the extra points (name: points):", dict(sorted(cls.items())), flush=True)
    print("classes unknown to S17B CLASS_KEY (name: key):", {nm: L3.R.KEY[nm] for nm in unknown}, flush=True)
    contact = [x for x in extra if any(L3.R.KEY[nm] in CONTACT_KEYS for nm in x)]
    print("extra points with a contact type (keys 24, 26, 27):", len(contact),
          collections.Counter(nm for x in contact for nm in x if L3.R.KEY[nm] in CONTACT_KEYS), flush=True)
    out = {"C": pc, "extra": [{"x": x, "lk": key(x) in slk} for x in extra],
           "class_key": {nm: L3.R.KEY[nm] for nm in cls}, "unknown": unknown}
    json.dump(out, open(W + "wd9/r10f_s17_extra_points.json", "w"), indent=1)


if __name__ == "__main__":
    main()
