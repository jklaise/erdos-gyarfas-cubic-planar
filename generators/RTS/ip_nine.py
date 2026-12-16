"""RTS: integer programs at 18 and 19 with the 9-face rows of the cycle argument (proof attempt, task 5).

Model: CA's corrected IP (CA/ca_model.py, read only) with NO case row of [HK] 5.8.
  19: P-split with the M-row (17), w = 6 (CA's corrected form at 19..71); leaves P1, P2 A, P2 B.
      Rows tested: none; (23) S35a <= 1; (23') S35a <= 2 (the attempt: three S35a clusters give a 32-cycle).
  18: F-split with the M-row (18) (CA corr at 17/18), w = 6 and w = 0; leaves F1, F2 A, F2 B.
      Rows tested: none; R9: at most one 9-face neighbour of f (item22_one on the 3-tree g1 - f - g2: 18 + 9 + 9 = 36,
      and not_faceAdj_of_sum when g1 ~ g2: 9 + 9 - 2 = 16). As IP rows:
        R9a: sum_X c9(X) x_X <= 1   (c9 = number of 9-faces in the chain of type X; SBIG has 2)
        R9c: S3a + S35a + sum_X c9(X) x_X <= 2   (each S3a / S35a 3-face is next to a 9-face neighbour; that 9-face
             has two sides; a chain 9-face has at least one side inside its own cluster)
Output: number of integer points above the bound (CA's exact enumerator), max total, and CA's B&B node count.
"""
import sys
from fractions import Fraction as F

CA = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/CA"
sys.path.insert(0, CA)
import ca_model as M  # noqa: E402
import enum_points as EP  # noqa: E402

S = M.S
NAMES = list(S.NAMES)
C9 = {"S9353": 1, "S393953": 1, "S39335": 1, "S53935": 1, "S9335C": 1, "S39335C": 1, "S5935C": 1, "S539335C": 1,
      "S5C39335C": 1, "S95C3": 1, "S395C3": 1, "S936": 1, "S3936": 1, "SBIG": 2}


def extra_rows(tag):
    rows = []
    if tag == "(23)":
        rows.append(("(23)", M.to_row({"S35a": 1}, 1)))
    if tag == "(23')":
        rows.append(("(23')", M.to_row({"S35a": 1}, 2)))
    if tag == "R9":
        rows.append(("R9a", M.to_row(dict(C9), 1)))
        d = dict(C9)
        d["S3a"] = 1
        d["S35a"] = 1
        rows.append(("R9c", M.to_row(d, 2)))
    return rows


def run(f, which, split, branch, w, tag):
    mm = M.build(f, [], which=which, w=w, split=split, branch=branch, cx=True)
    mm["rows"] = mm["rows"] + extra_rows(tag)
    rows = [(nm, {j: F(c) for j, c in co.items()}, F(b)) for (nm, (co, b)) in mm["rows"]]
    model = {"f": f, "names": NAMES, "rows": rows, "obj": mm["obj"], "n": len(NAMES)}
    res = EP.enumerate_points(model, f)
    pts = res["points"]
    mx = max((F(p["total"]) for p in pts), default=None)
    try:
        im = M.int_max(mm)
        imax, nodes = im.get("best_g"), im.get("nodes")
        tot = None if imax is None else F(f, 3) + F(imax)
    except Exception as e:  # noqa: BLE001
        tot, nodes = "err %s" % e, None
    return len(pts), mx, tot, nodes, pts


def main():
    for (f, which, w, splits, tags) in ((19, 17, 6, ("P1", "P2"), ("none", "(23)", "(23')")),
                                         (18, 18, 6, ("F1", "F2"), ("none", "R9")),
                                         (18, 18, 0, ("F1", "F2"), ("none", "R9"))):
        for tag in tags:
            for split in splits:
                for branch in (("A",) if split.endswith("1") else ("A", "B")):
                    n, mx, tot, nodes, pts = run(f, which, split, branch, w, tag)
                    print("f %d w %d rows %-6s %s %s: points above %d: %d (max listed %s); exact max total %s, B&B nodes %s"
                          % (f, w, tag, split, branch, f - 4, n, mx, tot, nodes))
                    if 0 < n <= 25:
                        for p in sorted(pts, key=lambda q: -F(q["total"])):
                            print("      ", p["total"], dict(sorted(p["x"].items())))
                    elif n > 25:
                        for p in sorted(pts, key=lambda q: -F(q["total"]))[:6]:
                            print("      ", p["total"], dict(sorted(p["x"].items())))


if __name__ == "__main__":
    main()
