"""R10F run 48: the size-9 program in the Lean setting (=P M-row from MRowAt H 9) and the sound local rows.

Model: smalln_cf.types_for(9) (T-list at d = 7, Lean-backed by run 32), values u at 9 (Table 5.4 column |f| = 9;
a ChfTable9 input in Lean), path lengths p, =P flags, text M = Lean keyM. Rows: cap (sum p <= 9); branch A
(=P count <= 1) / branch B (=P count >= 2 and sum M <= alpha(9) - 10 = 6). Threshold: chStar <= 0 iff sum g <= 2
(g = u - p/3). Star rows that the Lean lemmas of R10FTrees10/11 give at 9 (3-faces and 5-faces only, and a 6-face
only next to 3-faces):
  K553  : two 5-rows and a 3-row not next to either (9 + 5 + 5 + 3 = 22 = 2*3 + 16; 5-faces are never adjacent);
  K3336 : a 6-row and three 3-rows not next to it (9 + 3*3 + 6 = 24 = 2*4 + 16).
A 3-row next to a row r is a 3-row of the same type at the neighbouring index (rows of different clusters are
never consecutive, row_sep). Prints every point above 2, the kill (if any), and the points left.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I r10f_size9b.py
"""
import sys
from fractions import Fraction as F

sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/scripts")
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/ip")
import smalln_cf as SN  # noqa: E402
import r10f_ip911 as Q  # noqa: E402

KEYM = [0, 1, 3, 0, 3, 4, 6, 6, 5, 8, 7, 0, 0, 8, 8, 7, 7, 10, 8, 7, 7, 4, 0, 0, 8, 0, 0, 9, 8, 8, 7, 8, 9, 8, 9, 14, 0]
N = 9
THR = F(2)


def model():
    TR = Q.A.type_rows()
    out = []
    for v in SN.types_for(N):
        k = Q.NAME2HK[v["name"]]
        rs = TR[k][0]
        c3 = [sum(1 for j in (i - 1, i + 1) if 0 <= j < len(rs) and rs[j] == 3) for i in range(len(rs))]
        out.append({"name": v["name"], "key": k, "p": v["p"], "g": v["u"] - F(v["p"], 3), "P": v["inP"],
                    "M": KEYM[k], "rows": rs, "c3": c3})
    return out


def kill(x, T):
    rows = []                 # (len, c3) of every row of every cluster
    for i, k in x.items():
        for _ in range(k):
            for r, c in zip(T[i]["rows"], T[i]["c3"]):
                rows.append((r, c))
    t3 = sum(1 for r, _ in rows if r == 3)
    fives = [c for r, c in rows if r == 5]
    sixes = [c for r, c in rows if r == 6]
    for a in range(len(fives)):
        for b in range(a + 1, len(fives)):
            if t3 >= fives[a] + fives[b] + 1:
                return "K553"
    for c in sixes:
        if t3 >= c + 3:
            return "K3336"
    return None


def main():
    T = model()
    for t in T:
        print("type", t["name"], "key", t["key"], "p", t["p"], "g", t["g"], "P", t["P"], "M", t["M"], "rows",
              t["rows"], "c3", t["c3"])
    pts = []
    x = {}

    def rec(i, used):
        if i == len(T):
            g = sum(T[j]["g"] * k for j, k in x.items())
            if g <= THR:
                return
            P = sum(k for j, k in x.items() if T[j]["P"])
            Ms = sum(T[j]["M"] * k for j, k in x.items() if T[j]["P"])
            br = "A" if P <= 1 else "B"
            if br == "B" and Ms > 6:
                return
            pts.append((dict((T[j]["name"], k) for j, k in x.items() if k), g, br, kill({j: k for j, k in x.items() if k}, T)))
            return
        for k in range(0, (N - used) // T[i]["p"] + 1):
            x[i] = k
            rec(i + 1, used + k * T[i]["p"])
        x[i] = 0

    rec(0, 0)
    print("points above 2:", len(pts))
    for p, g, br, kl in sorted(pts, key=lambda z: -z[1]):
        print("  ", br, g, p, "kill:", kl)
    left = [p for p in pts if p[3] is None]
    print("points left:", len(left))
    pairs = set()
    for p, g, br, kl in left:
        names = sorted(p)
        for a in range(len(names)):
            for b in range(a, len(names)):
                if a == b and p[names[a]] < 2:
                    continue
                pairs.add((names[a], names[b]))
    print("cluster pairs in the points left:", sorted(pairs))


if __name__ == "__main__":
    main()
