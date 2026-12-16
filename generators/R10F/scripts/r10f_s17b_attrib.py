"""R10F Step 12 (run 97): which T54-at-17 values would remove each OPEN point of run 95 (arithmetic only).

An extra point x has total T(x) = 17/3 + sum (u - p/3) x > 13 under LC and <= 13 under CA's values (the rows R1, R5,
R35 and MX do not depend on the values). For each OPEN point: the margin T_LC(x) - 13; the classes whose return to
CA's value alone brings T <= 13; and the smallest sets of classes that do it. Counts how many open points each
class (alone) removes, and the classes needed when no single class suffices.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_s17b_attrib.py
"""
import collections
import itertools
import json
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import r10f_s17lean3 as L3  # noqa: E402

W = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/"


def total(x, tab):
    return F(17, 3) + sum((tab[nm] - F(L3.M.S.p_coef(nm), 3)) * v for nm, v in x.items())


def main():
    ca = {nm: F(L3.ORIG("C", nm)) for nm in L3.M.S.NAMES}
    LC = L3.lean_table()
    summ = json.load(open(W + "wd9/s17b_extra/summary.json"))
    opn = summ["open_points"]
    alone = collections.Counter()
    need = collections.Counter()
    rows = []
    for r in opn:
        x = r["x"]
        tl, tc = total(x, LC), total(x, ca)
        raised = [nm for nm in x if LC[nm] > ca[nm]]
        single = [nm for nm in raised if total(x, dict(LC, **{nm: ca[nm]})) <= 13]
        best = None
        for k in range(1, len(raised) + 1):
            for S in itertools.combinations(sorted(raised), k):
                tab = dict(LC)
                for nm in S:
                    tab[nm] = ca[nm]
                if total(x, tab) <= 13:
                    best = S
                    break
            if best:
                break
        for nm in single:
            alone[nm] += 1
        if not single and best:
            need[best] += 1
        rows.append({"j": r["j"], "x": x, "T_LC": str(tl), "T_CA": str(tc), "raised": raised, "single": single,
                     "smallest": list(best) if best else None})
    print("open points:", len(opn))
    print("points that one class alone removes (class: points):", dict(alone.most_common()))
    print("points that need a set (no single class suffices):", {"+".join(k): v for k, v in need.items()})
    nosingle = [r for r in rows if not r["single"]]
    print("examples without a single class:", [(r["j"], r["x"], r["smallest"]) for r in nosingle[:8]])
    # greedy cover: classes to lower so that every open point is removed by a single lowered class or its set
    cover = []
    left = list(rows)
    while left:
        cnt = collections.Counter(nm for r in left for nm in (r["single"] or []))
        if not cnt:
            break
        nm = cnt.most_common(1)[0][0]
        cover.append((nm, cnt[nm]))
        left = [r for r in left if nm not in (r["single"] or [])]
    print("greedy order of single lowerings (class, points removed):", cover, "| left (need sets):", len(left))
    json.dump(rows, open(W + "wd9/s17b_extra/open_attrib.json", "w"), indent=1)


if __name__ == "__main__":
    main()
