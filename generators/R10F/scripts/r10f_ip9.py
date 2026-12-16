"""R10F runs 58+: the size-9 program with pair kills (no M-row), for BoundMidLowAt H 9.

Model: the 12 keys at |f| = 9 (r10f_size9b.model(): smalln_cf.types_for(9), Lean-backed T-list), path lengths p,
values u9 (Table 5.4 column |f| = 9; RD9 all-runs maxima, T9 in full in repH16_9), g = u9 - p/3. Threshold: chStar
<= 0 iff sum g <= 2. Kills: the 37 pairs that r10f_pairs9.py KILLED at 9 in both orders (runs 49, 52, 56, 57); a
self pair (k, k) counts when the key occurs twice.
Subcommands:
  census            every count vector with sum p <= 9 and sum g > 2: killed pair? star row (K553, K3336)?
  hit COSTS.json    cheapest set of kill pairs that hits every such vector (cost = leaves of the cheaper order)
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I r10f_ip9.py census|hit ...
"""
import sys
import json
import itertools
from fractions import Fraction as F

sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/scripts")
import r10f_size9b as S9  # noqa: E402

N = 9
THR = F(2)
KILLS = [(1, 22), (1, 36), (2, 11), (2, 22), (2, 36), (4, 22), (8, 11), (8, 22), (8, 36), (21, 11), (21, 3),
         (21, 22), (21, 36), (11, 11), (11, 5), (11, 22), (11, 36), (12, 7), (12, 5), (12, 22), (7, 22), (3, 5),
         (3, 22), (3, 36), (5, 22), (5, 36), (22, 22), (22, 36),
         (5, 8), (5, 7), (5, 5), (2, 5), (2, 7), (21, 5), (21, 7), (4, 5),
         (7, 36)]
assert len(KILLS) == 37 and len(set(frozenset(p) for p in KILLS)) == 37


def model():
    T = S9.model()
    byk = {t["key"]: t for t in T}
    return T, byk


def vectors(T):
    keys = [t["key"] for t in T]
    ps = [t["p"] for t in T]
    out = []
    x = [0] * len(T)

    def rec(i, used):
        if i == len(T):
            out.append(dict((keys[j], x[j]) for j in range(len(T)) if x[j]))
            return
        for k in range(0, (N - used) // ps[i] + 1):
            x[i] = k
            rec(i + 1, used + k * ps[i])
        x[i] = 0
    rec(0, 0)
    return out


def kills_in(x, kills):
    hit = []
    for (a, b) in kills:
        if a == b:
            if x.get(a, 0) >= 2:
                hit.append((a, b))
        elif x.get(a, 0) >= 1 and x.get(b, 0) >= 1:
            hit.append((a, b))
    return hit


def sumg(x, byk):
    return sum(byk[k]["g"] * c for k, c in x.items())


def star(x, T):
    idx = {t["key"]: i for i, t in enumerate(T)}
    return S9.kill({idx[k]: c for k, c in x.items()}, T)


def census():
    T, byk = model()
    vs = vectors(T)
    bad = [x for x in vs if sumg(x, byk) > THR]
    nokill = [x for x in bad if not kills_in(x, KILLS)]
    starkilled = [x for x in bad if star(x, T)]
    print("vectors with sum p <= 9:", len(vs))
    print("vectors with sum g > 2:", len(bad))
    print("  killed by a star row:", len(starkilled))
    print("  with no killed pair:", len(nokill))
    for x in nokill:
        print("    NOKILL", x, "sum g", sumg(x, byk), "star", star(x, T))
    print("  star-killed vectors that contain a killed pair:", sum(1 for x in starkilled if kills_in(x, KILLS)))
    mx = max(sumg(x, byk) for x in vs if not kills_in(x, KILLS))
    print("largest sum g over vectors with no killed pair:", mx)


def hit(costfile, stars=False):
    T, byk = model()
    cost = json.load(open(costfile))          # "k1,k2" -> leaves (ordered)
    best = {}
    for (a, b) in KILLS:
        cs = [(cost[o], o) for o in ("%d,%d" % (a, b), "%d,%d" % (b, a)) if o in cost]
        assert cs, (a, b)
        best[(a, b)] = min(cs)
    bad = [x for x in vectors(T) if sumg(x, byk) > THR]
    if stars:
        bad = [x for x in bad if not star(x, T)]
    print("vectors above 2 to hit:", len(bad), "(star rows used)" if stars else "(no star rows)")
    sets = [frozenset(kills_in(x, KILLS)) for x in bad]
    assert all(sets)
    pairs = sorted(best, key=lambda p: best[p][0])
    # exact minimum-cost hitting set by branch and bound over the vectors (small instance)
    bestsol = [None, float("inf")]

    def bb(chosen, c, i):
        if c >= bestsol[1]:
            return
        while i < len(sets) and sets[i] & chosen:
            i += 1
        if i == len(sets):
            bestsol[0], bestsol[1] = set(chosen), c
            return
        for p in sorted(sets[i], key=lambda q: best[q][0]):
            chosen.add(p)
            bb(chosen, c + best[p][0], i + 1)
            chosen.discard(p)
    sets.sort(key=len)
    bb(set(), 0, 0)
    sol = sorted(bestsol[0], key=lambda p: best[p][0])
    print("minimum-cost hitting set: %d pairs, %d leaves" % (len(sol), bestsol[1]))
    for p in sol:
        print("  ", p, "order", best[p][1], "leaves", best[p][0])
    print("all 37 pairs (cheaper order) leaves:", sum(best[p][0] for p in best))
    out = costfile.replace(".json", "_hit2.json" if stars else "_hit.json")
    json.dump({"pairs": [[p[0], p[1]] for p in sol], "orders": [best[p][1] for p in sol],
               "leaves": [best[p][0] for p in sol]}, open(out, "w"))
    # check: with the chosen pairs (and the star rows if used), no vector above 2 is left
    allbad = [x for x in vectors(T) if sumg(x, byk) > THR]
    left = [x for x in allbad if not kills_in(x, sol) and not (stars and star(x, T))]
    print("vectors above 2 left with the chosen set:", len(left))
    # the largest sum g over the vectors that the chosen set and the star rows leave
    keep = [x for x in vectors(T) if not kills_in(x, sol) and not (stars and star(x, T))]
    print("largest sum g left:", max(sumg(x, byk) for x in keep), "over", len(keep), "vectors")


if __name__ == "__main__":
    if sys.argv[1] == "census":
        census()
    elif sys.argv[1] == "hit":
        hit(sys.argv[2])
    elif sys.argv[1] == "hit2":
        hit(sys.argv[2], stars=True)
