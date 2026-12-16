"""R10F run 65 (item 4, size-17 design note): safe star rows of cycle length 32 on the size-17 no-case IP points.

Points: CA's model (read-only import of CA/ca_model.py and CA/enum_points.py, as RTS/cov17.py): the IP at |f| = 17
with NO case row of [HK] 5.8 (rows (13), the F-split, the M-row (18) with w = 6 or w = 0, branch A), all integer
points with total > 13 (RTS: 613 at w = 6, 1,654 at w = 0, all in F2 A).
Rows of a type: the face sizes of its rows in R3P's type model (em.T, the Python mirror of the Lean types), by the
key of the CA name. Two rows are "next to" each other when they are consecutive rows of one cluster.
A star around f with leaves L1..Lk (faces adjacent to f, pairwise distinct and pairwise not adjacent) closes a cycle
of length |f| + sum(|Li| - 2) (item22_one, star_tree); at |f| = 17 this is 32 iff sum(|Li| - 2) = 15.
SAFE leaf sets (non-adjacency from Lean lemmas only): 3-rows (item23_one; tri_adj_pos away from the next rows), 5-rows
(item23_two), 9-rows (pair rule, 9 + 9 - 2 = 16); a 3-row must not be next to another chosen leaf; 5-9 and any
6-row pair are NOT safe (adjacency not excluded without a pocket lemma). Safe patterns with sum 15:
  P5: five 5-rows; P53: four 5-rows + three 3-rows; P536: three 5-rows + six 3-rows; P993: two 9-rows + one 3-row;
  P93: one 9-row + eight 3-rows.
Output: per w, the number of points that a safe star kills, the survivors by leaf of the case tree (RTS's leaf_of)
and the cluster-type pairs that occur in the survivors (candidates for pair kills at 17).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I r10f_s17stars.py OUTJSON
"""
import itertools
import json
import sys
import collections

OUTFILE = sys.argv[1]

CA = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/CA"
sys.path.insert(0, CA)
import ca_model as M  # noqa: E402
import enum_points as EP  # noqa: E402

R3P = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R3P/scripts/r3p_gen.py"
_argv = list(sys.argv)
sys.argv = ["x"]
exec(open(R3P).read().rsplit("if __name__ == '__main__':", 1)[0])
sys.argv = _argv

from fractions import Fraction as F  # noqa: E402

NAME_KEY = {"S3a": 1, "S3b": 1, "S3c": 1, "S35a": 2, "S35b": 2, "S5": 3, "S35C": 21, "S353": 4, "S636": 5,
            "S6365": 6, "S36633": 7, "S3563": 8, "S636633": 9, "S63653": 10, "S36": 11, "T6": 22, "T65": 23,
            "T653": 24, "T6656": 25, "T66566": 26, "S365": 12, "T663": 27, "S9353": 13, "S393953": 14,
            "S39335": 15, "S53935": 16, "S9335C": 28, "S39335C": 29, "S5935C": 30, "S539335C": 31,
            "S5C39335C": 32, "S95C3": 33, "S395C3": 34, "S3663663": 17, "T9": 36, "S36563": 18, "S936": 19,
            "S3936": 20, "SBIG": 35}


def rows_of(k):
    t = em.T[k]
    fs = t["faces"]
    return [len(fs[i]) if hasattr(fs[i], "__len__") else fs[i] for i in t["rows"]]


def safe_star(x):
    """Return the name of a safe star pattern with sum 15 among the rows of the point x, or None."""
    rows = []          # (size, cluster id, index in cluster)
    cid = 0
    for nm, c in x.items():
        for _ in range(c):
            rs = rows_of(NAME_KEY[nm])
            for i, s in enumerate(rs):
                rows.append((s, cid, i))
            cid += 1
    fives = [r for r in rows if r[0] == 5]
    nines = [r for r in rows if r[0] == 9]
    threes = [r for r in rows if r[0] == 3]

    def free3(chosen):
        return [t for t in threes if not any(t[1] == z[1] and abs(t[2] - z[2]) == 1 for z in chosen)]
    for a, b, nm in ((5, 0, "P5"), (4, 3, "P53"), (3, 6, "P536")):
        if len(fives) < a:
            continue
        for ch in itertools.combinations(fives, a):
            if len(free3(ch)) >= b:
                return nm
    if len(nines) >= 2:
        for ch in itertools.combinations(nines, 2):
            if len(free3(ch)) >= 1:
                return "P993"
    for z in nines:
        if len(free3([z])) >= 8:
            return "P93"
    return None


def type_adj(k):
    """Adjacency of the rows of type k (faces of the type that share an edge), from em.T."""
    t = em.T[k]
    fs = t["faces"]
    rs = t["rows"]

    def edges(f):
        return set(frozenset((f[i], f[(i + 1) % len(f)])) for i in range(len(f)))
    adj = set()
    for i in range(len(rs)):
        for j in range(i + 1, len(rs)):
            if edges(fs[rs[i]]) & edges(fs[rs[j]]):
                adj.add((i, j))
    return adj


def pocket_star(x):
    """Upper bound: a star with sum 15 from rows of any size, where rows of DIFFERENT clusters count as not
    adjacent (needs a pocket lemma) and rows of one cluster use the adjacency of the type."""
    rows = []
    cid = 0
    adjs = {}
    for nm, c in x.items():
        k = NAME_KEY[nm]
        if k not in adjs:
            adjs[k] = type_adj(k)
        for _ in range(c):
            for i, s in enumerate(rows_of(k)):
                rows.append((s, cid, i, k))
            cid += 1

    def ok(a, b):
        if a[1] != b[1]:
            return True
        i, j = sorted((a[2], b[2]))
        return (i, j) not in adjs[a[3]]
    rows.sort(key=lambda r: -r[0])

    def dfs(i, chosen, tot):
        if tot == 15:
            return True
        if tot > 15 or i == len(rows):
            return False
        r = rows[i]
        if all(ok(r, z) for z in chosen) and dfs(i + 1, chosen + [r], tot + r[0] - 2):
            return True
        return dfs(i + 1, chosen, tot)
    return dfs(0, [], 0)


def leaf_of(x):
    g = lambda k: x.get(k, 0)  # noqa: E731
    s3a, s35a = g("S3a"), g("S35a")
    if s3a + s35a == 0:
        return "L1.1" if g("S636") <= 1 else "L1.2"
    if s35a == 0:
        if 3 <= s3a <= 4:
            return "L2.1.1"
        if 1 <= s3a <= 2:
            t = g("S35C") + g("S3563") + g("S636")
            if t == 0:
                return "L2.1.2.1"
            if t == 1:
                return "L2.1.2.2"
            return "UNCOV(39)"
        return "UNCOV(30)"
    if s35a == 2:
        return "L2.2.1"
    if s35a == 1:
        return "L2.2.2"
    return "UNCOV(46)"


def main():
    out = {}
    for w in (6, 0):
        mm = M.build(17, [], which=18, w=w, split="F2", branch="A", cx=True)
        rows = [(nm, {j: F(c) for j, c in co.items()}, F(b)) for (nm, (co, b)) in mm["rows"]]
        m = {"f": 17, "names": list(M.S.NAMES), "rows": rows, "obj": mm["obj"], "n": len(M.S.NAMES)}
        res = EP.enumerate_points(m, 17)
        pts = [p["x"] for p in res["points"]]
        kills = collections.Counter()
        surv = []
        for x in pts:
            s = safe_star({k: v for k, v in x.items() if v})
            kills[s] += 1
            if s is None:
                surv.append(x)
        byleaf = collections.Counter(leaf_of(x) for x in surv)
        pairs = collections.Counter()
        for x in surv:
            ks = sorted(set(NAME_KEY[k] for k, v in x.items() if v))
            for a in ks:
                for b in ks:
                    if a <= b and (a != b or sum(v for k, v in x.items() if v and NAME_KEY[k] == a) >= 2):
                        pairs[(a, b)] += 1
        pk = [x for x in surv if not pocket_star({k: v for k, v in x.items() if v})]
        print("w = %d: with the pocket assumption (rows of different clusters not adjacent) survivors %d of %d" % (
            w, len(pk), len(surv)), flush=True)
        print("  pocket survivors by case leaf:", dict(sorted(collections.Counter(leaf_of(x) for x in pk).items())), flush=True)
        print("w = %d: points %d; safe-star kills %s; survivors %d" % (
            w, len(pts), dict((k or "none", v) for k, v in kills.items()), len(surv)), flush=True)
        print("  survivors by case leaf:", dict(sorted(byleaf.items())), flush=True)
        print("  key pairs in the survivors (top 25):", pairs.most_common(25), flush=True)
        out["w%d" % w] = {"points": len(pts), "kills": {str(k): v for k, v in kills.items()},
                          "survivors": surv, "by_leaf": byleaf, "pairs": [[list(k), v] for k, v in pairs.items()]}
    print("writing", sys.argv, flush=True)
    with open(OUTFILE, "w") as fh:
        json.dump(out, fh, indent=0, default=str)
    print("written", flush=True)


if __name__ == "__main__":
    main()
