"""R10F pilot (c) (run 101): the hard parts of P3 measured on the pilot points with the twin of R10FArrGen2.

For points 93 {S3a, S3b x4, S35C, S636} and 1 {S35a, S636, S63653, T66566} (and 11 {S3b x4, S35a, S63653} as a
second common-end point), counts of generator solutions:
  base         : the generator (= S17B nsol);
  no L5        : gap faces of length 3 or 5 allowed (what C4.5 + REPS remove);
  no R-f       : the common-end constraints dropped (types 1, 4, 21, 32);
  no R-d       : the flank-class constraints dropped (S3a/b/c, S35a/b);
and, in the base solutions, the number with two consecutive class-B gap faces (a pair that may be two exceptional
faces, for which lemma13 does not apply).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_arr_hard.py
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import r10f_arrgen_twin as T  # noqa: E402

BASE_VALS = list(T.VALS)
BASE_CE = dict(T.CE)
BASE_FLANK = dict(T.FLANK)
PAIRS_BB = {"n": 0}


def dfs_bb(cons, gaps, w):
    """As the twin's dfs, but counts the solutions with two consecutive B gap faces."""
    if not gaps:
        if any(w[i] == 0 and w[(i + 1) % 17] == 0 for i in range(17)):
            PAIRS_BB["n"] += 1
        return 1
    g, gs = gaps[0], gaps[1:]
    tot = 0
    rel = [c for c in cons if g in T.pos(c)]
    for v in T.VALS:
        w2 = list(w)
        w2[g] = v
        if all(not T.ready(w2, c) or T.ok(w2, c) for c in rel):
            tot += dfs_bb(cons, gs, w2)
    return tot


def run(cls):
    return T.arr_count(cls)


def main():
    pts = (("p93 {S3a, S3b x4, S35C, S636}", [6, 0, 1, 1, 1, 1, 8]),
           ("p1 {S35a, S636, S63653, T66566}", [3, 8, 11, 14]),
           ("p11 {S3b x4, S35a, S63653}", [3, 1, 1, 1, 1, 11]))
    for name, cls in pts:
        T.VALS[:] = BASE_VALS
        T.CE.clear(); T.CE.update(BASE_CE)
        T.FLANK.clear(); T.FLANK.update(BASE_FLANK)
        base = run(cls)
        T.VALS[:] = BASE_VALS + [3, 5]
        nol5 = run(cls)
        T.VALS[:] = BASE_VALS
        T.CE.clear()
        norf = run(cls)
        T.CE.update(BASE_CE)
        T.FLANK.clear()
        nord = run(cls)
        T.FLANK.update(BASE_FLANK)
        PAIRS_BB["n"] = 0
        orig = T.dfs
        T.dfs = dfs_bb
        run(cls)
        T.dfs = orig
        print("%s: base %d | no L5 %d (+%d) | no R-f %d (+%d) | no R-d %d (+%d) | base solutions with two consecutive "
              "B gap faces %d" % (name, base, nol5, nol5 - base, norf, norf - base, nord, nord - base, PAIRS_BB["n"]),
              flush=True)


if __name__ == "__main__":
    main()
