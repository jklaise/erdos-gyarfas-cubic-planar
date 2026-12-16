"""R10F pilot (c) (run 104): the work of the kernel-form generator (R10FArrGen3) on all 118 points and on a sample of
the 632 LC extra points, to extrapolate the measured kernel cost (rounds gc, gd).

Mirror of R10FArrGen3: per cyclic order (first class fixed, distinct permutations of the rest), all orientations and
gap compositions; template = word with chain sizes and 1 at gaps, constraints binned by their largest gap position;
DFS with 5 branches per gap. Counts per point: solutions (= S17B nsol; checked against s17b_enum.jsonl.gz for the
118), orders, templates, DFS nodes, constraint checks.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_arr_extrap.py [lc_step]
"""
import gzip
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import r10f_arrgen_twin as T  # noqa: E402

CODE = {"S3a": 0, "S3b": 1, "S3c": 2, "S35a": 3, "S35b": 4, "S5": 5, "S35C": 6, "S353": 7, "S636": 8, "S6365": 9,
        "S3563": 10, "S63653": 11, "S36": 12, "S53935": 13, "T66566": 14, "S365": 15, "S36633": 16, "S39335": 17,
        "S539335C": 18, "S5C39335C": 19, "S636633": 20, "T653": 21, "T6656": 22}
W = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/"


def classes(x):
    out = []
    for nm in sorted(x):
        out += [CODE[nm]] * x[nm]
    return out


def work(cls):
    st = {"sol": 0, "orders": 0, "templates": 0, "nodes": 0, "checks": 0}
    first, rest = cls[0], cls[1:]
    G = 17 - sum(len(T.CHAIN[c]) for c in cls)
    for perm in T.dperms(rest):
        st["orders"] += 1
        for o in T.orients(len(cls)):
            for gl in T.comps(G, len(cls)):
                st["templates"] += 1
                w, gp, cons = T.build([first] + perm, o, gl)
                gset = set(gp)
                bins = {g: [] for g in gp}
                fixed = []
                for c in cons:
                    gs = [q for q in T.pos(c) if q in gset]
                    if gs:
                        bins[max(gs)].append(c)
                    else:
                        fixed.append(c)
                st["checks"] += len(fixed)
                if not all(T.ok(w, c) for c in fixed):
                    continue
                order = sorted(gp)

                def dfs(k, w):
                    st["nodes"] += 1
                    if k == len(order):
                        return 1
                    g = order[k]
                    tot = 0
                    for v in T.VALS:
                        w2 = list(w)
                        w2[g] = v
                        st["checks"] += len(bins[g])
                        if all(T.ok(w2, c) for c in bins[g]):
                            tot += dfs(k + 1, w2)
                    return tot
                st["sol"] += dfs(0, w)
    return st


def main():
    step = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    p62 = json.load(open(W + "S17R2/pts62.json"))
    p56 = json.load(open(W + "S17R2/pts56.json"))
    pts = [p["x"] for p in p62] + [p["x"] for p in p56]
    nsol = {}
    with gzip.open(W + "S17B/s17b_enum.jsonl.gz", "rt") as fh:
        for ln in fh:
            r = json.loads(ln)
            nsol[r["i"]] = r["nsol"]
    t0 = time.time()
    tot = {"sol": 0, "orders": 0, "templates": 0, "nodes": 0, "checks": 0}
    bad = []
    for i, x in enumerate(pts):
        st = work(classes(x))
        if st["sol"] != nsol[i]:
            bad.append((i, st["sol"], nsol[i]))
        for k in tot:
            tot[k] += st[k]
    print("118 points: %s; nsol mismatches %s; %.0f s" % (tot, bad[:5], time.time() - t0), flush=True)
    d = json.load(open(W + "R10F/wd9/r10f_s17_extra_points.json"))
    ex = d["extra"]
    t1 = time.time()
    tl = {"sol": 0, "orders": 0, "templates": 0, "nodes": 0, "checks": 0}
    ns = 0
    for j in range(0, len(ex), step):
        st = work(classes(ex[j]["x"]))
        ns += 1
        for k in tl:
            tl[k] += st[k]
    scale = len(ex) / ns
    print("LC extra points: sample %d of %d (every %d-th): %s; scaled to all %d: %s; %.0f s"
          % (ns, len(ex), step, tl, len(ex), {k: int(v * scale) for k, v in tl.items()}, time.time() - t1), flush=True)


if __name__ == "__main__":
    main()
