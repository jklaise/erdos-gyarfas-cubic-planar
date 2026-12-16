"""R10F Step 11 (run 88): state of the PK17 size-17 production (read-only aggregation; PK17 files are not changed).

Reads PK17/prod17/out/<set>_summary.json (per-point engine counts), <set>_capture.json (survivor capture) and
<set>_surv.txt (rows "point cid R s0 .. s16"), and the closure outputs PK17/prod17/closure/out/c17_set3_k*_of2_d5.jsonl.
Prints per set: points, leaves, kill kinds, open rows, distinct size vectors, vectors with a closure verdict.
Writes wd9/r10f_prod17_state.json.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_prod17.py
"""
import glob
import json
import os

P = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/PK17/prod17/"
W = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/"
SETS = ["L1.1-A", "L2.1.2.1-A", "L2.1.2.2.a-A", "L2.1.2.2.c-A", "L2.2.1-A-cx-new", "L2.2.2.1-A-cx-new", "L2.2.2.1-A",
        "L2.2.2.2.a-A", "L2.2.2.2.b-A", "L2.2.2.2.b-A-cx-new", "regression_L2.1.1-A", "regression_L2.1.2.2.b-A"]
KEYS = ["leaves", "hitkilled", "rp_killed", "filtered", "open", "limit", "caveat", "classes"]


def main():
    closed = {}
    for fn in glob.glob(P + "closure/out/c17_set3_k*_of2_d5.jsonl"):
        with open(fn) as fh:
            for ln in fh:
                try:
                    r = json.loads(ln)
                except ValueError:
                    continue
                v = r.get("sizes") or r.get("vector") or r.get("v")
                if v is not None:
                    closed[tuple(v)] = "ROBUST" if r.get("robust") else "NOT ROBUST"
    print("closure verdicts read: %d vectors; verdicts %s" % (len(closed), sorted(set(map(str, closed.values())))))
    state = {}
    tot = dict.fromkeys(KEYS, 0)
    allv = set()
    for s in SETS:
        sm = P + "out/" + s + "_summary.json"
        if not os.path.exists(sm):
            print("%-24s no summary" % s)
            continue
        d = json.load(open(sm))
        pts = d.get("points", {})
        agg = dict.fromkeys(KEYS, 0)
        for p in pts.values():
            for k in KEYS:
                agg[k] += int(p.get(k, 0))
        cap = {}
        cp = P + "out/" + s + "_capture.json"
        if os.path.exists(cp):
            cap = json.load(open(cp))
        vs = set()
        rows = 0
        sp = P + "out/" + s + "_surv.txt"
        if os.path.exists(sp):
            with open(sp) as fh:
                for ln in fh:
                    t = ln.split()
                    if len(t) == 20:
                        rows += 1
                        vs.add(tuple(int(x) for x in t[3:]))
        incl = sum(1 for v in vs if v in closed)
        done = os.path.exists(P + "out/" + s + ".done")
        fam = agg["leaves"] - agg["hitkilled"] - agg["rp_killed"] - agg["filtered"] - agg["open"] - agg["limit"]
        state[s] = dict(agg, points=len(pts), done=done, family=fam, surv_rows=rows, vectors=len(vs),
                        vectors_closed=incl, capture={k: cap.get(k) for k in ("lines_written", "lines_beyond_cap",
                                                                              "capped", "bytes_total")},
                        exit=d.get("engine_exit_code"))
        if not s.startswith("regression"):
            for k in KEYS:
                tot[k] += agg[k]
            allv |= vs
        print("%-24s done=%s points %3d leaves %12d family %12d hit %11d rp %8d filtered %9d open %9d limit %d | "
              "rows %8d vectors %7d with closure verdict %7d | cap %s"
              % (s, done, len(pts), agg["leaves"], fam, agg["hitkilled"], agg["rp_killed"], agg["filtered"],
                 agg["open"], agg["limit"], rows, len(vs), incl, state[s]["capture"]))
    print("production total (10 sets): leaves %d, hit %d, rp %d, filtered %d, open %d, limit %d; distinct vectors %d, "
          "with closure verdict %d" % (tot["leaves"], tot["hitkilled"], tot["rp_killed"], tot["filtered"], tot["open"],
                                      tot["limit"], len(allv), sum(1 for v in allv if v in closed)))
    json.dump({"sets": state, "total": tot, "vectors": len(allv)}, open(W + "wd9/r10f_prod17_state.json", "w"),
              indent=1)


if __name__ == "__main__":
    main()
