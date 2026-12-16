"""R10F (run 109): the size-17 arrangement model WITHOUT L5 (gap faces of length 3 or 5 allowed), measured with S17B's
kill tools (copy in R10F/s17b_copy; the copy's files are not changed, the changes below are applied at run time):
  N1. gap classes 6, 7, 9, 10, B and also 3, 5;
  N2. R-c also at gap 3-faces: the two flanks of a gap 3-face share its apex edge (K3), so the pair rule and
      `item22_two` at the apex apply to them (constraint 'g3', checked when the middle position is a 3-face);
  N3. flank classes: S35b's T-flank may also be a 5-face (S17B excluded it by L5 only); the S3 classes keep their
      flanks (a 3-flank dies by R-a, a 5-flank by the MAX patterns (3) -> (3,5)).
For every point of the model at 17 (wd9/r10f_s17_pts120.json): the arrangements with at least one gap 3- or 5-face
(the "extra" arrangements, the ones that L5 removes), their first kills by MAX, RUN, FAM (stage 2) and RUNL, FAM2, NC,
F4, F4b (stage 3, S17B's final settings), and the survivors (with examples).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_nol5.py [first_point] [last_point]
"""
import collections
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
COPY = os.path.join(HERE, "..", "s17b_copy")
sys.path.insert(0, COPY)
import s17b_arr as R  # noqa: E402
import s17b_kill as KL  # noqa: E402
import s17b_st3 as ST3  # noqa: E402

W = os.path.join(HERE, "..")
ST3.CAP[0] = 30000
ST3.L11[0] = True
R.GAPS = (6, 7, 9, 10, "B", 3, 5)                      # N1
_cons = R.constraints
_check = R.check


def constraints_nol5(cells, clusters):                  # N2
    cons = _cons(cells, clusters)
    K = R.K
    for i in range(K):
        if cells[i][0] != "c":
            cons.append(("g3", ((i - 1) % K, i, (i + 1) % K), None))
    return cons


def check_nol5(con, sz):
    kd, ps, data = con
    if kd == "g3":
        if sz[ps[1]] != 3:
            return True
        a, b = sz[ps[0]], sz[ps[2]]
        if R.known(a) and R.known(b):
            return (a + b - 2) not in R.U7 and (a + b + 3 - 6) not in R.U7
        return True
    if kd == "flank2" and data == "S35b":                # N3
        e = sz[ps[0]]
        return e == 10 or e == "B" or e == 5
    return _check(con, sz)


R.constraints = constraints_nol5
R.check = check_nol5


def main():
    lo = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    hi = int(sys.argv[2]) if len(sys.argv) > 2 else 120
    pts = json.load(open(os.path.join(W, "wd9", "r10f_s17_pts120.json")))["pts120"]
    out = open(os.path.join(W, "wd9", "r10f_nol5_%d_%d.jsonl" % (lo, hi)), "w")
    tot = collections.Counter()
    t0 = time.time()
    for i in range(lo, min(hi, len(pts))):
        x = pts[i]
        arrs, nsol = R.enumerate_point(x, keep=True)
        extra = {s: v for s, v in arrs.items() if any(tok in ("g/3", "g/5") for tok in s.split())}
        cnt = collections.Counter()
        surv = []
        for s, (cells, clusters, sz, rot) in extra.items():
            A = KL.Arr(cells, clusters, sz)
            first = None
            if A.max_kill(KL.EXT):
                first = "MAX"
            else:
                rs = A.runs()
                if A.run_kill(rs):
                    first = "RUN"
                elif A.fam_kill(rs):
                    first = "FAM"
            if first is None:
                tool, info = ST3.analyse(A)
                first = tool if tool else "none"
                if tool is None:
                    surv.append([s, str(info)])
            cnt[first] += 1
        rec = {"i": i, "x": x, "all": len(arrs), "extra": len(extra), "kills": dict(cnt), "surv": surv[:20],
               "n_surv": len(surv)}
        out.write(json.dumps(rec) + "\n")
        out.flush()
        tot["all"] += len(arrs)
        tot["extra"] += len(extra)
        for k, v in cnt.items():
            tot[k] += v
        print(i, x, "all", len(arrs), "extra", len(extra), dict(cnt), "surv", len(surv), "%.0f s" % (time.time() - t0),
              flush=True)
    print("TOTAL", dict(tot), "%.0f s" % (time.time() - t0), flush=True)


if __name__ == "__main__":
    main()
