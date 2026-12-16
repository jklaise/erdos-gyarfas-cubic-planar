"""R10F Step 12 (runs 94+): S17B's arrangement program (copy in R10F/s17b_copy/, changes recorded there and in the log)
on the LC extra points of run 93 (wd9/r10f_s17_extra_points.json; =F, F2 A, w = 6, T54M table LC; 632 points beyond
CA's 118; the 529 that are also LC + K10-9 points first).

Per point: stage 1 + 2 = s17b_kill.analyse_point (enumeration with the rules R-a..R-f, L5; first kill MAX, RUN or FAM);
stage 3 on the stage-2 survivors = s17b_st3.analyse (RUNL, FAM2, NC, F4, F4b), with S17B's final settings
(CAP 30,000 search nodes per model, L11 inside the local models). The driver adds nothing to the kill logic.
Output: one JSON line per point in wd9/s17b_extra/res.jsonl (restartable: points already in the file are skipped).
Memory guard: the local-model cache is cleared every 100 points; the run stops if the resident size exceeds 9 GB.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_s17b_drive.py <lo> <hi>   (indices in the run
order: LC + K10-9 points first)
"""
import collections
import json
import os
import subprocess
import sys
import time

COPY = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/s17b_copy"
W = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/"
sys.path.insert(0, COPY)
import s17b_common as C  # noqa: E402,F401
import s17b_arr as R  # noqa: E402
import s17b_kill as KL  # noqa: E402
import s17b_st3 as ST3  # noqa: E402

assert C.HERE == COPY, C.HERE
ST3.CAP[0] = 30000
ST3.L11[0] = True
TOOLS = ("MAX", "RUN", "FAM", "RUNL", "FAM2", "NC", "F4", "F4b")


def rss_bytes():
    try:
        out = subprocess.run(["/bin/ps", "-o", "rss=", "-p", str(os.getpid())], capture_output=True, text=True)
        return int(out.stdout.strip()) * 1024
    except Exception:
        return -1


def main():
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    d = json.load(open(W + "wd9/r10f_s17_extra_points.json"))
    pts = d["extra"]
    order = sorted(range(len(pts)), key=lambda j: (not pts[j]["lk"], j))
    os.makedirs(W + "wd9/s17b_extra", exist_ok=True)
    outp = W + "wd9/s17b_extra/res.jsonl"
    done = set()
    if os.path.exists(outp):
        with open(outp) as fh:
            for ln in fh:
                try:
                    done.add(json.loads(ln)["j"])
                except ValueError:
                    pass
    t0 = time.time()
    nrun = 0
    with open(outp, "a") as out:
        for pos in range(lo, min(hi, len(order))):
            j = order[pos]
            if j in done:
                continue
            x = pts[j]["x"]
            t = time.time()
            st0 = dict((k, v) for k, v in ST3.STATS.items() if isinstance(v, int))
            rec = {"j": j, "pos": pos, "x": x, "lk": pts[j]["lk"]}
            try:
                res = KL.analyse_point(j, x)
                cnt = collections.Counter()
                surv = []
                for s, r in res.items():
                    if r["first"] is None:
                        surv.append(s)
                    else:
                        cnt[r["first"]] += 1
                opn = []
                if surv:
                    arrs, _ = R.enumerate_point(x, keep=True)
                    for s in surv:
                        cells, clusters, sz, rot = arrs[s]
                        tool, info = ST3.analyse(KL.Arr(cells, clusters, sz))
                        if tool is None:
                            opn.append([s, info])
                        else:
                            cnt[tool] += 1
                rec.update({"n": len(res), "counts": {k: cnt.get(k, 0) for k in TOOLS}, "n_open": len(opn),
                            "open": opn[:40], "verdict": "closed" if not opn else "OPEN"})
            except Exception as e:  # unsupported type data or a crash: the point stays open
                rec.update({"verdict": "ERROR", "error": repr(e)[:400]})
            st1 = dict((k, v) for k, v in ST3.STATS.items() if isinstance(v, int))
            rec["stats"] = {k: st1[k] - st0.get(k, 0) for k in st1}
            rec["secs"] = round(time.time() - t, 1)
            rec["rss"] = rss_bytes()
            out.write(json.dumps(rec, default=str) + "\n")
            out.flush()
            nrun += 1
            print(pos, j, rec.get("verdict"), rec.get("n"), rec.get("counts"), rec.get("n_open"), rec["secs"],
                  "%.0fs" % (time.time() - t0), "rss %.2f GB" % (rec["rss"] / 1e9), flush=True)
            if nrun % 100 == 0:
                ST3.CACHE.clear()
            if rec["rss"] > 9e9:
                print("MEMORY STOP at rss %.2f GB" % (rec["rss"] / 1e9), flush=True)
                break
    print("finished %d points in %.0fs" % (nrun, time.time() - t0), flush=True)


if __name__ == "__main__":
    main()
