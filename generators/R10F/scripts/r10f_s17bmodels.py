"""R10F Step 11 (run 90): distinct local-model certificates behind S17B's stage-3 first kills (read-only).

Reads S17B/s17b_stage3_*.jsonl.gz (one record per point: arrangement string -> first tool and info). For RUNL kills
the certificate is one local model over the run window; its content is approximated by the tokens of the window plus
one neighbour token on each side (S17B caches by the window content with its neighbours and the clusters meeting
it, so this count is a lower bound for the distinct models). For FAM2 kills: the certified pairs (info).
Prints counts per tool, distinct RUNL windows, window lengths, and an example FAM2 record.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_s17bmodels.py
"""
import collections
import glob
import gzip
import json

B = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S17B/"
FILES = ["s17b_stage3_0_4.jsonl.gz", "s17b_stage3_4_25.jsonl.gz", "s17b_stage3_25_74.jsonl.gz",
         "s17b_stage3_74_118.jsonl.gz"]


def main():
    tools = collections.Counter()
    runl = set()
    runl_len = collections.Counter()
    fam2 = set()
    fam2_pairs = collections.Counter()
    ex = None
    pts = set()
    for fn in FILES:
        with gzip.open(B + fn, "rt") as fh:
            for ln in fh:
                r = json.loads(ln)
                pts.add(r["i"])
                for arr, v in r["res"].items():
                    t = v["tool"]
                    tools[t] += 1
                    tok = arr.split()
                    n = len(tok)
                    if t == "RUNL":
                        run = v["info"]["run"]
                        lo, hi = min(run), max(run)
                        win = tuple(tok[(p % n)] for p in range(lo - 1, hi + 2))
                        runl.add(win)
                        runl_len[len(run)] += 1
                    elif t == "FAM2":
                        if ex is None:
                            ex = (arr, v)
                        info = v.get("info", {})
                        key = json.dumps(info, sort_keys=True)
                        fam2.add((tuple(tok), key) if False else key)
                        pr = info.get("pairs") or info.get("certified") or []
                        fam2_pairs[len(pr)] += 1
    print("points", len(pts), "first kills by tool (stage 3 files):", dict(tools))
    print("RUNL: distinct windows (tokens of the run +- 1):", len(runl), "run lengths:", dict(sorted(runl_len.items())))
    print("FAM2: distinct info records:", len(fam2), "certified pair counts:", dict(sorted(fam2_pairs.items())))
    print("FAM2 example:", json.dumps(ex)[:900] if ex else None)


if __name__ == "__main__":
    main()
