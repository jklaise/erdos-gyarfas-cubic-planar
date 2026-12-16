"""R10F Step 12: summary of the S17B-copy runs on the LC extra points (reads wd9/s17b_extra/res.jsonl, read-only).

Prints totals (points closed / OPEN / ERROR / not run; arrangements; first kills per tool), the same for the 529 points
that are also LC + K10-9 points, the points with the contact type T653 and the tools that killed them, the open and
error points with their key vectors, and per-class counts of open points. Writes wd9/s17b_extra/summary.json and the
per-point table wd9/s17b_extra/points.tsv (j, run position, lk, verdict, arrangements, first kills, key vector).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_s17b_summary.py
"""
import collections
import json

W = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/"
TOOLS = ("MAX", "RUN", "FAM", "RUNL", "FAM2", "NC", "F4", "F4b")


def main():
    d = json.load(open(W + "wd9/r10f_s17_extra_points.json"))
    pts = d["extra"]
    recs = {}
    with open(W + "wd9/s17b_extra/res.jsonl") as fh:
        for ln in fh:
            r = json.loads(ln)
            recs[r["j"]] = r
    out = {}
    for label, sel in (("all 632", range(len(pts))), ("LC+K10-9 (529)", [j for j in range(len(pts)) if pts[j]["lk"]]),
                       ("LC only (103)", [j for j in range(len(pts)) if not pts[j]["lk"]])):
        sel = list(sel)
        v = collections.Counter(recs[j]["verdict"] if j in recs else "not run" for j in sel)
        n = sum(recs[j].get("n", 0) for j in sel if j in recs)
        tools = collections.Counter()
        for j in sel:
            if j in recs:
                for t, c in recs[j].get("counts", {}).items():
                    tools[t] += c
        nopen = sum(recs[j].get("n_open", 0) for j in sel if j in recs)
        out[label] = {"verdicts": dict(v), "arrangements": n, "first_kills": {t: tools[t] for t in TOOLS},
                      "open_arrangements": nopen}
        print("%-15s points %s | arrangements %d | first kills %s | open arrangements %d"
              % (label, dict(v), n, {t: tools[t] for t in TOOLS}, nopen))
    t653 = [j for j in recs if "T653" in pts[j]["x"]]
    cond = [j for j in t653 if recs[j].get("counts", {}).get("RUNL", 0) + recs[j].get("counts", {}).get("FAM2", 0)]
    print("points with T653 (contact type): %d; of them with RUNL/FAM2 kills (conditional on no contact): %d"
          % (len(t653), len(cond)))
    bad = [j for j in recs if recs[j]["verdict"] != "closed"]
    print("open / error points (j, verdict, n_open, x):")
    for j in sorted(bad):
        r = recs[j]
        print("  ", j, r["verdict"], r.get("n_open"), json.dumps(pts[j]["x"], sort_keys=True), r.get("error", "")[:200])
    cls = collections.Counter(nm for j in bad for nm in pts[j]["x"])
    print("classes in the open / error points:", dict(sorted(cls.items())))
    secs = sum(r.get("secs", 0) for r in recs.values())
    print("CPU-time sum of the records: %.0f s; max resident %.2f GB" % (secs, max(r.get("rss", 0) for r in recs.values()) / 1e9))
    out["t653"] = {"points": len(t653), "with_RUNL_FAM2": len(cond)}
    out["open_points"] = [{"j": j, "verdict": recs[j]["verdict"], "x": pts[j]["x"], "n_open": recs[j].get("n_open"),
                           "open": recs[j].get("open", [])[:5]} for j in sorted(bad)]
    json.dump(out, open(W + "wd9/s17b_extra/summary.json", "w"), indent=1)
    with open(W + "wd9/s17b_extra/points.tsv", "w") as fh:
        fh.write("j\tpos\tlk\tverdict\tarrangements\t" + "\t".join(TOOLS) + "\tx\n")
        for j in range(len(pts)):
            r = recs.get(j)
            if r is None:
                fh.write("%d\t-\t%s\tnot run\t\t%s\t%s\n" % (j, pts[j]["lk"], "\t" * (len(TOOLS) - 1),
                                                            json.dumps(pts[j]["x"], sort_keys=True)))
                continue
            c = r.get("counts", {})
            fh.write("%d\t%s\t%s\t%s\t%s\t%s\t%s\n" % (j, r.get("pos"), r["lk"], r["verdict"], r.get("n", ""),
                                                      "\t".join(str(c.get(t, "")) for t in TOOLS),
                                                      json.dumps(pts[j]["x"], sort_keys=True)))


if __name__ == "__main__":
    main()
