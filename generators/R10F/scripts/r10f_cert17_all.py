"""R10F certificate pilot (run 106): the certificate trees of r10f_cert17.py for all 118 S17B points (statistics only,
no Lean output), for the extrapolation of the measured kernel cost.
Per point: cyclic orders, templates (mirror symmetry), code length, checked nodes, kills (RUN/FAM/MAX after hoisting),
placeholder leaves (stage-3 kills), Python check.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_cert17_all.py
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import r10f_cert17 as CT  # noqa: E402

CODE = {"S3a": 0, "S3b": 1, "S3c": 2, "S35a": 3, "S35b": 4, "S5": 5, "S35C": 6, "S353": 7, "S636": 8, "S6365": 9,
        "S3563": 10, "S63653": 11, "S36": 12, "S53935": 13, "T66566": 14}
W = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/"


def main():
    p62 = json.load(open(W + "S17R2/pts62.json"))
    p56 = json.load(open(W + "S17R2/pts56.json"))
    pts = [p["x"] for p in p62] + [p["x"] for p in p56]
    tot = {"orders": 0, "templates": 0, "code": 0, "nodes": 0, "kill_checks": 0, "placeholders": 0, "points_ok": 0}
    rows = []
    t0 = time.time()
    for i, x in enumerate(pts):
        cls = []
        for nm in sorted(x):
            cls += [CODE[nm]] * x[nm]
        first, rest = cls[0], cls[1:]
        G = 17 - sum(len(CT.T.CHAIN[c]) for c in cls)
        for k in ("tpl_pruned", "hoisted", "leaf_20", "leaf_21", "leaf_22", "leaf_23"):
            CT.STATS[k] = 0
        for k in ("nodes", "kills", "lm"):
            CT.CHK[k] = 0
        ok = True
        n_orders = n_tpl = n_code = 0
        for perm in CT.T.dperms(rest):
            n_orders += 1
            code = []
            tpls = [(o, gl) for o in CT.orientsP([first] + perm) for gl in CT.T.comps(G, len(cls))]
            n_tpl += len(tpls)
            for o, gl in tpls:
                code += CT.build_tree([first] + perm, o, gl)
            j = 0
            for o, gl in tpls:
                good, j = CT.check_tpl([first] + perm, o, gl, code, j)
                ok = ok and good
            ok = ok and j == len(code)
            n_code += len(code)
        row = {"i": i, "orders": n_orders, "templates": n_tpl, "code": n_code, "nodes": CT.CHK["nodes"],
               "kill_checks": CT.CHK["kills"], "placeholders": CT.CHK["lm"], "ok": ok}
        rows.append(row)
        for k in ("orders", "templates", "code", "nodes", "kill_checks", "placeholders"):
            tot[k] += row[k]
        tot["points_ok"] += 1 if ok else 0
        if i % 10 == 0:
            print(i, row, "%.0f s" % (time.time() - t0), flush=True)
    print("TOTAL 118 points:", tot, "%.0f s" % (time.time() - t0), flush=True)
    big = sorted(rows, key=lambda r: -r["code"])[:5]
    print("largest codes:", [(r["i"], r["code"], r["templates"], r["nodes"]) for r in big], flush=True)
    json.dump({"total": tot, "rows": rows}, open(W + "R10F/wd9/r10f_cert17_all.json", "w"), indent=1)


if __name__ == "__main__":
    main()
