"""R10F run 26: dump the size-11 IP model of run 13 (r10f_lp11.py / r10f_ip911.model) per variable and per key.

For each type of smalln_cf types_for(11) (mode P): name, key, p, uW(key), inP, M, rows (type_rows), t (3-rows),
sixes (c3 per 6-row), fives (c3 per 5-row). Then one line per key, and checks: one data row per key, no 6-row with
c3 = 2. Read-only. Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I r10f_ip11dump.py
"""
import os
import sys
import json
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import r10f_ip911 as Q  # noqa: E402
import r10f_lp11 as L11  # noqa: E402
import smalln_cf as SN  # noqa: E402


def main():
    vs = SN.types_for(11)
    TR = Q.A.type_rows()
    names, p, g0, rows, info = Q.model(11, "P", "B")
    bykey = {}
    for v in vs:
        k = Q.NAME2HK[v["name"]]
        rs, plen = TR[k]
        d = {"p": v["p"], "plen_types": plen, "u": str(L11.UW[k]), "inP": bool(v["inP"]), "M": v["M"],
             "rows": rs, "t": info[v["name"]]["t"], "sixes": info[v["name"]]["sixes"],
             "fives": info[v["name"]]["fives"]}
        print(v["name"], k, json.dumps(d), flush=True)
        bykey.setdefault(k, []).append((v["name"], d))
    print("keys", sorted(bykey))
    for k in sorted(bykey):
        ds = [json.dumps(d, sort_keys=True) for _, d in bykey[k]]
        print("key", k, [n for n, _ in bykey[k]], "same data" if len(set(ds)) == 1 else "DIFFERENT DATA")
    c3two = [(k, n) for k in bykey for n, d in bykey[k] if any(c == 2 for c in d["sixes"])]
    print("6-rows with c3 = 2:", c3two)
    print("model rows:", [(nm, b) for (nm, _, b) in rows])


if __name__ == "__main__":
    main()
