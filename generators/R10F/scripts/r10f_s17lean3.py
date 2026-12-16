"""R10F Step 11 (run 91): the corrected Lean value table at 17 and its point counts (read-only on CA, ip, RTS, S17R).

Lean table LC (lengths 11..128, T54M, PROVED conditional on T54M's pair inputs):
  uW k (Top/T54MDrive.lean, every key, `t54m_k*` / FinW lemmas), refined by the proved lemmas
  t54m_key8X 13/3, t54m_key10X 17/3, t54m_key15X 25/6, t54m_key16X 11/2, t54m_key31X 11/2, t54m_key21 8/3,
  t54m_key25 7/6, t54m_key2 8/3; class keys: S3a 3/2 (uW 1), S3b 7/5 and S3c 7/5 (t54m_key1N, no 9-face at an end),
  S35a 8/3 and S35b 7/3 (T54MKey2U class form, assumed equal to CA).
Prints the diff LC vs CA variant C and vs run 83's LEAN dict, then point counts:
  (1) CA =F model (F2 A, which 18, cx) at w = 6 and w = 0 for C, LC, LC + K10-9 (S63653 16/3);
  (2) the Lean setting of run 83 (=P, RTS ip_nine.run, P1 A, P2 A, P2 B, w = 0) for LC and LC + K10-9;
  (3) a price list at w = 6 (=F): C with one LC value at a time, for every name where LC > C.
Each count: points, after R1+R5+R35 (S17R), MX, and MX + the 53 pair kills of run 80.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_s17lean3.py
"""
import collections
import json
import sys
from fractions import Fraction as F

_argv = list(sys.argv)
sys.argv = ["x"]
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RTS")
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/CA")
sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S17R")
import ca_model as M  # noqa: E402
import enum_points as EP  # noqa: E402
import ip_nine as IPN  # noqa: E402
import rows17 as R  # noqa: E402
import rows17b as RB  # noqa: E402
sys.argv = _argv
R.TD = R.type_data()

W = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/"
UW = [F(0), F(3, 2), F(17, 6), F(1), F(10, 3), F(10, 3), F(4), F(11, 3), F(9, 2), F(5), F(35, 6), F(2), F(8, 3),
      F(11, 3), F(29, 6), F(13, 3), F(17, 3), F(20, 3), F(13, 3), F(8, 3), F(23, 6), F(17, 6), F(2), F(8, 3), F(9, 2),
      F(2), F(2), F(11, 3), F(19, 6), F(13, 3), F(23, 6), F(17, 3), F(17, 3), F(19, 6), F(13, 3), F(20, 3), F(2)]
XREF = {8: F(13, 3), 10: F(17, 3), 15: F(25, 6), 16: F(11, 2), 31: F(11, 2), 21: F(8, 3), 25: F(7, 6), 2: F(8, 3)}
CLASS = {"S3a": F(3, 2), "S3b": F(7, 5), "S3c": F(7, 5), "S35a": F(8, 3), "S35b": F(7, 3)}
LEAN83 = {"S3563": F(13, 3), "S39335": F(13, 3), "T653": F(9, 2), "S539335C": F(17, 3), "S95C3": F(19, 6),
          "S395C3": F(13, 3), "S63653": F(17, 3), "S3c": F(7, 5)}
ORIG = M.S.u_coef
assert IPN.M.S is M.S


def lean_table():
    tab = {}
    for nm in M.S.NAMES:
        if nm in CLASS:
            tab[nm] = CLASS[nm]
            continue
        k = R.KEY[nm]
        v = UW[k]
        if k in XREF:
            v = min(v, XREF[k])
        tab[nm] = v
    return tab


def patched(tab):
    def u(variant, key):
        return tab[key] if key in tab else ORIG(variant, key)
    return u


def main():
    kill = set()
    for line in open(W + "scripts/r10f_run80.log"):
        if line.startswith("{"):
            r = json.loads(line)
            if r["verdict"] == "KILL":
                kill.add(tuple(sorted(r["pair"])))

    def dead(x):
        cnt = collections.Counter()
        for k, v in x.items():
            cnt[R.KEY[k]] += v
        ks = sorted(cnt)
        return any((a, b) in kill and (a != b or cnt[a] >= 2) for i, a in enumerate(ks) for b in ks[i:])

    def rules(pts):
        a = [x for x in pts if not R.rows_ok(x)]
        b = [x for x in a if RB.r1_assign(x, mx=False)]
        c = [x for x in b if RB.r1_assign(x, mx=True)]
        d = [x for x in c if not dead(x)]
        return len(pts), len(a), len(c), len(d)

    def fmodel(tab, w):
        M.S.u_coef = patched(tab)
        mm = M.build(17, [], which=18, w=w, split="F2", branch="A", cx=True)
        rows = [(nm, {j: F(c) for j, c in co.items()}, F(b)) for (nm, (co, b)) in mm["rows"]]
        m = {"f": 17, "names": list(M.S.NAMES), "rows": rows, "obj": mm["obj"], "n": len(M.S.NAMES)}
        pts = [{k: v for k, v in p["x"].items() if v} for p in EP.enumerate_points(m, 17)["points"]]
        M.S.u_coef = ORIG
        return rules(pts)

    def pmodel(tab):
        M.S.u_coef = patched(tab)
        allp = {}
        for split, branch in (("P1", "A"), ("P2", "A"), ("P2", "B")):
            n, mx, tot, nodes, pts = IPN.run(17, 17, split, branch, 0, "none")
            for p in pts:
                x = {k: v for k, v in p["x"].items() if v}
                allp[tuple(sorted(x.items()))] = x
        M.S.u_coef = ORIG
        return rules(list(allp.values()))

    LC = lean_table()
    ca = {nm: F(ORIG("C", nm)) for nm in M.S.NAMES}
    up = {nm: (str(ca[nm]), str(LC[nm])) for nm in M.S.NAMES if LC[nm] > ca[nm]}
    down = {nm: (str(ca[nm]), str(LC[nm])) for nm in M.S.NAMES if LC[nm] < ca[nm]}
    print("LC above CA (name: CA, LC):", up, flush=True)
    print("LC below CA (name: CA, LC):", down, flush=True)
    print("run-83 LEAN dict vs LC (name: LEAN83, LC) where different:",
          {nm: (str(v), str(LC[nm])) for nm, v in LEAN83.items() if v != LC[nm]},
          "| names in LC above CA but missing in LEAN83:", sorted(n for n in up if n not in LEAN83), flush=True)
    out = {"up": up, "down": down}
    LK = dict(LC, S63653=F(16, 3))
    for label, tab in (("C", dict(ca)), ("LC", LC), ("LC+K10-9", LK)):
        for w in (6, 0):
            r = fmodel(tab, w)
            out["F_%s_w%d" % (label, w)] = r
            print("=F F2 A %-9s w = %d: points %5d | R1+R5+R35 %5d | MX %5d | MX + pairs %5d" % ((label, w) + r),
                  flush=True)
    for label, tab in (("LC", LC), ("LC+K10-9", LK)):
        r = pmodel(tab)
        out["P_%s_w0" % label] = r
        print("=P Lean setting %-9s w = 0: points %5d | R1+R5+R35 %5d | MX %5d | MX + pairs %5d" % ((label,) + r),
              flush=True)
    base = fmodel(dict(ca), 6)[2]
    price = {}
    for nm in sorted(up):
        tab = dict(ca)
        tab[nm] = LC[nm]
        r = fmodel(tab, 6)
        price[nm] = r[2] - base
        print("price at w = 6 (=F, MX points added by one Lean value): %-9s %s -> %s: +%d" % (nm, up[nm][0], up[nm][1],
                                                                                           r[2] - base), flush=True)
    out["price_w6"] = price
    json.dump({k: (list(v) if isinstance(v, tuple) else v) for k, v in out.items()},
              open(W + "wd9/r10f_s17lean3.json", "w"), indent=1)


if __name__ == "__main__":
    main()
