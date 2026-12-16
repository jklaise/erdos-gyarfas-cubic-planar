"""S17R step 2: new rows at |f| = 17 (from Lean-proved lemmas + named inputs) tested on CA's no-case IP.

Read only: CA/ca_model.py, CA/enum_points.py, ip/hkip_spec.py, types_frozen_2026-11-29.py, RTS/cov17_out.json,
RTS/cov17_w0.json. Writes only into this folder (argument 1 = output json).

1. Type data per IP variable from types_frozen: chain face sizes, sides of chain 3- and 9-faces (inside face size or
   'out'); flank classes of S3a/S3b/S3c/S35a/S35b from the flank premise (S17R step 0).
2. Points: CA's exact enumerator on the no-case IP at 17 (rows (13), F-split F2, M-row (18), branch A, cx=True), w = 6
   and w = 0, all points with total > 13. 'why' = RTS's tag (cov17_out.json / cov17_w0.json 'missing'), else 'covered'.
3. Rows (see S17R_LOG.md): R1 (cases n9 <= 1 / n9 = 2), R5, R35 -> survivors per 'why'.
4. Cross-check: the same rows as LINEAR rows in the enumerator, one run per R1 case; union of the two point sets
   must equal the filtered list.
"""
import json
import os
import sys
from fractions import Fraction as F

ROOT = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean"
sys.path.insert(0, ROOT + "/CA")
sys.path.insert(0, ROOT)
import ca_model as M  # noqa: E402
import enum_points as EP  # noqa: E402
import importlib.util  # noqa: E402

_spec = importlib.util.spec_from_file_location("types_frozen", ROOT + "/types_frozen_2026-11-29.py")
TF = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(TF)

S = M.S
NAMES = list(S.NAMES)

KEY = {"S3a": 1, "S3b": 1, "S3c": 1, "S35a": 2, "S35b": 2, "S5": 3, "S353": 4, "S636": 5, "S6365": 6, "S36633": 7,
       "S3563": 8, "S636633": 9, "S63653": 10, "S36": 11, "S365": 12, "S9353": 13, "S393953": 14, "S39335": 15,
       "S53935": 16, "S3663663": 17, "S36563": 18, "S936": 19, "S3936": 20, "S35C": 21, "T6": 22, "T65": 23,
       "T653": 24, "T6656": 25, "T66566": 26, "T663": 27, "S9335C": 28, "S39335C": 29, "S5935C": 30,
       "S539335C": 31, "S5C39335C": 32, "S95C3": 33, "S395C3": 34, "SBIG": 35, "T9": 36}
# flank premise (step 0): possible outside flank lengths of the 3-face of the classes of types 1 and 2.
#   'nine'  = the flank is a 9-face; 'not9' = never a 9-face and never a 5-face; for type 2 the inside side is F (5).
FLANK = {"S3a": ("nine", "not9"), "S3b": ("not9", "not9"), "S3c": ("not9", "not9"),
         "S35a": ("nine",), "S35b": ("not9",)}


def type_data():
    spec = {s["key"]: s for s in TF.SPECS}
    out = {}
    for nm in NAMES:
        s = spec[KEY[nm]]
        cs = list(s["csizes"])
        n = len(cs)
        d = {"chain": cs, "c3": cs.count(3), "c5": cs.count(5), "c9": cs.count(9)}
        sides3 = []   # per chain 3-face: (left, right), each an int (inside face size) or 'out' / premise tag
        sides9 = []
        for i, c in enumerate(cs):
            left = cs[i - 1] if i > 0 else "out"
            right = cs[i + 1] if i + 1 < n else "out"
            if c == 3:
                sides3.append((left, right))
            if c == 9:
                sides9.append((left, right))
        if nm in FLANK:
            # replace the 'out' sides by the premise tags
            if KEY[nm] == 1:
                sides3 = [FLANK[nm]]
            else:   # type 2: chain [3, 5]: T's left side is outside, right side F
                sides3 = [(FLANK[nm][0], 5)]
        d["sides3"] = sides3
        d["sides9"] = sides9
        # A-faces: 3-faces with a 9-flank by the premise (S3a, S35a)
        d["A"] = 1 if nm in ("S3a", "S35a") else 0
        # B3: chain 3-faces that cannot have a 9-face neighbour (both sides known and != 9)
        def known_not9(t):
            return t == "not9" or (isinstance(t, int) and t != 9)
        d["B3"] = sum(1 for (l, r) in sides3 if known_not9(l) and known_not9(r))
        # ins9: inside sides of chain 9-faces; s59: inside sides of chain 9-faces that are 5-faces
        d["ins9"] = sum(1 for (l, r) in sides9 for t in (l, r) if isinstance(t, int))
        d["s59"] = sum(1 for (l, r) in sides9 for t in (l, r) if t == 5)
        # Free3: chain 3-faces whose two sides are known non-5 faces
        def known_not5(t):
            return t in ("nine", "not9") or (isinstance(t, int) and t != 5)
        d["free3"] = sum(1 for (l, r) in sides3 if known_not5(l) and known_not5(r))
        out[nm] = d
    return out


TD = None


def agg(x, field):
    return sum(TD[k][field] * c for k, c in x.items())


def derived(x):
    return {"N3": agg(x, "c3"), "N5": agg(x, "c5"), "N9c": agg(x, "c9"), "A": agg(x, "A"), "B3": agg(x, "B3"),
            "ins9": agg(x, "ins9"), "s59": agg(x, "s59"), "free3": agg(x, "free3")}


def r1_case1(d):
    return d["A"] + d["ins9"] <= 2 and d["N9c"] <= 1


def r1_case2(d):
    return d["N3"] + d["s59"] <= 4 and d["B3"] == 0 and d["N9c"] <= 2


def rows_ok(x, use=("R1", "R5", "R35")):
    d = derived(x)
    fails = []
    if "R1" in use and not (r1_case1(d) or r1_case2(d)):
        fails.append("R1")
    if "R5" in use and d["N5"] > 4:
        fails.append("R5")
    if "R35" in use and d["N5"] >= 4 and d["free3"] > 2:
        fails.append("R35")
    return fails


def key(x):
    return tuple(sorted((k, c) for k, c in x.items() if c))


def model(w, extra=()):
    mm = M.build(17, [], which=18, w=w, split="F2", branch="A", cx=True)
    rows = [(nm, {j: F(c) for j, c in co.items()}, F(b)) for (nm, (co, b)) in mm["rows"]]
    for (nm, coefs, rhs) in extra:
        rows.append((nm, {S.IDX[k]: F(c) for k, c in coefs.items() if c}, F(rhs)))
    return {"f": 17, "names": NAMES, "rows": rows, "obj": mm["obj"], "n": len(NAMES)}


def lin(field, rhs, name, scale=1, plus=None):
    co = {k: scale * TD[k][field] for k in NAMES if TD[k][field]}
    if plus:
        for (f2, s2) in plus:
            for k in NAMES:
                if TD[k][f2]:
                    co[k] = co.get(k, 0) + s2 * TD[k][f2]
    return (name, co, rhs)


def linear_rows(case):
    rows = [lin("c5", 4, "R5"), lin("free3", 26, "R35L", plus=[("c5", 6)])]
    if case == 1:
        rows += [lin("A", 2, "R1.I:A+ins9", plus=[("ins9", 1)]), lin("c9", 1, "R1.I:N9c")]
    else:
        rows += [lin("c3", 4, "R1.II:N3+s59", plus=[("s59", 1)]), lin("B3", 0, "R1.II:B3"), lin("c9", 2, "R1.II:N9c")]
    return rows


def main():
    global TD
    TD = type_data()
    out = {"type_data": TD}
    why = {}
    for w, fn in ((6, "cov17_out.json"), (0, "cov17_w0.json")):
        dd = json.load(open(os.path.join(ROOT, "RTS", fn)))
        why[w] = {key(p["x"]): p["why"] for p in dd["F2A"]["missing"]}
    for w in (6, 0):
        res = EP.enumerate_points(model(w), 17)
        pts = res["points"]
        tags = {}
        surv = []
        fails_by = {}
        for p in pts:
            x = {k: v for k, v in p["x"].items() if v}
            t = why[w].get(key(x), "covered")
            tags[t] = tags.get(t, 0) + 1
            fl = rows_ok(x)
            for r in fl:
                fails_by[r] = fails_by.get(r, 0) + 1
            if not fl:
                surv.append({"x": x, "total": p["total"], "why": t, "d": derived(x)})
        print("\n== w = %d: %d points with total > 13 (no case row); %d with an RTS tag" % (w, len(pts),
              sum(v for k, v in tags.items() if k != "covered")))
        print("   points failing each row:", fails_by)
        print("   survivors of R1 + R5 + R35:", len(surv))
        st = {}
        for s in surv:
            st[s["why"]] = st.get(s["why"], 0) + 1
        allt = sorted(tags, key=lambda t: -tags[t])
        print("   %-48s %8s %9s" % ("why (RTS)", "before", "survive"))
        for t in allt:
            print("   %-48s %8d %9d" % (t, tags[t], st.get(t, 0)))
        # cross-check with linear rows (two R1 cases)
        lin_set = set()
        for case in (1, 2):
            r2 = EP.enumerate_points(model(w, linear_rows(case)), 17)
            lin_set |= {key({k: v for k, v in q["x"].items() if v}) for q in r2["points"]}
        filt_set = {key(s["x"]) for s in surv}
        print("   linear-row enumeration (union of the two R1 cases): %d points; equal to the filter list: %s"
              % (len(lin_set), lin_set == filt_set))
        out["w%d" % w] = {"n": len(pts), "tags": tags, "fails_by": fails_by, "survivors": surv,
                          "survivors_by_why": st, "linear_union": len(lin_set), "linear_equal": lin_set == filt_set}
    json.dump(out, open(sys.argv[1], "w"), indent=1, default=str)


if __name__ == "__main__":
    main()
