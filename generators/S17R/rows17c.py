"""S17R step 2, run 3 (LISTED APART): detour-sum check with pseudoclusters, on the survivors of runs 1/2.

Inputs used (none of them Lean today):
  3.4(2) at 17: distinct clusters of Pi_f with types in =F are vertex-disjoint (already an input of the no-case IP,
         through the =F M-row (18); exception (5,9,3,5^3): use its (9,3,5^3) sub-cluster).
  3.14 as stated in [HK]: the pseudocluster (3,9) is disjoint from clusters of types (3,5^3), (3,5,6,3), (6,3,6),
         (3,9,3,5^3); (3,10) is disjoint from (6,3,6).  NEW input (HK: 'verified using 1.3 and 2.3(0)').
  4.1 Omega sets (TEXT ∩ APP of types_frozen) and the HK 4.3 combination of disjoint detours, extended to the
         pseudoclusters: Omega(3,9) = {0,1,6,7} (T: 18; star f,T,g: 23; g: 24), Omega(3,10) = {0,1,7,8}.
PROVED facts used: S3b, S3c, S35b 3-faces have no 9-flank, S3a, S35a 3-faces have no 10-flank (flank premise), so
their 3-faces (Omega {0,1}) are disjoint from a (3,9) resp. (3,10) pseudocluster built on another 3-face; a 9-face
and a 10-face neighbour are always adjacent (3-tree, 17 + 9 + 10 = 36), so (3,9) and (3,10) are never combined.
Worst case over flank sharing: only one pseudocluster per family; the other A-faces are not used; for (3,10) one
3-face of S3b/S3c/S35b may sit on the other side of the 10-face (each choice tried; a kill needs all choices).
A point dies if 15 = 32 - 17 is a sum of one value from each chosen object.
Usage: python3 -I rows17c.py out.json
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rows17 as R  # noqa: E402

L9 = {"S35C", "S3563", "S636", "S39335C"}
L10 = {"S636"}
TOBJ = {"S3a", "S3b", "S3c", "S35a", "S35b"}


def omega(name):
    k = R.KEY[name]
    if name == "S5935C":
        k = 28
    return sorted(set(R.TF.TEXT_OMEGA[k]) & set(R.TF.APP_OMEGA[k]))


def sumset(objs, cap=40):
    reach = {0}
    for om in objs:
        reach = {a + b for a in reach for b in om if a + b <= cap}
    return reach


def fam9(x):
    if x.get("S3a", 0) + x.get("S35a", 0) == 0:
        return None
    objs = [[0, 1, 6, 7]]
    for k in L9:
        objs += [omega(k)] * x.get(k, 0)
    for k in ("S3b", "S3c", "S35b"):
        objs += [[0, 1]] * x.get(k, 0)
    return objs


def fam10_options(x):
    if x.get("S3b", 0) == 0:
        return []
    base = [[0, 1, 7, 8]]
    for k in L10:
        base += [omega(k)] * x.get(k, 0)
    for k in ("S3a", "S35a"):
        base += [[0, 1]] * x.get(k, 0)
    others = {"S3b": x.get("S3b", 0) - 1, "S3c": x.get("S3c", 0), "S35b": x.get("S35b", 0)}
    opts = []
    sharers = [None] + [k for k in others if others[k] > 0]
    for sh in sharers:
        objs = list(base)
        for k, c in others.items():
            c2 = c - (1 if k == sh else 0)
            objs += [[0, 1]] * c2
        opts.append(objs)
    return opts


def killed(x):
    f9 = fam9(x)
    if f9 is not None and 15 in sumset(f9):
        return "F9"
    opts = fam10_options(x)
    if opts and all(15 in sumset(o) for o in opts):
        return "F10"
    return None


def main():
    R.TD = R.type_data()
    v2 = json.load(open("rows17b_v2.json"))
    out = {}
    for w in (6, 0):
        for mode in ("proved", "mx"):
            pts = v2["w%d" % w][mode]
            surv, by = [], {}
            kills = {}
            for p in pts:
                x = p["x"]
                k = killed(x)
                if k:
                    kills[k] = kills.get(k, 0) + 1
                    continue
                surv.append(p)
                by[p["why"]] = by.get(p["why"], 0) + 1
            print("w = %d, rows %-6s + detour check: %d -> %d (kills %s)" % (w, mode, len(pts), len(surv), kills))
            for t in sorted(by, key=lambda t: -by[t]):
                print("     %-48s %d" % (t, by[t]))
            out["w%d_%s" % (w, mode)] = {"survivors": surv, "by_why": by, "kills": kills}
    print("Omega sets used:", {k: omega(k) for k in sorted(L9 | L10)})
    json.dump(out, open(sys.argv[1], "w"), indent=1, default=str)


if __name__ == "__main__":
    main()
