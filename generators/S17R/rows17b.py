"""S17R step 2, run 2: exact side-assignment check of row R1 (cross-check of the linear R1 cases), and the
maximality rows MX1-MX3 (LISTED APART: they need PiF maximality and an embedding of a bigger type).

R1 by assignment: choose n9 in {N9c, ..., 2} (n9 >= 3 is allowed only when N3 = 0). The 9-face neighbours are the
chain 9-faces (inside sides pre-filled by their own cluster faces, outside sides free) plus n9 - N9c flank 9-faces
(2 free sides each). Tokens that must sit on a free side: n9 <= 1: the A-faces (S3a T, S35a T); n9 = 2: every
3-face neighbour that is not already an inside side of a chain 9 (a 3-face with no possible 9-flank kills the case).
A point passes R1 if some n9 admits an injective token -> free side assignment.
MX (only with --mx): MX1 the side-mate of an S35a T is not a 3-face; MX2 an S3a T is not on the outside side of a
chain 9 of types 13, 19, 28, 33, an S35a T not on that of types 13, 19, 28; MX3 (n9 = 2) the outside 3-face of S353,
S35C, S36 is not the side-mate of an S3a T.
Usage: python3 -I rows17b.py out.json
"""
import itertools
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rows17 as R  # noqa: E402

MX_S3A_BAD_CHAIN = {13, 19, 28, 33}
MX_S35A_BAD_CHAIN = {13, 19, 28}
MX3_TYPES = {"S353", "S35C", "S36"}


def instances(x):
    """Cluster instances: list of (name, index)."""
    out = []
    for k, c in sorted(x.items()):
        for i in range(c):
            out.append((k, i))
    return out


def build(x, n9):
    TD = R.TD
    sides = []      # free sides: dict(nine=id, kind='chain'/'flank', key=type key, mate=content of the other side)
    nine = 0
    pre3 = 0
    nN3 = 0
    tokens_all = []   # 3-faces that are not inside sides of chain 9s: (name, role)
    b3 = 0
    for (k, i) in instances(x):
        d = TD[k]
        nN3 += d["c3"]
        for (l, r) in d["sides9"]:
            for (s, other) in ((l, r), (r, l)):
                if s == "out":
                    sides.append({"nine": nine, "kind": "chain", "key": R.KEY[k], "mate": other})
            nine += 1
        # 3-faces of this cluster
        for (l, r) in d["sides3"]:
            if l == 9 or r == 9:
                pre3 += 1
                continue
            role = "A35" if k == "S35a" else ("A3" if k == "S3a" else k)
            nb = (l in ("not9",) or (isinstance(l, int) and l != 9)) and (r in ("not9",) or (isinstance(r, int) and r != 9))
            if nb:
                b3 += 1
                role = "B3"
            tokens_all.append(role)
    n9c = nine
    if n9 < n9c:
        return None
    for j in range(n9 - n9c):
        sides.append({"nine": nine, "kind": "flank", "key": None, "mate": "free"})
        sides.append({"nine": nine, "kind": "flank", "key": None, "mate": "free"})
        nine += 1
    return sides, tokens_all, b3, nN3


def feasible_case(x, n9, mx):
    b = build(x, n9)
    if b is None:
        return False
    sides, tokens_all, b3, nN3 = b
    if n9 <= 1:
        tokens = [t for t in tokens_all if t in ("A3", "A35")]
    else:
        if b3:
            return False
        tokens = list(tokens_all)
    if len(tokens) > len(sides):
        return False
    # injective assignment with MX constraints (tiny: <= 4 tokens)
    for perm in itertools.permutations(range(len(sides)), len(tokens)):
        ok = True
        occ = {}
        for t, si in zip(tokens, perm):
            occ[si] = t
        if mx:
            for t, si in zip(tokens, perm):
                s = sides[si]
                if t == "A3" and s["kind"] == "chain" and s["key"] in MX_S3A_BAD_CHAIN:
                    ok = False
                if t == "A35" and s["kind"] == "chain" and s["key"] in MX_S35A_BAD_CHAIN:
                    ok = False
                if t == "A35":
                    if s["kind"] == "chain" and s["mate"] == 3:
                        ok = False
                    if s["kind"] == "flank":
                        mates = [sj for sj in range(len(sides)) if sj != si and sides[sj]["nine"] == s["nine"]]
                        if any(sj in occ for sj in mates):
                            ok = False
                if n9 == 2 and t in MX3_TYPES and s["kind"] == "flank":
                    mates = [sj for sj in range(len(sides)) if sj != si and sides[sj]["nine"] == s["nine"]]
                    if any(occ.get(sj) == "A3" for sj in mates):
                        ok = False
                if not ok:
                    break
        if ok:
            return True
    return False


def r1_assign(x, mx=False):
    d = R.derived(x)
    if d["N3"] == 0:
        return True
    return any(feasible_case(x, n9, mx) for n9 in range(0, 3))


def main():
    R.TD = R.type_data()
    v1 = json.load(open("rows17_v1.json"))
    out = {}
    for w in (6, 0):
        res = R.EP.enumerate_points(R.model(w), 17)
        pts = res["points"]
        why = {}
        import os
        fn = "cov17_out.json" if w == 6 else "cov17_w0.json"
        dd = json.load(open(os.path.join(R.ROOT, "RTS", fn)))
        why = {R.key(p["x"]): p["why"] for p in dd["F2A"]["missing"]}
        v1set = {R.key(s["x"]) for s in v1["w%d" % w]["survivors"]}
        res_tab = {}
        for mode in ("proved", "mx"):
            surv = []
            for p in pts:
                x = {k: v for k, v in p["x"].items() if v}
                ok = r1_assign(x, mx=(mode == "mx"))
                d = R.derived(x)
                ok = ok and d["N5"] <= 4 and not (d["N5"] >= 4 and d["free3"] > 2)
                if ok:
                    surv.append({"x": x, "total": p["total"], "why": why.get(R.key(x), "covered")})
            st = {}
            for s in surv:
                st[s["why"]] = st.get(s["why"], 0) + 1
            res_tab[mode] = (surv, st)
            sset = {R.key(s["x"]) for s in surv}
            print("w = %d, %-6s: survivors %d%s" % (w, mode, len(surv),
                  ("; equal to run-1 R1+R5+R35 list: %s" % (sset == v1set)) if mode == "proved" else ""))
        tags = {}
        for p in pts:
            t = why.get(R.key({k: v for k, v in p["x"].items() if v}), "covered")
            tags[t] = tags.get(t, 0) + 1
        print("   %-48s %7s %8s %8s" % ("why (RTS)", "before", "proved", "with MX"))
        for t in sorted(tags, key=lambda t: -tags[t]):
            print("   %-48s %7d %8d %8d" % (t, tags[t], res_tab["proved"][1].get(t, 0), res_tab["mx"][1].get(t, 0)))
        out["w%d" % w] = {"proved": res_tab["proved"][0], "mx": res_tab["mx"][0], "tags": tags,
                          "proved_by_why": res_tab["proved"][1], "mx_by_why": res_tab["mx"][1]}
    json.dump(out, open(sys.argv[1], "w"), indent=1, default=str)


if __name__ == "__main__":
    main()
