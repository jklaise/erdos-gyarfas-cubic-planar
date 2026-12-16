"""Complete enumeration of the integer points of a leaf with total > |f| - 4 (points that refute the leaf).

Rows come from ca_model.py (build for 17 and 18 leaves, small_instance for 9 to 11) and from the sub-branch rows
defined below. Scaled gains G_j = 30 * g_j (integers). Threshold: total > f - 4  <=>  3 * T > S * (2f - 12), S = 30.

Method (depth-first search with exact pruning):
  - Unary rows give lower and upper bounds for each variable. The capacity row (13) bounds the others.
  - Variables are ordered by G_j / p_j, decreasing.
  - A node is pruned when  T + (fractional knapsack bound over the rest, capacity row only)  cannot exceed the
    threshold. The bound is valid for every completion, because it drops rows.
  - Rows with nonnegative coefficients (M-rows, capacity, '<=' sums) prune when their partial sum exceeds the rhs.
  - Every leaf is checked against all rows exactly (integers).
Completeness: a feasible point with 3T > thr is never pruned, because every prune is valid for all its completions.

Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I enum_points.py <leaf-id> [...]
Writes out/enum_<leaf-id>.json (same keys as PK17/out/enum_<point>.json, plus f, branch, split, form, description).
"""
import json
import math
import os
import sys
import time
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ca_model as M  # noqa: E402
import smalln_cf as SN  # noqa: E402

SCALE = 30


# ------------------------------------------------------------------ leaf definitions
def _zeros(m, names):
    return [("zero", {i: F(1)}, F(0)) for i in _idx(m, names)]


def _le(m, names, k):
    j = _idx(m, names)
    return [("le", {i: F(1) for i in j}, F(k))] if j else []


def _ge(m, names, k):
    j = _idx(m, names)
    return [("ge", {i: F(-1) for i in j}, F(-k))] if j else []


def _eq(m, names, k):
    return _le(m, names, k) + _ge(m, names, k)


def _idx(m, names):
    ix = {nm: j for j, nm in enumerate(m["names"])}
    return [ix[nm] for nm in names if nm in ix]


def small_leaf(n, branch, mode, extra=None, drop_names=()):
    """smalln_cf rows with optional stated sub-branch rows (run_small_audit.py definitions)."""
    m = M.small_instance(n, branch, mode)
    rows = [(nm, c, b) for (nm, (c, b)) in [(r[0], r[1]) for r in m["rows"]]]
    rows = [(nm, c, b) for (nm, c, b) in rows]
    out = {"names": m["names"], "obj": m["obj"], "n": len(m["names"]), "rows": []}
    for (nm, (c, b)) in m["rows"]:
        out["rows"].append((nm, {i: F(v) for i, v in c.items()}, F(b)))
    if extra is not None:
        out["rows"] += [("extra:" + k, c, b) for (k, c, b) in extra(out)]
    return out


def leaf_defs():
    """Return {leaf_id: (kind, args, description)} for every failing leaf in scope."""
    d = {}
    # ---- size 9 (smalln_cf, =F mode), primary branches fail
    d["f9-A-primary"] = ("small", (9, "A", "F", None), "smalln_cf =F, branch A (|Pi_F| <= 1)")
    d["f9-B-primary"] = ("small", (9, "B", "F", None), "smalln_cf =F, branch B (|Pi_F| >= 2, M-row)")

    # ---- size 10 (=F mode, licensed by 3.4(2) at k = 10)
    d["f10-A-primary"] = ("small", (10, "A", "F", None), "smalln_cf =F, branch A")
    d["f10-B-primary"] = ("small", (10, "B", "F", None), "smalln_cf =F, branch B")

    def f10_stated(extra_name):
        def ex(m):
            A = ["S365", "S3563", "T66566"]
            B = ["S36", "S636"]
            C = ["S35C"]
            D = ["S353"]
            E = ["S35_a", "S35_b"]
            Fs = ["S5"]
            S3 = ["S3_a", "S3_c"]
            C5 = ["S5", "S35C", "S35_a", "S35_b", "S353", "S3563", "S365", "T66566"]
            rows = _le(m, C5, 1)  # item 1: at most one 5-face
            if extra_name == "main-EQ5":
                rows += _zeros(m, A + B + C + D + E + Fs) + _eq(m, S3, 5)
            if extra_name == "f1-noE17":
                rows += _zeros(m, A + B + C + D + E) + _eq(m, Fs, 1)
            return rows
        return ex

    d["f10-B-main-EQ5"] = ("small", (10, "B", "F", f10_stated("main-EQ5")), "branch B with item 1 and the S(3)=5 sub-branch (item 3, UNCLEAR)")
    d["f10-B-f1-noE17"] = ("small", (10, "B", "F", f10_stated("f1-noE17")), "branch B with item 1 and f1 without the E17 bound")
    d["f10-A-P-sens"] = ("small", (10, "A", "P", None), "sensitivity: =P mode at 10, branch A")
    d["f10-B-P-sens"] = ("small", (10, "B", "P", None), "sensitivity: =P mode at 10, branch B")

    # ---- size 11 (=P mode, licensed by 3.4(3))
    d["f11-A-primary"] = ("small", (11, "A", "P", None), "smalln_cf =P, branch A")
    d["f11-B-primary"] = ("small", (11, "B", "P", None), "smalln_cf =P, branch B")
    d["f11-B-hypF"] = ("small", (11, "B", "F", None), "hypothetical =F mode at 11, branch B (not licensed)")

    def f11_count_only(m):
        return _eq(m, ["S636", "S95C3", "S936"], 1)

    def f11_B_noS3(m):
        dz = ["S636", "S95C3", "S936", "S36", "S35C", "S353", "S35_a", "S35_b"]
        return _zeros(m, dz) + _ge(m, ["S5", "T6656"], 1)

    def f11_B_d_no9(m):
        return (_zeros(m, ["S636", "S95C3", "S936", "S36", "S35C", "S353"]) + _eq(m, ["S35_a", "S35_b"], 1)
                + _le(m, ["S3_a", "S3_b", "S3_c"], 1))

    d["f11-A-count-only"] = ("small", (11, "A", "P", f11_count_only), "branch A with item 6 read as the count only (UNCLEAR)")
    d["f11-B-final-i-noS3"] = ("small", (11, "B", "P", f11_B_noS3), "branch B with item 10(i) without its S(3) bound (E20)")
    d["f11-B-d-no9face"] = ("small", (11, "B", "P", f11_B_d_no9), "branch B, item 9 without the unsupported 9-face claim")

    # ---- size 17 (corrected model without the WRONG zeros (48), (52) and the (58) bound: CX drop)
    for leaf in ("L1.1", "L2.1.1", "L2.1.2.1", "L2.1.2.2.a", "L2.1.2.2.b", "L2.1.2.2.c",
                 "L2.2.1", "L2.2.2.1", "L2.2.2.2.a", "L2.2.2.2.b"):
        d["f17-%s-F2A-cx" % leaf] = ("build", (17, leaf, 18, 6, "F2", "A", True), "corrected F2 branch A, CX drop (C1 with (18), w 6)")
    return d


def build_leaf(kind, args):
    if kind == "small":
        n, br, mode, extra = args
        m = small_leaf(n, br, mode, extra=extra)
        return {"f": n, "names": m["names"], "rows": m["rows"], "obj": m["obj"], "n": m["n"]}
    if kind == "build":
        f, leaf, which, w, split, branch, cx = args
        mm = M.build(f, [leaf], which=which, w=w, split=split, branch=branch, cx=cx)
        names = list(M.S.NAMES)
        rows = [(nm, {j: F(c) for j, c in co.items()}, F(b)) for (nm, (co, b)) in mm["rows"]]
        return {"f": f, "names": names, "rows": rows, "obj": mm["obj"], "n": len(names)}
    raise ValueError(kind)


# ------------------------------------------------------------------ enumeration
def enumerate_points(model, f):
    n = model["n"]
    names = model["names"]
    rows = []
    for (nm, c, b) in model["rows"]:
        ci = [0] * n
        for j, v in c.items():
            v = F(v)
            assert v.denominator == 1, (nm, v)
            ci[j] = int(v)
        bi = F(b)
        assert bi.denominator == 1, (nm, bi)
        rows.append((nm, ci, int(bi)))
    G = []
    for j in range(n):
        g = F(model["obj"].get(j, 0)) * SCALE
        assert g.denominator == 1, (names[j], g)
        G.append(int(g))
    cap = [r for r in rows if r[0] == "(13)"]
    assert len(cap) == 1
    p = cap[0][1]
    cap_rhs = cap[0][2]
    thr3 = SCALE * (2 * f - 12)          # 3 * T > thr3  <=>  total > f - 4

    # bounds from unary rows
    lb = [0] * n
    ub = [None] * n
    for (nm, ci, b) in rows:
        nz = [j for j in range(n) if ci[j] != 0]
        if len(nz) == 1:
            j = nz[0]
            cj = ci[j]
            if cj > 0:
                v = math.floor(F(b, cj))
                ub[j] = v if ub[j] is None else min(ub[j], v)
            else:
                v = math.ceil(F(b, cj))
                lb[j] = max(lb[j], v)
    for j in range(n):
        capub = cap_rhs // p[j] if p[j] > 0 else 0
        ub[j] = capub if ub[j] is None else min(ub[j], capub)
    infeasible_box = any(lb[j] > ub[j] for j in range(n))
    res = {"n": n, "names": names, "G": G, "p": p}
    if infeasible_box:
        res.update({"count": 0, "points": [], "nodes": 0, "candidates": [], "zero": list(names)})
        return res

    # monotone rows: all coefficients >= 0 (a partial sum above the rhs can never recover)
    mono = [r for r in rows if r[0] != "(13)" and all(v >= 0 for v in r[1])]
    other = [r for r in rows if r[0] != "(13)" and not all(v >= 0 for v in r[1])]

    # base point x = lb
    base_used = sum(p[j] * lb[j] for j in range(n))
    base_T = sum(G[j] * lb[j] for j in range(n))
    base_sums = [sum(r[1][j] * lb[j] for j in range(n)) for r in mono]
    if base_used > cap_rhs or any(base_sums[k] > mono[k][2] for k in range(len(mono))):
        res.update({"count": 0, "points": [], "nodes": 0, "candidates": [], "zero": []})
        return res

    # free variables: extra range ub - lb > 0 and G > 0 (every G_j > 0 in this model; checked)
    free = [j for j in range(n) if ub[j] - lb[j] > 0]
    zero = [j for j in range(n) if ub[j] - lb[j] == 0]
    assert all(G[j] > 0 for j in free), "non-positive gain on a free variable"
    order = sorted(free, key=lambda j: (-F(G[j], p[j]), j))
    m = len(order)
    extra_box = [ub[j] - lb[j] for j in range(n)]

    def frac_bound(i, cap):
        tot = F(0)
        c = F(cap)
        for k in range(i, m):
            j = order[k]
            take = min(F(extra_box[j]), c / p[j])
            if take <= 0:
                if c <= 0:
                    break
                continue
            tot += take * G[j]
            c -= take * p[j]
            if c <= 0:
                break
        return tot

    x = list(lb)
    pts = []
    nodes = [0]

    def leaf_ok():
        for (nm, ci, b) in rows:
            s = 0
            for j in range(n):
                if ci[j]:
                    s += ci[j] * x[j]
            if s > b:
                return False
        return True

    mono_c = [r[1] for r in mono]
    mono_b = [r[2] for r in mono]

    def dfs(i, used, T, sums):
        nodes[0] += 1
        if i == m:
            if 3 * T > thr3 and leaf_ok():
                pts.append((list(x), T))
            return
        bound = T + frac_bound(i, cap_rhs - used)
        if 3 * bound <= thr3:
            return
        j = order[i]
        maxk = min(extra_box[j], (cap_rhs - used) // p[j])
        for k in range(maxk, -1, -1):
            ok = True
            new_sums = []
            for r in range(len(mono)):
                s = sums[r] + k * mono_c[r][j]
                if s > mono_b[r]:
                    ok = False
                    break
                new_sums.append(s)
            if not ok:
                continue
            x[j] = lb[j] + k
            dfs(i + 1, used + k * p[j], T + k * G[j], new_sums)
        x[j] = lb[j]

    dfs(0, base_used, base_T, base_sums)
    out = []
    for (xs, T) in pts:
        cnt = {names[j]: xs[j] for j in range(n) if xs[j]}
        total = F(f, 3) + F(T, SCALE)
        out.append({"x": cnt, "total": str(total), "scaled": T})
    res.update({"count": len(out), "points": out, "nodes": nodes[0],
                "candidates": [names[j] for j in order], "zero": [names[j] for j in zero],
                "lb": {names[j]: lb[j] for j in range(n) if lb[j]}, "ub": {names[j]: ub[j] for j in range(n) if ub[j] != 0}})
    return res


def write_leaf(leaf_id, kind, args, desc):
    t0 = time.time()
    model = build_leaf(kind, args)
    f = model["f"]
    res = enumerate_points(model, f)
    tot = [F(p_["total"]) for p_ in res["points"]]
    doc = {"point": leaf_id, "leaf": leaf_id, "f": f, "description": desc, "scale": SCALE,
           "thr": str(SCALE * (2 * f - 12)), "threshold_scaled_over3": str(F(SCALE * (2 * f - 12), 3)),
           "candidates": res["candidates"], "zero": res["zero"], "nodes": res["nodes"], "count": res["count"],
           "max_listed_total": (str(max(tot)) if tot else None),
           "threshold_total_above": str(f - 4), "lb": res.get("lb", {}), "ub": res.get("ub", {}),
           "points": res["points"], "sec": round(time.time() - t0, 2)}
    path = os.path.join(HERE, "out", "enum_%s.json" % leaf_id)
    json.dump(doc, open(path, "w"), indent=1)
    print(leaf_id, "f", f, "count", res["count"], "nodes", res["nodes"], "max", doc["max_listed_total"],
          "sec", doc["sec"], flush=True)
    return doc


if __name__ == "__main__":
    defs = leaf_defs()
    want = sys.argv[1:] if len(sys.argv) > 1 else list(defs.keys())
    for leaf_id in want:
        if leaf_id == "ALL":
            continue
        kind, args, desc = defs[leaf_id]
        write_leaf(leaf_id, kind, args, desc)
