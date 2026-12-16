"""Exact solver for the [HK] integer programs (problems.json).

For each instance:
  1. LP relaxation optimum (exact simplex, lp_exact.simplex).
  2. Integer optimum by depth-first branch and bound on exact LP bounds (incumbent pruning).
  3. Certificate: branch-and-bound tree proving  max over integers <= target, whose leaves are either
     LP-dual bounds (y >= 0, A^T y >= g, b^T y <= target) or Farkas infeasibility certificates.

Writes results.json (human-readable summary per instance) and certs.json (trees, exact rationals).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I solve_ip.py [ids-regex]
"""
import json
import re
import sys
import time
from fractions import Fraction as F

sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/ip")
from lp_exact import simplex  # noqa: E402

HERE = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/ip"


def parse_q(s):
    if "/" in s:
        p, q = s.split("/")
        return F(int(p), int(q))
    return F(int(s))


def load(path=HERE + "/problems.json"):
    with open(path) as fh:
        return json.load(fh)


def dense_rows(inst):
    n = inst["n"]
    rows, rhs = [], []
    for r in inst["rows"]:
        v = [F(0)] * n
        for j, c in r["coef"]:
            v[j] = parse_q(c)
        rows.append(v)
        rhs.append(parse_q(r["rhs"]))
    return rows, rhs


def dense_obj(inst):
    n = inst["n"]
    c = [F(0)] * n
    for j, g in inst["objective"]:
        c[j] = parse_q(g)
    return c


def lp_value(c, rows, rhs):
    return simplex(c, rows, rhs)


def integer_optimum(c, rows, rhs, n, node_limit=2000000):
    """Depth-first B&B with exact LP bounds. Returns (best_value, best_x, nodes)."""
    best = None
    best_x = None
    nodes = 0
    stack = [[]]
    while stack:
        extra = stack.pop()
        nodes += 1
        if nodes > node_limit:
            raise RuntimeError("node limit exceeded")
        A = rows + [e[0] for e in extra]
        b = rhs + [e[1] for e in extra]
        res = simplex(c, A, b)
        if res["status"] == "infeas":
            continue
        val = res["value"]
        if best is not None and val <= best:
            continue
        x = res["x"]
        frac = None
        for j in range(n):
            if x[j].denominator != 1:
                frac = j
                break
        if frac is None:
            best = val
            best_x = [int(v) for v in x]
            continue
        t = (x[frac].numerator // x[frac].denominator)
        up = ([(1 if k == frac else 0) * F(1) for k in range(n)], F(t))
        dn = ([(-1 if k == frac else 0) * F(1) for k in range(n)], F(-(t + 1)))
        # explore the branch containing the LP point first (pushed last)
        if x[frac] - t >= F(1, 2):
            stack.append(extra + [up])
            stack.append(extra + [dn])
        else:
            stack.append(extra + [dn])
            stack.append(extra + [up])
    return best, best_x, nodes


def certify(c, rows, rhs, n, target, node_limit=2000000):
    """Build the B&B certificate tree proving max <= target. Returns (tree, stats)."""
    stats = {"nodes": 0, "bound": 0, "infeas": 0, "counterexample": 0}

    def node(extra):
        stats["nodes"] += 1
        if stats["nodes"] > node_limit:
            raise RuntimeError("certificate node limit exceeded")
        A = rows + [e[0] for e in extra]
        b = rhs + [e[1] for e in extra]
        res = simplex(c, A, b)
        if res["status"] == "infeas":
            stats["infeas"] += 1
            return {"kind": "infeas", "y": [str(v) for v in res["y"]]}
        val = res["value"]
        if val <= target:
            stats["bound"] += 1
            return {"kind": "bound", "y": [str(v) for v in res["y"]], "lp": str(val)}
        x = res["x"]
        frac = None
        for j in range(n):
            if x[j].denominator != 1:
                frac = j
                break
        if frac is None:
            stats["counterexample"] += 1
            return {"kind": "counterexample", "x": [str(v) for v in x], "lp": str(val)}
        t = (x[frac].numerator // x[frac].denominator)
        up = ([F(1) if k == frac else F(0) for k in range(n)], F(t))
        dn = ([F(-1) if k == frac else F(0) for k in range(n)], F(-(t + 1)))
        return {"kind": "branch", "var": frac, "t": t,
                "le": node(extra + [up]), "ge": node(extra + [dn])}

    tree = node([])
    return tree, stats


def main(argv):
    doc = load()
    pat = re.compile(argv[1]) if len(argv) > 1 else None
    out_results = []
    out_certs = []
    t0 = time.time()
    for inst in doc["instances"]:
        if pat and not pat.search(inst["id"]):
            continue
        ts = time.time()
        rows, rhs = dense_rows(inst)
        c = dense_obj(inst)
        n = inst["n"]
        target = parse_q(inst["target"])
        lp = simplex(c, rows, rhs)
        lp_val = lp["value"] if lp["status"] == "opt" else None
        best, best_x, nodes = integer_optimum(c, rows, rhs, n)
        tree, stats = certify(c, rows, rhs, n, target)
        if best is not None:
            tree_opt, stats_opt = certify(c, rows, rhs, n, best)
        else:
            tree_opt, stats_opt = None, None
        res = {
            "id": inst["id"], "f": inst["f"], "leaf": inst["leaf"], "branch": inst["branch"],
            "variant": inst["variant"],
            "lp_status": lp["status"],
            "lp_opt_g": str(lp_val) if lp_val is not None else None,
            "int_opt_g": str(best) if best is not None else "infeasible",
            "int_opt_x": {inst["var_names"][j]: best_x[j] for j in range(n) if best_x and best_x[j]}
            if best_x else None,
            "target_g": str(target),
            "claim_holds": (best is None) or (best <= target),
            "bb_nodes_opt": nodes, "cert_stats": stats,
            "cert_opt_stats": stats_opt,
            "seconds": round(time.time() - ts, 2),
        }
        out_results.append(res)
        out_certs.append({"id": inst["id"], "target": str(target),
                          "opt": str(best) if best is not None else None,
                          "incumbent_x": best_x,
                          "tree_claim": tree, "tree_opt": tree_opt})
        print(json.dumps({k: res[k] for k in ("id", "lp_opt_g", "int_opt_g", "claim_holds", "bb_nodes_opt",
                                              "seconds")}), flush=True)
    print("total seconds", round(time.time() - t0, 1), flush=True)
    return out_results, out_certs


if __name__ == "__main__":
    res, certs = main(sys.argv)
    tag = sys.argv[2] if len(sys.argv) > 2 else "all"
    with open(HERE + f"/results_{tag}.json", "w") as fh:
        json.dump(res, fh, indent=1)
    with open(HERE + f"/certs_{tag}.json", "w") as fh:
        json.dump(certs, fh)
