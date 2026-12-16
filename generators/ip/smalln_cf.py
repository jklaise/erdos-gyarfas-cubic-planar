"""CF version (C4-out, the provable one): contact-free sets Omega^CF and M^CF for the seven contact types.
Integer programs for 9 <= |f| <= 15 (replacing the hand case analysis of [HK] 5.6, blueprint 3.9).

Model per |f| = n (alpha = 16, d = 16 - n):
  Types: X is allowed iff d is NOT in the witnessed set Omega^u(X) (wit_sets.json; blueprint 3.9 rule, with
         the witnessed sets, which are realized extensions). Variables x_X = |S_X| for allowed X, split as
         Table 5.4 requires at this size (item 1: (3) at n=10 has classes 6/5, 4/3; for n >= 11 classes
         3/2, 7/5, 4/3; item 3: (3,5) for n >= 10 has classes 8/3, 7/3). Values u (chf) from the Table 5.4
         column for |f| = 9 (n = 9) or |f| >= 10 (n >= 10), corrected |P| (p).
  Constraints: (13)  sum p x <= n  (3.4(1): the paths P(c) are disjoint; V_s >= 0).
               (4.5(1), split on |Pi_P|): branch A: sum_{X in =P} x_X <= 1 (no M-constraint);
                                        branch B: sum_{X in =P} x_X >= 2 and sum_{X in =P} M_X x_X <= 15 - n
                                                  (beta = 0, witnessed M_X = max Omega^u).
  Objective: T = n/3 + sum g x, g = u - p/3; claim T <= n - 4  <=>  sum g x <= (2/3) n - 4.
Variant W (witnessed M, beta = 0), i.e. the variant the blueprint's O10 asks for.
Writes problems_smalln.json (same schema as problems_all.json), results_smalln.json, certs_smalln.json.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I smalln.py
"""
import json
import sys
from fractions import Fraction as F

HERE = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/ip"
sys.path.insert(0, HERE)
import solve_ip as SI  # noqa: E402
from lp_exact import simplex  # noqa: E402

W = json.load(open(HERE + "/wit_sets.json"))

# C4-out (contact report): the seven contact types use provable sets: the text sets (lower bounds) for the
# exclusion rule, and the provable maxima M^CF = text values for the two that enter (15): (6^3 6,5,3) 8, (6^3 6,6,3) 9.
VALID_SETS = {   # contact-free sets Omega^CF (C4 report, table in section C4.4); provable under C4-out
    "T6": [0, 4, 5, 6], "T65": [0, 3, 4, 5, 6, 7, 8], "T653": list(range(0, 9)), "T6656": [0, 4, 6, 7],
    "T66566": [0, 3, 4, 5, 7, 8], "T663": [0, 1, 3, 4, 5, 6, 7, 8, 9], "T9": [0, 4, 5, 6],
}
VALID_M = {"T653": 8, "T663": 9}


def fs(x):
    x = F(x)
    return f"{x.numerator}/{x.denominator}"


def types_for(n):
    """Return the list of variables for size n: dicts with name, key, p, u, M, inP, inF."""
    out = []
    d = 16 - n

    def add(name, key, p, u, M, inP, inF):
        out.append({"name": name, "key": key, "p": p, "u": F(u), "M": M, "inP": inP, "inF": inF})

    spec = {
        # key: (p, u_at9, u_ge10 or list, M_witnessed, inP, inF)
        "S5": (2, F(1), F(1), 3, False, False),
        "S353": (4, F(7, 3), F(8, 3), 3, True, True),
        "S35C": (3, F(2), F(8, 3), 4, True, True),
        "S636": (4, F(8, 3), F(10, 3), 4, True, True),
        "S6365": (5, F(4), F(4), 7, True, True),
        "S36633": (5, F(3), F(11, 3), 6, True, True),
        "S3563": (5, F(10, 3), F(4), 5, True, True),
        "S636633": (6, F(5), F(5), 8, True, True),
        "S63653": (6, F(16, 3), F(16, 3), 7, True, True),
        "S36": (3, F(5, 3), F(2), 4, False, True),
        "S365": (4, F(7, 3), F(8, 3), 5, False, True),
        "T6": (3, F(2), F(2), 8, False, False),
        "T65": (4, F(8, 3), F(8, 3), 11, False, False),
        "T653": (5, F(4), F(4), 11, True, True),
        "T6656": (3, F(7, 6), F(7, 6), 16, False, False),
        "T66566": (4, F(2), F(2), 12, False, False),
        "T663": (5, F(11, 3), F(11, 3), 12, True, True),
        "T9": (3, F(5, 3), F(5, 3), 11, False, False),
        "S9353": (5, F(11, 3), F(11, 3), 8, True, True),
        "S393953": (6, F(29, 6), F(29, 6), 8, True, True),
        "S39335": (5, F(25, 6), F(25, 6), 7, True, True),
        "S53935": (6, F(16, 3), F(16, 3), 7, True, True),
        "S9335C": (4, F(19, 6), F(19, 6), 8, True, True),
        "S39335C": (5, F(13, 3), F(13, 3), 8, True, True),
        "S5935C": (5, F(23, 6), F(23, 6), 9, True, True),
        "S539335C": (6, F(11, 2), F(11, 2), 8, True, True),
        "S5C39335C": (6, F(17, 3), F(17, 3), 9, True, True),
        "S95C3": (4, F(3), F(3), 9, True, True),
        "S395C3": (5, F(25, 6), F(25, 6), 9, True, True),
        "S3663663": (8, F(20, 3), F(20, 3), 10, True, True),
        "S36563": (6, F(13, 3), F(13, 3), 8, True, True),
        "S936": (4, F(8, 3), F(8, 3), 7, True, True),
        "S3936": (5, F(23, 6), F(23, 6), 7, True, True),
        "SBIG": (8, F(20, 3), F(20, 3), 16, True, True),
    }
    wit_key = {"S5": "S5", "S353": "S353", "S35C": "S35C", "S636": "S636", "S6365": "S6365",
               "S36633": "S36633", "S3563": "S3563", "S636633": "S636633", "S63653": "S63653",
               "S36": "S36", "S365": "S365", "T6": "T6", "T65": "T65", "T653": "T653",
               "T6656": "T6656", "T66566": "T66566", "T663": "T663", "T9": "T9", "S9353": "S9353",
               "S393953": "S393953", "S39335": "S39335", "S53935": "S53935", "S9335C": "S9335C",
               "S39335C": "S39335C", "S5935C": "S5935C", "S539335C": "S539335C",
               "S5C39335C": "S5C39335C", "S95C3": "S95C3", "S395C3": "S395C3",
               "S3663663": "S3663663", "S36563": "S36563", "S936": "S936", "S3936": "S3936",
               "SBIG": "SBIG"}
    for key, (p, u9, u10, M, inP, inF) in spec.items():
        om = VALID_SETS[key] if key in VALID_SETS else W[wit_key[key]]["omega"]
        M = VALID_M.get(key, M)
        if d in om:
            continue                           # forbidden at this size (realized cycle of length 16)
        if key == "S5":
            add("S5", key, p, u9 if n == 9 else u10, M, inP, inF)
            continue
        u = u9 if n == 9 else u10
        add(key, key, p, u, M, inP, inF)
    # (3): class split (Table 5.4 item 1)
    if d not in W["S3"]["omega"]:
        if n == 9:
            add("S3", "S3", 2, F(1), 1, True, True)
        elif n == 10:
            add("S3_a", "S3", 2, F(6, 5), 1, True, True)
            add("S3_c", "S3", 2, F(4, 3), 1, True, True)
        else:
            add("S3_a", "S3", 2, F(3, 2), 1, True, True)
            add("S3_b", "S3", 2, F(7, 5), 1, True, True)
            add("S3_c", "S3", 2, F(4, 3), 1, True, True)
    # (3,5): class split (item 3)
    if d not in W["S35"]["omega"]:
        if n == 9:
            add("S35", "S35", 3, F(2), 3, True, True)
        else:
            add("S35_a", "S35", 3, F(8, 3), 3, True, True)
            add("S35_b", "S35", 3, F(7, 3), 3, True, True)
    return out


def instance(n, branch, vars_, mode="P"):
    names = [v["name"] for v in vars_]
    rows = []
    # (13): sum p x <= n
    rows.append(({i: F(v["p"]) for i, v in enumerate(vars_)}, F(n)))
    mem = "inF" if mode == "F" else "inP"
    Pidx = [i for i, v in enumerate(vars_) if v[mem]]
    if branch == "A":
        rows.append(({i: F(1) for i in Pidx}, F(1)))                 # |Pi_P| <= 1
    else:
        rows.append(({i: F(-1) for i in Pidx}, F(-2)))               # |Pi_P| >= 2
        rows.append(({i: F(vars_[i]["M"]) for i in Pidx}, F(15 - n)))  # (15), beta = 0
    obj = {i: v["u"] - F(v["p"], 3) for i, v in enumerate(vars_)}
    target = F(2 * n, 3) - 4
    return {"n": n, "branch": branch, "names": names, "rows": rows, "obj": obj, "target": target}


def to_json_instance(I):
    return {
        "id": f"n{I['n']}-{I['branch']}-W",
        "f": I["n"], "alpha": 16, "K": 0, "leaf": f"n{I['n']}", "branch": I["branch"], "variant": "W",
        "which": 18, "n": len(I["names"]), "var_names": I["names"],
        "rows": [{"coef": [[j, fs(c)] for j, c in sorted(co.items()) if c != 0], "rhs": fs(b)}
                 for co, b in I["rows"]],
        "row_names": ["(13)"] + [f"(15) branch {I['branch']}"] * (len(I["rows"]) - 1),
        "objective": [[j, fs(c)] for j, c in sorted(I["obj"].items()) if c != 0],
        "target": fs(I["target"]),
        "claim": "max over integer x>=0 satisfying rows of objective <= target",
    }


def main():
    problems = []
    results = []
    certs = []
    jobs = []
    for n in range(9, 16):
        mode = "F" if n in (9, 10) else "P"          # licensed by 3.4(2) (k = 9, 10) resp. 3.4(3) (all k)
        for branch in ("A", "B"):
            jobs.append((n, branch, mode, ""))
        if n >= 11:                                  # hypothetical: =F version for 11..15 (not licensed)
            for branch in ("A", "B"):
                jobs.append((n, branch, "F", "-Fhyp"))
    for (n, branch, mode, tag) in jobs:
        if True:
            vars_ = types_for(n)
            I = instance(n, branch, vars_, mode)
            J = to_json_instance(I)
            J["id"] = J["id"].replace("-W", f"-{mode}{tag}-W")
            problems.append(J)
            rows, rhs = SI.dense_rows(J)
            c = SI.dense_obj(J)
            tgt = SI.parse_q(J["target"])
            lp = simplex(c, rows, rhs)
            lp_val = lp["value"] if lp["status"] == "opt" else None
            best, best_x, nodes = SI.integer_optimum(c, rows, rhs, J["n"])
            tree, stats = SI.certify(c, rows, rhs, J["n"], tgt)
            if best is not None:
                tree_opt, stats_opt = SI.certify(c, rows, rhs, J["n"], best)
            else:
                tree_opt, stats_opt = None, None
            rec = {
                "id": J["id"], "n": n, "branch": branch, "mode": mode, "hyp": tag != "",
                "allowed": [v["name"] for v in vars_],
                "lp_opt_g": str(lp_val) if lp_val is not None else None,
                "int_opt_g": str(best) if best is not None else "infeasible",
                "int_opt_T": str(F(n, 3) + best) if best is not None else None,
                "target_T": str(F(n) - 4),
                "int_opt_x": {J["var_names"][j]: best_x[j] for j in range(J["n"]) if best_x and best_x[j]}
                if best_x else None,
                "claim_holds": (best is None) or (best <= tgt),
                "bb_nodes_opt": nodes, "cert_stats": stats, "cert_opt_stats": stats_opt,
            }
            results.append(rec)
            certs.append({"id": J["id"], "target": str(tgt), "opt": str(best) if best is not None else None,
                          "incumbent_x": best_x, "tree_claim": tree, "tree_opt": tree_opt})
            print(json.dumps({k: rec[k] for k in ("id", "lp_opt_g", "int_opt_g", "int_opt_T", "claim_holds")}),
                  flush=True)
    json.dump({"schema": "hk-ip-problems-v1", "gain_definition": "g = u - p/3; total(f) = |f|/3 + g.x",
               "instances": problems}, open(HERE + "/problems_smalln_cf.json", "w"), indent=1)
    json.dump(results, open(HERE + "/results_smalln_cf.json", "w"), indent=1)
    json.dump(certs, open(HERE + "/certs_smalln_cf.json", "w"))
    print("done", len(results), "instances")


if __name__ == "__main__":
    main()
