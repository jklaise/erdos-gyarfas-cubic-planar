"""MROW route analysis (2026-12-01). Reads the 36 cluster types from the Lean file TypeData.lean (the exact data that
Lean uses), and for each oriented type (type and mirror) enumerates the disk sets T = {f} u TH (TH a set of internal
faces), keeps those whose boundary is one cycle (the H-part is one path from P[0] to P[last]), and records the route
Q (vertex list from P[0] to P[last]) and its value omega = |Q| - |P|.

For each route it tests the decidable safety criteria of the generic route lemma (every vertex of Q not on P must be
off f in G):
  S0  v lies on a row (chain) face;
  S1  v lies on three internal faces;
  S2  some internal face A of v such that each of the two A-neighbours w of v is S0/S1-safe, or the edge vw lies on
      two internal faces.
It reports per type: Omega_all (all route values), Omega_safe (values with a route whose non-P vertices are all
S0/S1/S2-safe), the text sets of [HK] 4.1 as encoded in S4/Arith.lean, and the C4 sets Omega^CF.
Also: which types have a 3-face in the chain (the d = 1 single-face route at |f| = 15).

Run: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I mrow_routes.py  (writes mrow_routes_out.json next to it)
"""
import json
import os
import re
import sys

LEAN = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/HK/S3/TypeData.lean"
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "mrow_routes_out.json")


def parse_types(path):
    src = open(path).read()
    types = {}
    for m in re.finditer(r"def (hk\d\d) : ClusterType where(.*?)(?=\n/--|\ndef |\n/-!|\Z)", src, re.S):
        name, body = m.group(1), m.group(2)
        def field(f):
            mm = re.search(r"\n  " + f + r" := (.*?)(?=\n  [a-zA-Z]+ :=|\Z)", body, re.S)
            return mm.group(1).strip()
        t = {
            "key": int(name[2:]),
            "name": eval(field("name")) if field("name").startswith('"') else field("name"),
            "n": int(field("n")),
            "faces": json.loads(field("faces").replace("\n", " ")),
            "path": json.loads(field("path")),
            "outer": json.loads(field("outer")),
            "rows": json.loads(field("rows")),
        }
        types[t["key"]] = t
    return types


def mirror(t):
    return {
        "key": t["key"], "name": t["name"] + " (mirror)", "n": t["n"],
        "faces": [list(reversed(F)) for F in t["faces"]],
        "path": list(reversed(t["path"])), "outer": list(reversed(t["outer"])),
        "rows": list(reversed(t["rows"])),
    }


def cyc_edges(F):
    return [(F[i], F[(i + 1) % len(F)]) for i in range(len(F))]


def analyse(t):
    faces = t["faces"]
    nf = len(faces)
    P = t["path"]
    Pset = set(P)
    rows = set(t["rows"])
    # edge -> list of internal faces containing it
    efaces = {}
    for i, F in enumerate(faces):
        for (a, b) in cyc_edges(F):
            efaces.setdefault(frozenset((a, b)), []).append(i)
    pedges = {frozenset((P[k], P[k + 1])): t["rows"][k] for k in range(len(P) - 1)}
    vfaces = {v: [i for i, F in enumerate(faces) if v in F] for v in range(t["n"])}
    s0 = {v for v in range(t["n"]) if v not in Pset and any(i in rows for i in vfaces[v])}
    s1 = {v for v in range(t["n"]) if len(vfaces[v]) == 3}
    base = s0 | s1

    def s2(v):
        for i in vfaces[v]:
            F = faces[i]
            k = F.index(v)
            nbrs = [F[(k - 1) % len(F)], F[(k + 1) % len(F)]]
            ok = True
            for w in nbrs:
                interior = len(efaces[frozenset((v, w))]) == 2
                if not (interior or w in base):
                    ok = False
            if ok:
                return True
        return False

    safe = {v: (v in base) or s2(v) for v in range(t["n"]) if v not in Pset}
    routes = []
    for mask in range(1 << nf):
        TH = {i for i in range(nf) if mask >> i & 1}
        bnd = []
        for e, fl in efaces.items():
            if e in pedges:
                inside = (pedges[e] in TH)  # side f is in T; edge in boundary iff its row face is not in TH
                if not inside:
                    bnd.append(e)
            elif len(fl) == 1:
                if fl[0] in TH:
                    bnd.append(e)
            else:
                if (fl[0] in TH) != (fl[1] in TH):
                    bnd.append(e)
        # the H-part must be one path from P[0] to P[-1]
        adj = {}
        for e in bnd:
            a, b = tuple(e)
            adj.setdefault(a, []).append(b)
            adj.setdefault(b, []).append(a)
        if P[0] not in adj or P[-1] not in adj:
            continue
        if len(adj[P[0]]) != 1 or len(adj[P[-1]]) != 1:
            continue
        if any(len(adj[v]) != 2 for v in adj if v not in (P[0], P[-1])):
            continue
        Q = [P[0]]
        prev, cur = None, P[0]
        while cur != P[-1]:
            nxt = [w for w in adj[cur] if w != prev]
            prev, cur = cur, nxt[0]
            Q.append(cur)
        if len(Q) != len(adj):
            continue  # a second component: not one cycle
        omega = len(Q) - len(P)
        nonP = [v for v in Q if v not in Pset]
        routes.append({
            "TH": sorted(TH), "Q": Q, "omega": omega,
            "safe": all(safe[v] for v in nonP),
            "unsafe_vertices": [v for v in nonP if not safe[v]],
        })
    return routes, safe


def text_sets():
    """[HK] 4.1 text sets as in S4/Arith.lean (shape table), keyed by type key."""
    shape = {  # key: (M, holes)
        1: (1, []), 2: (3, []), 4: (3, []), 21: (4, []), 11: (4, [2]), 5: (4, [2]), 8: (5, [2]), 12: (5, [2]),
        6: (6, [2]), 7: (6, []), 10: (7, [2, 5]), 15: (7, [2, 5]), 16: (7, [2, 5]), 19: (7, [2, 5]),
        20: (7, [2, 5]), 30: (7, [2, 5]), 9: (8, [5]), 18: (8, [5]), 24: (8, [5]), 13: (8, [5]), 14: (8, [5]),
        28: (8, [5]), 29: (8, [5]), 31: (8, [5]), 33: (8, [5]), 27: (9, [2]), 34: (9, [2]), 32: (9, [2]),
        17: (10, []), 35: (14, []),
    }
    return {k: sorted(x for x in range(M + 1) if x not in H) for k, (M, H) in shape.items()}


# C4 report table (CONTACT_2026-11-29 §3), Omega^CF for the 7 contact types; for the others Omega^CF = Omega^u
CF = {22: [0, 4, 5, 6], 23: [0, 3, 4, 5, 6, 7, 8], 24: list(range(9)), 25: [0, 4, 6, 7], 26: [0, 3, 4, 5, 7, 8],
      27: [0, 1] + list(range(3, 10)), 36: [0, 4, 5, 6]}
NOT_P = {3, 11, 12, 22, 23, 25, 26, 36}   # keys not in =P (hkip_spec NOT_P)


def main():
    types = parse_types(LEAN)
    assert len(types) == 36, len(types)
    tx = text_sets()
    res = {}
    no3 = []
    for k in sorted(types):
        t = types[k]
        chain_sizes = [len(t["faces"][r]) for r in t["rows"]]
        if 3 not in chain_sizes:
            no3.append(k)
        out = {"name": t["name"], "P": len(t["path"]), "chain": chain_sizes, "nfaces": len(t["faces"])}
        for orient, tt in (("fwd", t), ("mir", mirror(t))):
            routes, safe = analyse(tt)
            om_all = sorted({r["omega"] for r in routes})
            om_safe = sorted({r["omega"] for r in routes if r["safe"]})
            # one shortest safe route per value (as Lean data)
            best = {}
            for r in routes:
                if r["safe"] and (r["omega"] not in best or len(r["TH"]) < len(best[r["omega"]]["TH"])):
                    best[r["omega"]] = r
            out[orient] = {
                "omega_all": om_all, "omega_safe": om_safe, "n_routes": len(routes),
                "n_safe_routes": sum(r["safe"] for r in routes),
                "unsafe_vertices": sorted({v for v, s in safe.items() if not s}),
                "route_per_value": {str(w): {"TH": best[w]["TH"], "Q": best[w]["Q"]} for w in sorted(best)},
            }
        out["text"] = tx.get(k)
        out["CF"] = CF.get(k)
        out["in_P"] = k not in NOT_P
        res[k] = out
    # summary
    print("types without a chain 3-face:", no3)
    print("key | P | chain | Omega_all(fwd) | Omega_safe(fwd) | Omega_safe(mir) | text | CF | text<=safe?")
    n_inst_text = 0
    n_inst_P = 0
    gaps = []
    for k in sorted(res):
        r = res[k]
        fs, ms = set(r["fwd"]["omega_safe"]), set(r["mir"]["omega_safe"])
        txt = r["text"]
        ok = None if txt is None else (set(txt) <= fs and set(txt) <= ms)
        if txt is not None:
            n_inst_text += 2 * len([w for w in txt if w > 0])
            if r["in_P"]:
                n_inst_P += 2 * len([w for w in txt if w > 0])
            if not ok:
                gaps.append((k, sorted(set(txt) - fs), sorted(set(txt) - ms)))
        print(k, "|", r["P"], "|", r["chain"], "|", r["fwd"]["omega_all"], "|", r["fwd"]["omega_safe"], "|",
              r["mir"]["omega_safe"], "|", txt, "|", r["CF"], "|", ok)
    print("text-set values > 0, both orientations (all 30 text types):", n_inst_text)
    print("of which =P types:", n_inst_P)
    print("text values without a safe route (key, fwd missing, mir missing):", gaps)
    json.dump({"types": res, "no_chain3": no3, "gaps": gaps, "n_inst_text": n_inst_text,
               "n_inst_P": n_inst_P}, open(OUT, "w"), indent=1)
    print("wrote", OUT)


if __name__ == "__main__":
    main()
