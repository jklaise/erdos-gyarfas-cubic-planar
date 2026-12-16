"""R10F size-17 production (run 108): certificate trees for all 120 points of the model at 17 (S17B's 118 + the two
T653 points of the T54M table, wd9/r10f_s17_pts120.json), checked by the Python twin, written as Lean data modules
lean/Erdos64/Planar/Top/R10FC17/M<nnn>.lean (one theorem per chunk: `certRange first perm k0 k1 code = true`, chunks
of at most NODES checked nodes, modules of at most NODES checked nodes), and the checker Top/R10FCert17b.lean (the
checker of R10FCert17 with the class tables of all 16 classes and the range check `certRange`).
Writes wd9/r10f_c17_plan.json (modules, chunks, nodes, templates) for the manifests.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_cert17_prod.py [NODES]
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import r10f_cert17 as CT  # noqa: E402

CT.NAME[21] = "T653"
CT.KEY[21] = CT.SR.kind("T653").key
CODE = {n: c for c, n in CT.NAME.items()}
LEANTOP = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/Top/"
W = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/"
CLASSES = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 21]


def table(fn):
    groups = {}
    for c in CLASSES:
        groups.setdefault(repr(fn(c)), []).append(c)
    lines = []
    for v, cs in groups.items():
        if v == "[]":
            continue
        lines.append("  | " + " | ".join(str(c) for c in cs) + " => " + v.replace("(", "(").replace("'", ""))
    lines.append("  | _ => []")
    return lines


def write_checker():
    src = open(LEANTOP + "R10FCert17.lean").read()
    head, rest = src.split("module\n", 1)
    body = rest.split("@[expose] public section\n", 1)[1]
    body = body.replace("namespace Erdos64.Planar.Top.R10F.Arr17K", "namespace Erdos64.Planar.Top.R10F.Arr17C\n\nopen Erdos64.Planar.Top.R10F.Arr17K")
    body = body.replace("end Erdos64.Planar.Top.R10F.Arr17K", "end Erdos64.Planar.Top.R10F.Arr17C")
    # replace the three tables
    def repl(body, name, sig, lines):
        start = body.index("def %s : " % name)
        end = body.index("  | _ => []", start) + len("  | _ => []")
        return body[:start] + "def %s : %s\n" % (name, sig) + "\n".join(lines) + body[end:]
    ta = lambda c: sorted((i, j) for (i, j) in CT.typeadj(c) if i < j)  # noqa: E731
    om = lambda c: list(CT.omega(c))  # noqa: E731
    mp = lambda c: [[(t + 8, s) for t, s in p] for p in CT.pats(c)]  # noqa: E731
    body = repl(body, "typeAdj", "ℕ → List (ℕ × ℕ)", table(ta))
    body = repl(body, "omegaOf", "ℕ → List ℕ", table(om))
    body = repl(body, "maxPats", "ℕ → List (List (ℕ × ℕ))", table(mp))
    rng = '''
/-- **The certificate check of the templates with index in `[k0, k1)`** of the cyclic order `first :: perm` (the
templates in the order of `certOrder`: orientation vectors outside, gap compositions inside). -/
def certRange (first : ℕ) (perm : List ℕ) (k0 k1 : ℕ) (code : List ℕ) : Bool :=
  let order := first :: perm
  let m := order.length
  let G := 17 - order.foldl (fun s c => s + (chainOf c).length) 0
  let tpls := (orientsP order).foldr (fun o acc => (comps G m).map (fun gl => (o, gl)) ++ acc) []
  match ((tpls.drop k0).take (k1 - k0)).foldl (fun acc t => acc.bind (chkTpl order t.1 t.2)) (some code) with
  | some [] => true
  | _ => false

end Erdos64.Planar.Top.R10F.Arr17C'''
    body = body.replace("\nend Erdos64.Planar.Top.R10F.Arr17C", rng, 1)
    hdr = ("/-\nErdős Problem 64 for cubic planar graphs: the certificate checker of the size-17 arrangement model for the"
           " production\n(agent R10F, 2026-12-10): the checker of `R10FCert17` with the class tables of all 16 classes of"
           " the 120 points\n(S17B data: type adjacency, FAM values, MAX patterns) and the range check `certRange`. Generated"
           " by\n`fullproof/lean/R10F/scripts/r10f_cert17_prod.py` (run 108).\n-/\n")
    out = hdr + "module\n\npublic import Erdos64.Planar.Top.R10FArrGen3\n\n@[expose] public section\n" + body
    with open(LEANTOP + "R10FCert17b.lean", "w") as fh:
        fh.write(out)


def tpl_list(first, perm):
    cls = [first] + perm
    G = 17 - sum(len(CT.T.CHAIN[c]) for c in cls)
    return [(o, gl) for o in CT.orientsP(cls) for gl in CT.T.comps(G, len(cls))]


def main():
    NODES = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    CHUNK = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    NATS = 2500
    SUB = sys.argv[3] if len(sys.argv) > 3 else "R10FC17b"
    PFX = sys.argv[4] if len(sys.argv) > 4 else "N"
    pts = json.load(open(W + "wd9/r10f_s17_pts120.json"))["pts120"]
    if not os.path.exists(LEANTOP + "R10FCert17b.lean"):
        write_checker()
    CT.CHK.update(nodes=0, kills=0, lm=0)
    for k in ("tpl_pruned", "hoisted", "leaf_20", "leaf_21", "leaf_22", "leaf_23"):
        CT.STATS[k] = 0
    chunks = []          # (pid, first, perm, k0, k1, code, nodes, templates)
    t0 = time.time()
    bad = 0
    for pid, x in enumerate(pts):
        cls = []
        for nm in sorted(x):
            cls += [CODE[nm]] * x[nm]
        first, rest = cls[0], cls[1:]
        for perm in CT.T.dperms(rest):
            tpls = tpl_list(first, perm)
            cur, cur_nodes, k0 = [], 0, 0
            for k, (o, gl) in enumerate(tpls):
                code = CT.build_tree([first] + perm, o, gl)
                n0 = CT.CHK.get("nodes", 0)
                CT.CHK["nodes"] = 0
                ok, j = CT.check_tpl([first] + perm, o, gl, code, 0)
                n = CT.CHK["nodes"] + 1
                CT.CHK["nodes"] = n0
                if not ok or j != len(code):
                    bad += 1
                if cur and (cur_nodes + n > CHUNK or len(cur) + len(code) > NATS):
                    chunks.append((pid, first, perm, k0, k, cur, cur_nodes, k - k0))
                    cur, cur_nodes, k0 = [], 0, k
                cur += code
                cur_nodes += n
            chunks.append((pid, first, perm, k0, len(tpls), cur, cur_nodes, len(tpls) - k0))
        if pid % 20 == 0:
            print(pid, len(chunks), "%.0f s" % (time.time() - t0), flush=True)
    # modules: consecutive chunks with at most NODES nodes in all
    mods, cur, cur_nodes = [], [], 0
    for ch in chunks:
        if cur and cur_nodes + ch[6] > NODES:
            mods.append(cur)
            cur, cur_nodes = [], 0
        cur.append(ch)
        cur_nodes += ch[6]
    if cur:
        mods.append(cur)
    os.makedirs(LEANTOP + SUB, exist_ok=True)
    plan = []
    for mi, mod in enumerate(mods):
        name = "%s%03d" % (PFX, mi + 1)
        lines = ["/-", "Erdős Problem 64 for cubic planar graphs: size-17 arrangement certificates, module %s/%s (agent R10F, "
                 "2026-12-10). Generated by `fullproof/lean/R10F/scripts/r10f_cert17_prod.py` (run 110)." % (SUB, name), "-/",
                 "module", "", "public import Erdos64.Planar.Top.R10FCert17b", "", "@[expose] public section", "",
                 "namespace Erdos64.Planar.Top.R10F.Arr17C", ""]
        for ci, (pid, first, perm, k0, k1, code, nodes, nt) in enumerate(mod):
            nm = "c%s_%d" % (name.lower(), ci + 1)
            lines.append("/-- Point %d, order %s, templates [%d, %d): %d checked nodes. -/" % (pid, [first] + perm, k0, k1, nodes))
            lines.append("set_option maxRecDepth 20000 in")
            lines.append("def %s : List ℕ := %s" % (nm, json.dumps(code)))
            lines.append("")
            lines.append("theorem %s_ok : certRange %d %s %d %d %s = true := by" % (nm, first, perm, k0, k1, nm))
            lines.append("  decide +kernel")
            lines.append("")
        lines += ["end Erdos64.Planar.Top.R10F.Arr17C", "", "end", ""]
        with open(LEANTOP + SUB + "/%s.lean" % name, "w") as fh:
            fh.write("\n".join(lines))
        plan.append({"module": name, "chunks": len(mod), "nodes": sum(c[6] for c in mod),
                     "templates": sum(c[7] for c in mod), "naturals": sum(len(c[5]) for c in mod),
                     "points": sorted(set(c[0] for c in mod))})
    json.dump({"NODES": NODES, "CHUNK": CHUNK, "modules": plan, "chunks": len(chunks), "bad_templates": bad},
              open(W + "wd9/r10f_c17_plan_%s.json" % SUB, "w"), indent=1)
    print("points %d, chunks %d, modules %d, bad templates %d, nodes %d, templates %d, naturals %d, %.0f s" % (
        len(pts), len(chunks), len(mods), bad, sum(p["nodes"] for p in plan), sum(p["templates"] for p in plan),
        sum(p["naturals"] for p in plan), time.time() - t0), flush=True)


if __name__ == "__main__":
    main()
