"""R10F (run 112): regenerate the chunks of the production modules that the queue killed (R10FC17c N441-N468 set),
with prefix splits for large templates, into Top/R10FC17d/P<nnn>.lean (checker R10FCert17c: certRange, certPrefix).

For every chunk of the killed modules (read from their Lean headers: point, order, template range): the trees are
rebuilt with r10f_cert17.build_tree (deterministic, the same trees). A template with at most SPLIT checked nodes stays
in a range chunk; a larger template whose root is a branch is split into its 5 children (prefix [v]), recursively for
children above SPLIT. Every piece is checked by the Python twin (check_node from the prefix task; a pruned child by
the failing-constraint test). Modules of at most MOD nodes.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_cert17_fix.py [SPLIT] [MOD]
"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import r10f_cert17 as CT  # noqa: E402

CT.NAME[21] = "T653"
CT.KEY[21] = CT.SR.kind("T653").key
TOP = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/Top/"
W = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/R10F/"
KILLED = ["N441", "N442", "N443", "N444", "N447", "N448", "N449", "N450", "N453", "N454", "N455", "N456", "N459",
          "N460", "N462", "N465", "N466", "N467", "N468"]
VALS = [6, 7, 9, 10, 0]


def chunks_of(mod):
    out = []
    for ln in open(TOP + "R10FC17c/%s.lean" % mod):
        m = re.match(r"theorem \S+ : certRange (\d+) (\[[^\]]*\]) (\d+) (\d+) ", ln)
        if m:
            out.append((int(m.group(1)), json.loads(m.group(2)), int(m.group(3)), int(m.group(4))))
    return out


def count_nodes(lay, gaps, k, w, code):
    CT.CHK.update(nodes=0, kills=0, lm=0)
    ok, j = CT.check_node(lay, gaps, k, w, code, 0)
    return ok and j == len(code), CT.CHK["nodes"]


def split(first, perm, k, lay, vs, w, code, SPLIT, out):
    """code = the record of the subtree below prefix vs (a node). Append pieces (k, vs, code, nodes)."""
    gaps = lay.gaps
    ok, n = count_nodes(lay, gaps, len(vs), w, code)
    assert ok, (first, perm, k, vs)
    if n <= SPLIT or code[0] != 12:
        out.append((k, list(vs), list(code), n))
        return
    g = gaps[len(vs)]
    j = 1
    cons = [lay.rule(*r) for r in lay.rules()]
    for v in VALS:
        w2 = list(w)
        w2[g] = v
        if code[j] == 13:
            assert any(g in CT.T.pos(c) and CT.con_ready(c, w2) and not CT.con_ok(c, w2) for c in cons)
            out.append((k, list(vs) + [v], [13], 1))
            j += 1
            continue
        CT.CHK.update(nodes=0, kills=0, lm=0)
        okc, j2 = CT.check_node(lay, gaps, len(vs) + 1, w2, code, j)
        assert okc
        split(first, perm, k, lay, list(vs) + [v], w2, code[j:j2], SPLIT, out)
        j = j2
    assert j == len(code)


def main():
    SPLIT = int(sys.argv[1]) if len(sys.argv) > 1 else 500
    MOD = int(sys.argv[2]) if len(sys.argv) > 2 else 1200
    CT.CHK.update(nodes=0, kills=0, lm=0)
    for kk in ("tpl_pruned", "hoisted", "leaf_20", "leaf_21", "leaf_22", "leaf_23"):
        CT.STATS[kk] = 0
    pieces = []      # ("range", first, perm, k0, k1, code, nodes) or ("prefix", first, perm, k, vs, code, nodes)
    for mod in KILLED:
        for first, perm, k0, k1 in chunks_of(mod):
            tpls = [(o, gl) for o in CT.orientsP([first] + perm)
                    for gl in CT.T.comps(17 - sum(len(CT.T.CHAIN[c]) for c in [first] + perm), len(perm) + 1)]
            cur, cur_nodes, c0 = [], 0, k0
            for k in range(k0, k1):
                o, gl = tpls[k]
                code = CT.build_tree([first] + perm, o, gl)
                lay = CT.Lay([first] + perm, o, gl)
                CT.CHK.update(nodes=0, kills=0, lm=0)
                ok, j = CT.check_tpl([first] + perm, o, gl, code, 0)
                assert ok and j == len(code)
                n = CT.CHK["nodes"] + 1
                if n <= SPLIT or code[0] != 11 or code[1] != 12:
                    if cur and cur_nodes + n > SPLIT:
                        pieces.append(("range", first, perm, c0, k, cur, cur_nodes))
                        cur, cur_nodes, c0 = [], 0, k
                    cur += code
                    cur_nodes += n
                    continue
                if cur:
                    pieces.append(("range", first, perm, c0, k, cur, cur_nodes))
                cur, cur_nodes, c0 = [], 0, k + 1
                out = []
                split(first, perm, k, lay, [], list(lay.w), code[1:], SPLIT, out)
                for kk, vs, cd, nn in out:
                    pieces.append(("prefix", first, perm, kk, vs, cd, nn))
            if cur:
                pieces.append(("range", first, perm, c0, k1, cur, cur_nodes))
    mods, cur, cur_nodes = [], [], 0
    for p in pieces:
        if cur and cur_nodes + p[6] > MOD:
            mods.append(cur)
            cur, cur_nodes = [], 0
        cur.append(p)
        cur_nodes += p[6]
    if cur:
        mods.append(cur)
    os.makedirs(TOP + "R10FC17d", exist_ok=True)
    for mi, mod in enumerate(mods):
        name = "P%03d" % (mi + 1)
        lines = ["/-", "Erdős Problem 64 for cubic planar graphs: size-17 arrangement certificates, module R10FC17d/%s "
                 "(agent R10F, 2026-12-10): the chunks of the killed modules N441-N468 of R10FC17c, with prefix splits. "
                 "Generated by `fullproof/lean/R10F/scripts/r10f_cert17_fix.py` (run 112)." % name, "-/", "module", "",
                 "public import Erdos64.Planar.Top.R10FCert17c", "", "@[expose] public section", "",
                 "namespace Erdos64.Planar.Top.R10F.Arr17C", ""]
        for ci, p in enumerate(mod):
            nm = "c%s_%d" % (name.lower(), ci + 1)
            if p[0] == "range":
                _, first, perm, k0, k1, code, nodes = p
                lines += ["set_option maxRecDepth 20000 in",
                          "/-- Order %s, templates [%d, %d): %d checked nodes. -/" % ([first] + perm, k0, k1, nodes),
                          "def %s : List ℕ := %s" % (nm, json.dumps(code)), "",
                          "theorem %s_ok : certRange %d %s %d %d %s = true := by" % (nm, first, perm, k0, k1, nm),
                          "  decide +kernel", ""]
            else:
                _, first, perm, k, vs, code, nodes = p
                lines += ["set_option maxRecDepth 20000 in",
                          "/-- Order %s, template %d, prefix %s: %d checked nodes. -/" % ([first] + perm, k, vs, nodes),
                          "def %s : List ℕ := %s" % (nm, json.dumps(code)), "",
                          "theorem %s_ok : certPrefix %d %s %d %s %s = true := by" % (nm, first, perm, k, vs, nm),
                          "  decide +kernel", ""]
        lines += ["end Erdos64.Planar.Top.R10F.Arr17C", "", "end", ""]
        with open(TOP + "R10FC17d/%s.lean" % name, "w") as fh:
            fh.write("\n".join(lines))
    print("pieces %d (range %d, prefix %d), modules %d, max piece nodes %d, nodes %d" % (
        len(pieces), sum(1 for p in pieces if p[0] == "range"), sum(1 for p in pieces if p[0] == "prefix"),
        len(mods), max(p[6] for p in pieces), sum(p[6] for p in pieces)))
    json.dump([{"module": "P%03d" % (i + 1), "pieces": len(m), "nodes": sum(p[6] for p in m)} for i, m in enumerate(mods)],
              open(W + "wd9/r10f_c17d_plan.json", "w"), indent=1)


if __name__ == "__main__":
    main()
