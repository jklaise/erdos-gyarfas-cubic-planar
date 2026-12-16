"""R10F certificate pilot (run 105): prefix-tree certificates for S17B points 93 and 1 at |f| = 17.

The tree follows the generator of R10FArrGen3 (cyclic orders with the first class fixed, orientation vectors,
gap compositions, then the gap positions in increasing order with the values 6, 7, 9, 10, 0 = B). Records (flat list
of naturals, preorder):
  template:  10 + rule witness (template pruned by a fixed constraint) | 11 + DFS node
  DFS node:  12 + 5 children (values 6, 7, 9, 10, 0); a child is 13 + rule witness (pruned) or a DFS node
             20 i r                      RUN kill: run of r positions from i, boundary in U7
             21 n (k a b v)*n            FAM kill: n objects (k 0 face at a, 1 run a..a+b-1, 2 cluster slot a with
                                         value v), pairwise compatible, values summing to 15 or 47
             22 s p                      MAX kill: slot s, pattern p of its class (S17B's extension table)
             23 0                        local-model kill (placeholder for R3P's certificate)
  rule witness (kind x y): 0 pair(x, x+1); 1 rb at x; 2 pair around the chain 3-face at x; 3 tri around it;
             4 fl1 of slot x; 5 fl2 of slot x; 6 arcL[y] of slot x; 7 arcR[y] of slot x; 8 ce pair of slot x;
             9 ce tri of slot x.
Kills come from S17B's tools (copy in R10F/s17b_copy) at complete words and are hoisted to the highest DFS node at
which all positions they read are assigned. A Python checker (same semantics as the Lean checker R10FCert17) checks the
trees. Writes the Lean data modules Top/R10FCert17P93.lean and Top/R10FCert17P1.lean (one list per cyclic order).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B r10f_cert17.py
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "..", "s17b_copy"))
import r10f_arrgen_twin as T  # noqa: E402
import s17b_arr as SR  # noqa: E402
import s17b_kill as KL  # noqa: E402

LEAN = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/Top/"
NAME = {0: "S3a", 1: "S3b", 2: "S3c", 3: "S35a", 4: "S35b", 5: "S5", 6: "S35C", 7: "S353", 8: "S636", 9: "S6365",
        10: "S3563", 11: "S63653", 12: "S36", 13: "S53935", 14: "T66566"}
KEY = {c: SR.kind(n).key for c, n in NAME.items()}
U7 = T.U7
VALS = [6, 7, 9, 10, 0]


def orientsP(cls):
    """Orientation vectors with only the forward orientation for palindromic classes (mirror symmetry)."""
    if not cls:
        return [[]]
    rest = orientsP(cls[1:])
    opts = [True] if T.CHAIN[cls[0]] == T.CHAIN[cls[0]][::-1] else [True, False]
    return [[x] + r for r in rest for x in opts]


def typeadj(c):
    k = SR.kind(NAME[c])
    ch = k.g.chain
    return {(i, j) for i in range(len(ch)) for j in range(len(ch)) if i != j and ch[j] in k.g.adj[ch[i]]}


def omega(c):
    return KL.cluster_values(KEY[c])


def pats(c):
    return [list(p) for p in KL.EXT.get(KEY[c], [])]


class Lay:
    """Layout of one template: per position slot (or None), chain index; per slot class, orientation, start, L."""

    def __init__(self, order, ori, gl):
        self.slot = [None] * 17
        self.fn = [None] * 17
        self.cls, self.o, self.start, self.L = [], [], [], []
        self.w = [1] * 17
        p = 0
        for s, (c, o, g) in enumerate(zip(order, ori, gl)):
            ch = T.CHAIN[c]
            L = len(ch)
            self.cls.append(c)
            self.o.append(o)
            self.start.append(p)
            self.L.append(L)
            for j in range(L):
                q = (p + j) if o else (p + L - 1 - j)
                self.slot[q] = s
                self.fn[q] = j
                self.w[q] = ch[j]
            p += L + g
        self.gaps = [q for q in range(17) if self.slot[q] is None]

    def ends(self, s):
        p, L, o = self.start[s], self.L[s], self.o[s]
        before, after = (p + 16) % 17, (p + L) % 17
        return (before, after) if o else (after, before), before, after

    def rule(self, kind, x, y):
        """The ACon of a rule witness, or None if it is not a constraint of this template."""
        if kind == 0:
            return ("pair", x, (x + 1) % 17)
        if kind == 1:
            return ("rb", (x + 16) % 17, x, (x + 1) % 17)
        if kind in (2, 3):
            if self.slot[x] is None or self.w[x] != 3:
                return None
            a, b = (x + 16) % 17, (x + 1) % 17
            return ("pair", a, b) if kind == 2 else ("tri", a, b, 3)
        if x >= len(self.cls):
            return None
        c = self.cls[x]
        (e0, eL), before, after = self.ends(x)
        k = T.FLANK.get(c, 0)
        if kind == 4:
            return ("fl1", before, after, k) if 1 <= k <= 3 else None
        if kind == 5:
            return ("fl2", e0, k) if k in (4, 5) else None
        if kind == 6:
            al = T.ARCL.get(c, [])
            return ("arc", e0, al[y]) if y < len(al) else None
        if kind == 7:
            ar = T.ARCR.get(c, [])
            return ("arc", eL, ar[y]) if y < len(ar) else None
        if kind in (8, 9):
            ce = T.CE.get(c, 0)
            if not ce:
                return None
            return ("pair", e0, eL) if kind == 8 else ("tri", e0, eL, ce)
        return None

    def rules(self):
        out = []
        for i in range(17):
            out += [(0, i, 0), (1, i, 0)]
            if self.slot[i] is not None and self.w[i] == 3:
                out += [(2, i, 0), (3, i, 0)]
        for s in range(len(self.cls)):
            c = self.cls[s]
            for kd in (4, 5, 8, 9):
                if self.rule(kd, s, 0) is not None:
                    out.append((kd, s, 0))
            for y in range(len(T.ARCL.get(c, []))):
                out.append((6, s, y))
            for y in range(len(T.ARCR.get(c, []))):
                out.append((7, s, y))
        return out

    # ---- S17B status on a word w (digits; 0 = B, 1 = unassigned)
    def known(self, w, p):
        return w[p] not in (0, 1)

    def is3(self, w, p):
        return self.slot[p] is not None and w[p] == 3

    def endpair(self, p, q):
        for s in range(len(self.cls)):
            if T.CE.get(self.cls[s], 0):
                (e0, eL), _, _ = self.ends(s)
                if (p, q) in ((e0, eL), (eL, e0)):
                    return True
        return False

    def adj(self, w, p, q):
        d = (q - p) % 17
        if d in (1, 16):
            return True
        if d == 2 and self.is3(w, (p + 1) % 17):
            return True
        if (p - q) % 17 == 2 and self.is3(w, (q + 1) % 17):
            return True
        if self.endpair(p, q):
            return True
        if self.slot[p] is not None and self.slot[p] == self.slot[q]:
            return (self.fn[p], self.fn[q]) in typeadj(self.cls[self.slot[p]])
        return False

    def cna(self, w, p, q):
        if p == q or self.adj(w, p, q):
            return False
        if self.is3(w, p) or self.is3(w, q):
            return True
        if self.known(w, p) and self.known(w, q) and (w[p] + w[q] - 2) in U7:
            return True
        return self.slot[p] is not None and self.slot[p] == self.slot[q]

    def run_bnd(self, w, i, r):
        """Boundary of the run of r positions from i if it is an eligible run (S17B), else None."""
        if r < 2 or r > 15:
            return None
        pos = [(i + k) % 17 for k in range(r)]
        if not all(self.known(w, p) for p in pos):
            return None
        for a in range(r):
            for b in range(a + 2, r):
                p, q = pos[a], pos[b]
                if b - a == 2 and self.is3(w, pos[a + 1]):
                    continue
                if not self.cna(w, p, q):
                    return None
        inner3 = sum(1 for p in pos[1:-1] if self.is3(w, p))
        return sum(w[p] for p in pos) - 2 * (r - 1) - 2 * inner3

    def obj_pos(self, ob):
        k, a, b, v = ob
        if k == 0:
            return [a]
        if k == 1:
            return [(a + t) % 17 for t in range(b)]
        return [q for q in range(17) if self.slot[q] == a]

    def obj_val(self, w, ob):
        k, a, b, v = ob
        if k == 0:
            return w[a] - 2 if self.known(w, a) else None
        if k == 1:
            bnd = self.run_bnd(w, a, b)
            return None if bnd is None else bnd - 2 * b
        if a >= len(self.cls):
            return None
        return v if v in omega(self.cls[a]) else None

    def fam_ok(self, w, objs):
        tot = 0
        for ob in objs:
            val = self.obj_val(w, ob)
            if val is None:
                return False
            tot += val
        P = [self.obj_pos(ob) for ob in objs]
        for x in range(len(objs)):
            for y in range(x + 1, len(objs)):
                for p in P[x]:
                    for q in P[y]:
                        if p == q or (q - p) % 17 in (1, 16) or not self.cna(w, p, q):
                            return False
        return tot in (15, 47)

    def max_ok(self, w, s, pid):
        if s >= len(self.cls):
            return False
        pl = pats(self.cls[s])
        if pid >= len(pl):
            return False
        for t, sz in pl[pid]:
            p = (self.start[s] + t) % 17 if self.o[s] else (self.start[s] + self.L[s] - 1 - t) % 17
            if w[p] != sz:
                return False
        return True


def con_ok(con, w):
    return T.ok(w, con)


def con_ready(con, w):
    return all(w[p] != 1 for p in T.pos(con))


def s17b_arr(lay, w, order, ori, gl):
    cells, clusters = SR.build_template([NAME[c] for c in order], [1 if o else -1 for o in ori], list(gl))
    sz = [c[3] if c[0] == "c" else ("B" if w[p] == 0 else w[p]) for p, c in enumerate(cells)]
    return KL.Arr(cells, clusters, sz)


def kill_at(lay, w, order, ori, gl):
    """First kill (S17B order MAX, RUN, FAM) of a complete word: (record, positions read)."""
    A = s17b_arr(lay, w, order, ori, gl)
    mk = A.max_kill(KL.EXT)
    if mk:
        ci, cls, pat = mk
        pid = [tuple(map(tuple, p)) for p in pats(order[ci])].index(tuple(map(tuple, pat)))
        pos = [((lay.start[ci] + t) % 17 if lay.o[ci] else (lay.start[ci] + lay.L[ci] - 1 - t) % 17) for t, _ in pat]
        return [22, ci, pid], pos
    rs = A.runs()
    rk = A.run_kill(rs)
    if rk:
        pos, bnd = rk
        return [20, pos[0], len(pos)], list(pos)
    fk = A.fam_kill(rs)
    if fk:
        t, objs = fk
        rec = [21, len(objs)]
        allpos = []
        for tag, v in objs:
            if tag[0] == "face":
                ob = (0, tag[1], 0, v)
            elif tag[0] == "run":
                ob = (1, tag[1][0], len(tag[1]), v)
            else:
                ob = (2, tag[1], 0, v)
            rec += list(ob)
            allpos += lay.obj_pos(ob)
        return rec, allpos
    return [23, 0], []


STATS = {}


def build_tree(order, ori, gl):
    lay = Lay(order, ori, gl)
    gaps = lay.gaps
    cons = [(r, lay.rule(*r)) for r in lay.rules()]
    gset = set(gaps)
    rank = {g: k for k, g in enumerate(gaps)}
    fixed = [(r, c) for r, c in cons if not any(q in gset for q in T.pos(c))]
    for r, c in fixed:
        if not con_ok(c, lay.w):
            STATS["tpl_pruned"] += 1
            return [10]
    bins = {g: [] for g in gaps}
    for r, c in cons:
        gs = [q for q in T.pos(c) if q in gset]
        if gs:
            bins[max(gs, key=lambda q: rank[q])].append((r, c))

    def node(k, w):
        """Returns (record list, best witness rank)."""
        if k == len(gaps):
            rec, pos = kill_at(lay, w, order, ori, gl)
            r = 99 if rec[0] == 23 else max([rank[q] for q in pos if q in rank], default=-1)
            STATS["leaf_" + str(rec[0])] += 1
            return rec, r, rec
        g = gaps[k]
        kids = []
        best = None
        for v in VALS:
            w2 = list(w)
            w2[g] = v
            bad = next((r for r, c in bins[g] if not con_ok(c, w2)), None)
            if bad is not None:
                kids.append([13])
                continue
            rec, rr, wit = node(k + 1, w2)
            kids.append(rec)
            if wit is not None and (best is None or rr < best[0]):
                best = (rr, wit)
        if best is not None and best[0] < k and best[1][0] != 23:
            STATS["hoisted"] += 1
            return list(best[1]), best[0], best[1]
        out = [12]
        for kd in kids:
            out += kd
        return out, (best[0] if best else 99), (best[1] if best else None)

    rec, _, _ = node(0, list(lay.w))
    return [11] + rec


# ---------------------------------------------------------------- Python checker (twin of the Lean checker)
def check_tpl(order, ori, gl, code, i):
    lay = Lay(order, ori, gl)
    tag = code[i]
    if tag == 10:
        cons = [lay.rule(*r) for r in lay.rules()]
        return any(con_ready(c, lay.w) and not con_ok(c, lay.w) for c in cons), i + 1
    if tag != 11:
        return False, i
    return check_node(lay, lay.gaps, 0, list(lay.w), code, i + 1)


def check_node(lay, gaps, k, w, code, i):
    CHK["nodes"] += 1
    tag = code[i]
    if tag == 20:
        CHK["kills"] += 1
        b = lay.run_bnd(w, code[i + 1], code[i + 2])
        return (b is not None and b in U7), i + 3
    if tag == 21:
        CHK["kills"] += 1
        n = code[i + 1]
        objs = [tuple(code[i + 2 + 4 * t: i + 6 + 4 * t]) for t in range(n)]
        return lay.fam_ok(w, objs), i + 2 + 4 * n
    if tag == 22:
        CHK["kills"] += 1
        return lay.max_ok(w, code[i + 1], code[i + 2]), i + 3
    if tag == 23:
        CHK["lm"] += 1
        return True, i + 2
    if tag != 12 or k == len(gaps):
        return False, i
    j = i + 1
    g = gaps[k]
    for v in VALS:
        w2 = list(w)
        w2[g] = v
        if code[j] == 13:
            cons = [lay.rule(*r) for r in lay.rules()]
            if not any(g in T.pos(c) and con_ready(c, w2) and not con_ok(c, w2) for c in cons):
                return False, j
            j += 1
        else:
            ok, j = check_node(lay, gaps, k + 1, w2, code, j)
            if not ok:
                return False, j
    return True, j


CHK = {}


def run_point(name, cls):
    for k in ("tpl_pruned", "hoisted", "leaf_20", "leaf_21", "leaf_22", "leaf_23"):
        STATS[k] = 0
    first, rest = cls[0], cls[1:]
    G = 17 - sum(len(T.CHAIN[c]) for c in cls)
    orders = []
    for perm in T.dperms(rest):
        code = []
        for o in orientsP([first] + perm):
            for gl in T.comps(G, len(cls)):
                code += build_tree([first] + perm, o, gl)
        orders.append((perm, code))
    for k in ("nodes", "kills", "lm"):
        CHK[k] = 0
    allok = True
    for perm, code in orders:
        i = 0
        for o in orientsP([first] + perm):
            for gl in T.comps(G, len(cls)):
                ok, i = check_tpl([first] + perm, o, gl, code, i)
                allok = allok and ok
        allok = allok and i == len(code)
    n = sum(len(c) for _, c in orders)
    print("%s: %d orders, code length %d naturals; build %s; Python check %s, %s" %
          (name, len(orders), n, dict(STATS), allok, dict(CHK)), flush=True)
    return first, orders


def write_lean(mod, title, first, orders, pname):
    lines = ["/-", "Erdős Problem 64 for cubic planar graphs: certificate pilot, the prefix-tree certificate of %s" % title,
             "(agent R10F, 2026-12-09). Generated by `fullproof/lean/R10F/scripts/r10f_cert17.py` (run 105).", "-/",
             "module", "", "public import Erdos64.Planar.Top.R10FCert17", "", "@[expose] public section", "",
             "namespace Erdos64.Planar.Top.R10F.Arr17K", ""]
    for k, (perm, code) in enumerate(orders):
        lines.append("/-- %s, cyclic order %s. -/" % (pname, [first] + perm))
        lines.append("def %s_c%d : List ℕ := %s" % (pname, k + 1, json.dumps(code)))
        lines.append("")
        lines.append("theorem %s_ok%d : certOrder %d %s %s_c%d = true := by" % (pname, k + 1, first, perm, pname, k + 1))
        lines.append("  decide +kernel")
        lines.append("")
    lines += ["end Erdos64.Planar.Top.R10F.Arr17K", "", "end", ""]
    with open(LEAN + mod + ".lean", "w") as fh:
        fh.write("\n".join(lines))
    print("wrote", mod, "lines", len(lines))


def main():
    t0 = time.time()
    f93, o93 = run_point("point 93", [6, 0, 1, 1, 1, 1, 8])
    f1, o1 = run_point("point 1", [3, 8, 11, 14])
    print("python time %.0f s" % (time.time() - t0))
    json.dump({"p93": [(p, c) for p, c in o93], "p1": [(p, c) for p, c in o1]},
              open(os.path.join(HERE, "..", "wd9", "r10f_cert17_trees.json"), "w"))
    if len(sys.argv) > 1 and sys.argv[1] == "lean":
        write_lean("R10FCert17P93", "S17B point 93 {S3a, S3b x4, S35C, S636}", f93, o93, "p93")
        write_lean("R10FCert17P1", "S17B point 1 {S35a, S636, S63653, T66566}", f1, o1, "p1")


if __name__ == "__main__":
    main()
