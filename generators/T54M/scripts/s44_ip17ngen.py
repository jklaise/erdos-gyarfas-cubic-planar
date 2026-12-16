"""s44 (Step 17): Nat certificate modules for IP17 (Lean `NCert` of Top/T54M17IPNat.lean), from the s43 search.

Runs the search part of s43_ip17gen.py (exact Fraction duals, Lean data only), converts every tree to positions of
`vars17` and Nat data (per dual leaf the scale d = lcm of the weight denominators; gains scaled by 30, target 220),
checks every converted tree with a Python mirror of `NCert.ok` (same list functions as the Lean file), cuts F2A into
subtrees of at most NMAX nodes (one theorem each; modules of at most MODMAX nodes) and writes:
  Top/T54M17IPNTab.lean (cut-point bounds as `lset` chains), Top/T54M17IPN0.lean (F1, F2B),
  Top/T54M17IPN1..Nk.lean (F2A subtrees), Top/T54M17IP.lean (`ip17_proved : IP17`).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B s44_ip17ngen.py [NMAX] [MODMAX]
"""
import json
import sys
from fractions import Fraction as F
from math import gcd

sys.setrecursionlimit(200000)
SRC = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/T54M/scripts/s43_ip17gen.py"
code = open(SRC).read()
head = code.split("# ---------------------------------------------------------------- Lean output (v2")[0]
exec(head)  # noqa: S102  (trees, VARS, P, FN, MF, SG, G, PTS, CASES, size, TOP, WD)

def nsize(t):
    return 1 if t[0] != "split" else 1 + nsize(t[3]) + nsize(t[4])


NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
MODMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
POS = {v: j for j, v in enumerate(VARS)}
NV = len(VARS)
assert NV == 39
P_ = [P[v] for v in VARS]
FN_ = [FN[v] for v in VARS]
MF_ = [MF[v] for v in VARS]
SG_ = [SG[v] for v in VARS]
MA_ = [6 * SG[v] + MF[v] for v in VARS]
G30 = [G[v] * 30 for v in VARS]
assert all(g.denominator == 1 and g > 0 for g in G30)
G30 = [int(g) for g in G30]
LO0 = [0] * NV
HI0L = [17 // P[v] for v in VARS]
NROW = {"cap": (P_, [], 17, 0), "fnLo": (FN_, [], 1, 0), "fnHi": ([], FN_, 0, 2), "mA": (MA_, [], 14, 0),
        "sgLo": (SG_, [], 2, 0), "mB": (MF_, [], 2, 0), "sgHi": ([], SG_, 0, 3)}
NPROB = {case: [NROW[n] for n in CASES[case][0]] for case in CASES}
# the Lean lists of T54M17IPNat.lean (checked equal)
LEAN_NAT = {
    "nP17": P_, "nFN17": FN_, "nMF17": MF_, "nSG17": SG_, "nMA17": MA_, "nG30": G30, "nhi0": HI0L, "nlo0": LO0}
nat_src = open(TOP + "T54M17IPNat.lean").read()
for name, val in LEAN_NAT.items():
    i = nat_src.index("def %s : List ℕ := [" % name)
    body = nat_src[i:nat_src.index("]", i)].split("[", 1)[1]
    assert [int(t) for t in body.replace("\n", " ").split(",")] == val, name


# ------------------------------------------------ Python mirror of the Lean functions
def ndot(a, b):
    return sum(x * y for x, y in zip(a, b))


def vadd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def vscale(c, a):
    return [c * x for x in a]


def vcomb(ys, rs):
    if not ys or not rs:
        return []
    return vadd(vscale(ys[0], rs[0]), vcomb(ys[1:], rs[1:]))


def vle(a, b):
    for i, x in enumerate(a):
        if x > (b[i] if i < len(b) else 0):
            return False
    return True


def lset(l, w, a):
    if w < len(l):
        l = list(l)
        l[w] = a
    return l


def getD(l, j):
    return l[j] if j < len(l) else 0


def nok(C, prob, lo, hi):
    if C[0] == "dual":
        _, d, yp, yh, yl = C
        if not d > 0:
            return False
        L = vadd(vscale(d, G30), vscale(30, vadd(vcomb(yp, [r[1] for r in prob]), yl)))
        R = vscale(30, vadd(vcomb(yp, [r[0] for r in prob]), yh))
        if not vle(L, R):
            return False
        return (30 * (ndot(yp, [r[2] for r in prob]) + ndot(yh, hi))
                <= 220 * d + 30 * (ndot(yp, [r[3] for r in prob]) + ndot(yl, lo)))
    if C[0] == "point":
        i = C[1]
        if not i < len(PTS):
            return False
        q = [PTS[i].count(v) for v in VARS]
        return lo == q and hi == q
    _, w, k, c1, c2 = C
    return (nok(c1, prob, lo, lset(hi, w, min(getD(hi, w), k)))
            and nok(c2, prob, lset(lo, w, max(getD(lo, w), k + 1)), hi))


# ------------------------------------------------ conversion
def conv(t):
    if t[0] == "dual":
        _, yp, yh, yl = t
        d = 1
        for w in list(yp) + [w for _, w in yh] + [w for _, w in yl]:
            w = F(w)
            d = d * w.denominator // gcd(d, w.denominator)
        Yp = [F(w) * d for w in yp]
        Yh = [0] * NV
        Yl = [0] * NV
        for v, w in yh:
            Yh[POS[v]] += F(w) * d
        for v, w in yl:
            Yl[POS[v]] += F(w) * d
        assert all(F(x).denominator == 1 and x >= 0 for x in Yp + Yh + Yl)
        return ("dual", d, [int(x) for x in Yp], [int(x) for x in Yh], [int(x) for x in Yl])
    if t[0] == "point":
        return ("point", t[1])
    _, w, k, c1, c2 = t
    return ("split", POS[w], k, conv(c1), conv(c2))


NT = {case: conv(trees[case]) for case in ("F1", "F2B", "F2A")}
for case in ("F1", "F2B", "F2A"):
    assert nok(NT[case], NPROB[case], LO0, HI0L), case
    print("%s: Nat certificate checked (Python mirror of NCert.ok), nodes %d" % (case, nsize(NT[case])), flush=True)


def maxd(t):
    if t[0] == "dual":
        return max([t[1]] + t[2] + t[3] + t[4])
    if t[0] == "point":
        return 0
    return max(maxd(t[3]), maxd(t[4]))


print("largest Nat in the certificates:", max(maxd(NT[c]) for c in NT), flush=True)

# ------------------------------------------------ cut F2A
CUTS = []   # (kind, parent name, w, k, own index)
SUBS = []   # (lo name, hi name, tree)


def cut(t, lo_name, hi_name):
    if nsize(t) <= NMAX or t[0] != "split":
        SUBS.append((lo_name, hi_name, t))
        return ("sub", len(SUBS) - 1)
    _, w, k, c1, c2 = t
    n = len(CUTS)
    CUTS.append(("hi", hi_name, w, k, n))
    m = len(CUTS)
    CUTS.append(("lo", lo_name, w, k, m))
    return ("split", w, k, cut(c1, lo_name, "nctxHi%d" % n), cut(c2, "nctxLo%d" % m, hi_name))


TOPT = cut(NT["F2A"], "nlo0", "nhi0")
groups, cur, cur_n = [], [], 0
for i, (_, _, t) in enumerate(SUBS):
    n = nsize(t)
    if cur and cur_n + n > MODMAX:
        groups.append(cur)
        cur, cur_n = [], 0
    cur.append(i)
    cur_n += n
if cur:
    groups.append(cur)
print("F2A: %d subtrees (max %d nodes), %d cut nodes, %d modules (nodes %s)"
      % (len(SUBS), max(nsize(s[2]) for s in SUBS), len(CUTS) // 2, len(groups),
         [sum(nsize(SUBS[i][2]) for i in g) for g in groups]), flush=True)


# ------------------------------------------------ Lean output
def header(what, imports):
    return """/-
Erdős Problem 64 for cubic planar graphs: %s (generated by
fullproof/lean/T54M/scripts/s44_ip17ngen.py; agent T54M, 2026-12-10).
-/
module

%s
""" % (what, "\n".join("public import Erdos64.Planar.Top.%s" % m for m in imports))


OPEN = """
@[expose] public section

namespace Erdos64.Planar.Top.T54M

open Erdos64.Planar.Top.Brg HK.S3

"""
CLOSE = """
end Erdos64.Planar.Top.T54M

end

"""


def lst(a):
    return "[" + ", ".join(str(x) for x in a) + "]"


def term(t, ind):
    if t[0] == "dual":
        _, d, yp, yh, yl = t
        return "%s(.dual %d %s %s %s)" % (ind, d, lst(yp), lst(yh), lst(yl) if any(yl) else "[]")
    if t[0] == "point":
        return "%s(.point %d)" % (ind, t[1])
    _, w, k, c1, c2 = t
    return "%s(.split %d %d\n%s\n%s)" % (ind, w, k, term(c1, ind + " "), term(c2, ind + " "))


def cert_block(name, doc, tree, prob, lo, hi):
    return """set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- %s (%d nodes). -/
noncomputable def %s : NCert :=
%s

set_option maxRecDepth 8192 in
theorem %s_ok : %s.ok 30 220 nG30 vars17 ptsIP17 %s %s %s = true := by
  decide +kernel
""" % (doc, nsize(tree), name, term(tree, "  "), name, name, prob, lo, hi)


ctx_lines = []
for kind, parent, w, k, n in CUTS:
    if kind == "hi":
        ctx_lines.append("/-- Upper bounds after `x[%d] ≤ %d`. -/\ndef nctxHi%d : List ℕ := lset %s %d (min (%s.getD %d 0) %d)"
                         % (w, k, n, parent, w, parent, w, k))
    else:
        ctx_lines.append("/-- Lower bounds after `x[%d] ≥ %d`. -/\ndef nctxLo%d : List ℕ := lset %s %d (max (%s.getD %d 0) (%d + 1))"
                         % (w, k + 1, n, parent, w, parent, w, k))
files = {}
files["T54M17IPNTab"] = (header("the cut points of the F2A certificate of the IP at 17", ["T54M17IPNat"]) + OPEN
                         + "\n\n".join(ctx_lines) + "\n" + CLOSE)
files["T54M17IPN0"] = (header("the certificates of the leaves F1 and F2B of the IP at 17", ["T54M17IPNat"]) + OPEN
                       + cert_block("ncF1", "The certificate of the leaf F1", NT["F1"], "nprobF1", "nlo0", "nhi0")
                       + "\n" + cert_block("ncF2B", "The certificate of the leaf F2B", NT["F2B"], "nprobF2B", "nlo0",
                                           "nhi0")
                       + CLOSE + "#print axioms Erdos64.Planar.Top.T54M.ncF1_ok\n"
                       + "#print axioms Erdos64.Planar.Top.T54M.ncF2B_ok\n")
for gi, grp in enumerate(groups):
    body = "\n".join(cert_block("ncSubA%d" % (i + 1), "The F2A subtree %d" % (i + 1), SUBS[i][2], "nprobF2A",
                                SUBS[i][0], SUBS[i][1]) for i in grp)
    files["T54M17IPN%d" % (gi + 1)] = (
        header("the F2A subtrees %s of the IP certificate at 17" % ", ".join(str(i + 1) for i in grp),
               ["T54M17IPNTab"])
        + OPEN + body + CLOSE
        + "".join("#print axioms Erdos64.Planar.Top.T54M.ncSubA%d_ok\n" % (i + 1) for i in grp))


def top_tactic(node, inv, ind):
    if node[0] == "sub":
        i = node[1]
        lo_name, hi_name, _ = SUBS[i]
        return ["%sexact S _ %s %s ncSubA%d_ok %s" % (ind, lo_name, hi_name, i + 1, inv)]
    _, w, k, n1, n2 = node
    d = len(ind)
    out = ["%sby_cases c%d : xs.getD %d 0 ≤ %d" % (ind, d, w, k)]
    out.append("%s· have i%d := ninv_hi %s %d %d c%d" % (ind, d, inv, w, k, d))
    out += top_tactic(n1, "i%d" % d, ind + "  ")
    out.append("%s· have i%d := ninv_lo %s %d %d (by omega)" % (ind, d, inv, w, k))
    out += top_tactic(n2, "i%d" % d, ind + "  ")
    return out


fmods = ["T54M17IPN%d" % (gi + 1) for gi in range(len(groups))]
files["T54M17IP"] = (header("`IP17` PROVED, the no-case IP at length 17", ["T54M17IPN0"] + fmods) + """
/-!
# `IP17` (the arithmetic named input of the size-17 skeleton) PROVED

`ip17_proved : IP17`. The three leaves of the program (F1, F2A, F2B; `T54M17IPGlue`) each have a Nat
branch-and-bound certificate (`NCert`, `T54M17IPNat`) with LP dual leaves and point leaves (the 624 points
`ptsIP17`). The F2A certificate is cut into %d subtrees (modules `T54M17IPN1..`); the case tree below joins them.
-/
""" % len(SUBS) + OPEN + """/-- The leaf F2A: the case tree of the cut points, a checked subtree at each end. -/
theorem ip17_leafF2A : IP17Leaf probF2A := by
  refine ip17Leaf_of_tree probF2A nprobF2A nrows_F2A fun xs hR hinv0 => ?_
  have S := fun (C : NCert) (lo hi : List ℕ)
      (hok : C.ok 30 220 nG30 vars17 ptsIP17 nprobF2A lo hi = true) (hinv : NInv lo hi xs) =>
    NCert.sound 30 220 nG30 vars17 ptsIP17 nprobF2A xs hR C lo hi hok hinv
%s

/-- **`IP17` PROVED.** -/
theorem ip17_proved : IP17 :=
  ip17_of_leaves (ip17Leaf_of_nok probF1 nprobF1 nrows_F1 ncF1 ncF1_ok) ip17_leafF2A
    (ip17Leaf_of_nok probF2B nprobF2B nrows_F2B ncF2B ncF2B_ok)
""" % "\n".join(top_tactic(TOPT, "hinv0", "  ")) + CLOSE + """#print axioms Erdos64.Planar.Top.T54M.ip17_leafF2A
#print axioms Erdos64.Planar.Top.T54M.ip17_proved
""")
for name, src in files.items():
    open(TOP + name + ".lean", "w").write(src)
json.dump({"F1": nsize(NT["F1"]), "F2B": nsize(NT["F2B"]), "F2A": nsize(NT["F2A"]), "subs": [nsize(s[2]) for s in SUBS],
           "groups": groups, "nmax": NMAX, "modmax": MODMAX}, open(WD + "s44_sizes.json", "w"))
print("wrote", ", ".join(files), flush=True)
