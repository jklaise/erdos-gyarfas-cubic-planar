"""s43 (Step 17): certificate generator for IP17 (Lean PCert of T54M17IPCert.lean), Lean data only.

Tree rule (COMPUTED tree sizes in the log, H157): elimination DFS. Node: a monotone row exceeded by the lower bounds
-> Farkas dual leaf; cap + one-row Lagrangian bound (mu in {0, 1/6, 1/3, 1/2, 1}) at most the target -> dual leaf;
all variables fixed -> point leaf (a survivor) or dual leaf; a free variable whose increase by one is closed ->
split1 v lo (elimination); else split1 on the first free variable by decreasing g at hi - 1.
Every dual leaf is checked with the semantics of Lean's PCert.ok (exact Fractions). F2A is cut into subtrees of at
most NMAX nodes; the cut points form the top tree, written as a tactic case tree in T54M17IP.lean.
Writes Top/T54M17IPTab.lean (tables, rows, contexts) and Top/T54M17IPGlue.lean only (the Q-form certificate
modules are superseded; the Nat certificates come from s44_ip17ngen.py, which runs the search part of this file).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B s43_ip17gen.py
"""
import json
import re
import sys
from fractions import Fraction as F

sys.setrecursionlimit(200000)
TOP = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/Top/"
WD = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/T54M/wd/"
NMAX = 2400


def lean_list(fname, name):
    txt = open(TOP + fname).read()
    m = re.search(r"def %s[^:]*:[^=]*:=\s*\(?\s*\[([^\]]*)\]" % re.escape(name), txt)
    assert m, name
    return [F(x.replace(" ", "")) for x in m.group(1).replace("\n", " ").split(",")]


TDXM = [int(x) for x in lean_list("T54M18IP.lean", "pv18")]
UW = lean_list("T54MDrive.lean", "uW")
CVAL = lean_list("T54M17Tab.lean", "cval17")
KFN = [int(x) for x in lean_list("T54M18IP.lean", "keyFN")]
KMF = [int(x) for x in lean_list("T54M18IP.lean", "keyMF")]
KSIX = [int(x) for x in lean_list("T54M18IP.lean", "keySix")]
VARS = list(range(23)) + [113, 114, 117, 118, 119, 120, 122, 123, 127, 128, 129, 130, 133, 134, 135, 136]
KOC = [1, 1, 1, 2, 2, 3, 21, 4, 5, 6, 8, 10, 11, 16, 26, 12, 7, 15, 31, 32, 9, 24, 25]


def key(v):
    return KOC[v] if v < 23 else v - 100


P = {v: TDXM[key(v)] for v in VARS}
FN = {v: KFN[key(v)] for v in VARS}
MF = {v: KMF[key(v)] for v in VARS}
SG = {v: KSIX[key(v)] for v in VARS}
U = {v: (CVAL[v] if v < 23 else UW[key(v)]) for v in VARS}
G = {v: U[v] - F(P[v], 3) for v in VARS}
TARGET = F(22, 3)
HI0 = {v: 17 // P[v] for v in VARS}
assert all(G[v] > 0 and P[v] > 0 for v in VARS)
ORDER = sorted(VARS, key=lambda v: (-G[v], v))
txt = open(TOP + "T54M17IPData.lean").read()
body = txt[txt.index("def ptsIP17"):]
PTS = [[int(t) for t in m.split(",") if t.strip()] for m in re.findall(r"\[([0-9, ]*)\]", body)]
assert len(PTS) == 624
PIDX = {tuple(sorted(p)): i for i, p in enumerate(PTS)}


def row(coef, b):
    return ({v: F(coef(v)) for v in VARS}, F(b))


CAP = row(lambda v: P[v], 17)
ROWDEF = {
    "cap": CAP, "fnLo": row(lambda v: FN[v], 1), "fnHi": row(lambda v: -FN[v], -2),
    "mA": row(lambda v: MF[v] + 6 * SG[v], 14), "sgLo": row(lambda v: SG[v], 2),
    "mB": row(lambda v: MF[v], 2), "sgHi": row(lambda v: -SG[v], -3)}
CASES = {"F1": (["cap", "fnLo"], [0, 1], 1), "F2A": (["cap", "fnHi", "mA", "sgLo"], [0, 2, 3], 2),
         "F2B": (["cap", "fnHi", "mB", "sgHi"], [0, 2], 2)}
MUS = [F(0), F(1, 6), F(1, 3), F(1, 2), F(1)]


def dual_check(prob, lo, hi, d):
    """Lean's dualOK on dualList: weights >= 0, comb >= g on every variable, combined rhs <= target."""
    _, yp, yh, yl = d
    assert all(w >= 0 for w in yp) and all(w >= 0 for _, w in yh) and all(w >= 0 for _, w in yl)
    assert all(v in VARS for v, _ in yl) and len(yp) <= len(prob)
    comb = {v: sum(w * prob[i][0][v] for i, w in enumerate(yp)) for v in VARS}
    rhs = sum(w * prob[i][1] for i, w in enumerate(yp))
    for v, w in yh:
        if v in comb:
            comb[v] += w
        rhs += w * hi[v]
    for v, w in yl:
        comb[v] -= w
        rhs -= w * lo[v]
    for v in VARS:
        assert comb[v] >= G[v], ("coef", v)
    assert rhs <= TARGET, "rhs"


def mk_dual(prob, lo, hi, wprob):
    comb = {v: sum(wprob[i] * prob[i][0][v] for i in range(len(prob))) for v in VARS}
    yh, yl = [], []
    for v in VARS:
        r = G[v] - comb[v]
        if r > 0:
            yh.append((v, r))
        elif r < 0 and lo[v] > 0:
            yl.append((v, min(-r, -r)))
    yp = list(wprob)
    while yp and yp[-1] == 0:
        yp.pop()
    d = ("dual", yp, yh, yl)
    return d


def farkas(prob, mono, lo, hi):
    for i in mono:
        a, b = prob[i]
        s = sum(a[v] * lo[v] for v in VARS)
        if s > b:
            Mc = max(G[v] / P[v] for v in VARS)
            K = (Mc * 17 - TARGET) / (s - b) + 1
            w = [F(0)] * len(prob)
            w[i] += K
            w[0] += Mc
            yl = [(v, K * a[v]) for v in VARS if a[v] > 0 and lo[v] > 0]
            yp = list(w)
            while yp and yp[-1] == 0:
                yp.pop()
            return ("dual", yp, [], yl)
    return None


def knap(gain, cap, lo, hi):
    its = sorted([v for v in VARS if lo[v] < hi[v] and gain[v] > 0], key=lambda v: (-(gain[v] / P[v]), v))
    tot, c, lam = F(0), F(cap), F(0)
    for v in its:
        if c <= 0:
            lam = gain[v] / P[v]
            break
        take = min(F(hi[v] - lo[v]), c / P[v])
        tot += take * gain[v]
        c -= take * P[v]
        if take < hi[v] - lo[v]:
            lam = gain[v] / P[v]
            break
    return tot, lam


def bound_dual(prob, mrow, lo, hi):
    capl = 17 - sum(P[v] * lo[v] for v in VARS)
    am, bm = prob[mrow]
    base_g = sum(G[v] * lo[v] for v in VARS)
    base_m = sum(am[v] * lo[v] for v in VARS)
    best = None
    for mu in MUS:
        gain = {v: G[v] - mu * am[v] for v in VARS}
        tot, lam = knap(gain, capl, lo, hi)
        val = base_g + mu * (bm - base_m) + tot
        if best is None or val < best[0]:
            best = (val, mu, lam)
        if best[0] <= TARGET:
            break
    val, mu, lam = best
    if val > TARGET:
        return None
    w = [F(0)] * len(prob)
    w[0] = lam
    w[mrow] += mu
    return mk_dual(prob, lo, hi, w)


def mono_bad(prob, mono, lo):
    return any(sum(prob[i][0][v] * lo[v] for v in VARS) > prob[i][1] for i in mono)


def point_leaf(prob, lo, hi):
    pt = tuple(sorted(v for v in VARS for _ in range(lo[v])))
    viol = [i for i, (a, b) in enumerate(prob) if sum(a[v] * lo[v] for v in VARS) > b]
    tot = sum(G[v] * lo[v] for v in VARS)
    if not viol and tot > TARGET:
        assert pt in PIDX, ("survivor not in ptsIP17", pt)
        STATS["point"] += 1
        STATS["pts"].add(PIDX[pt])
        return ("point", PIDX[pt])
    if not viol:
        return ("dual", [], [(v, G[v]) for v in VARS], [])
    i = viol[0]
    a, b = prob[i]
    s = sum(a[v] * lo[v] for v in VARS)
    K = (tot - TARGET) / (s - b) + 1 if tot > TARGET else F(0)
    w = [F(0)] * len(prob)
    w[i] = K
    yh, yl = [], []
    for v in VARS:
        c = G[v] - K * a[v]
        if c > 0:
            yh.append((v, c))
        elif c < 0:
            yl.append((v, -c))
    yp = list(w)
    while yp and yp[-1] == 0:
        yp.pop()
    return ("dual", yp, yh, yl)


STATS = {}


def solve(prob, mono, mrow, lo, hi):
    STATS["nodes"] += 1
    d = farkas(prob, mono, lo, hi)
    if d is None:
        d = bound_dual(prob, mrow, lo, hi)
    if d is not None:
        dual_check(prob, lo, hi, d)
        STATS["dual"] += 1
        return d
    free = [v for v in ORDER if lo[v] < hi[v]]
    if not free:
        d = point_leaf(prob, lo, hi)
        if d[0] == "dual":
            dual_check(prob, lo, hi, d)
            STATS["dual"] += 1
        return d
    for v in free:
        l2 = dict(lo)
        l2[v] = lo[v] + 1
        if mono_bad(prob, mono, l2) or bound_dual(prob, mrow, l2, hi) is not None:
            STATS["elim"] += 1
            h2 = dict(hi)
            h2[v] = lo[v]
            return ("split1", v, lo[v], solve(prob, mono, mrow, lo, h2), solve(prob, mono, mrow, l2, hi))
    j = free[0]
    k = hi[j] - 1
    h2 = dict(hi)
    h2[j] = k
    l2 = dict(lo)
    l2[j] = k + 1
    return ("split1", j, k, solve(prob, mono, mrow, lo, h2), solve(prob, mono, mrow, l2, hi))


def size(t):
    return 1 if t[0] != "split1" else 1 + size(t[3]) + size(t[4])


def qlean(q):
    q = F(q)
    return str(q.numerator) if q.denominator == 1 else "%d / %d" % (q.numerator, q.denominator)


def lean_term(t, ind=""):
    """the PCert term (one line per node, nested by indentation)."""
    if t[0] == "dual":
        _, yp, yh, yl = t
        return "%s(.dual [%s] [%s] [%s] [])" % (ind, ", ".join(qlean(w) for w in yp),
                                                 ", ".join("(%d, %s)" % (v, qlean(w)) for v, w in yh),
                                                 ", ".join("(%d, %s)" % (v, qlean(w)) for v, w in yl))
    if t[0] == "point":
        return "%s(.point %d)" % (ind, t[1])
    _, w, k, c1, c2 = t
    return "%s(.split1 %d %d\n%s\n%s)" % (ind, w, k, lean_term(c1, ind + " "), lean_term(c2, ind + " "))


trees = {}
for case in ("F1", "F2B", "F2A"):
    names, mono, mrow = CASES[case]
    prob = [ROWDEF[n] for n in names]
    STATS.update(nodes=0, dual=0, point=0, elim=0, pts=set())
    trees[case] = solve(prob, mono, mrow, {v: 0 for v in VARS}, dict(HI0))
    print("%s: nodes %d, dual leaves %d, point leaves %d (distinct %d), eliminations %d"
          % (case, STATS["nodes"], STATS["dual"], STATS["point"], len(STATS["pts"]), STATS["elim"]), flush=True)
    if case == "F2A":
        assert len(STATS["pts"]) == 624

# cut F2A into subtrees of at most NMAX nodes
subs = []          # (name, ctx index, tree)
ctxs = [("ctxLo0", None, None, None, "ctxHi0", None)]   # (loName, parentLo, w, k, hiName, kind) placeholder


def cut(t, lo_name, hi_name, path, top):
    """returns the top-tree node: ('sub', i) or ('split', w, k, lo-node, hi-node)."""
    if size(t) <= NMAX or t[0] != "split1":
        subs.append((lo_name, hi_name, t))
        return ("sub", len(subs) - 1)
    _, w, k, c1, c2 = t
    n = len(CTX)
    CTX.append(("hi", hi_name, w, k, n))   # child 1: hi updated
    lo1, hi1 = lo_name, "ctxHi%d" % n
    m = len(CTX)
    CTX.append(("lo", lo_name, w, k, m))   # child 2: lo updated
    lo2, hi2 = "ctxLo%d" % m, hi_name
    return ("split", w, k, cut(c1, lo1, hi1, path + [(w, k, 0)], top), cut(c2, lo2, hi2, path + [(w, k, 1)], top))


CTX = []
TOPT = cut(trees["F2A"], "ctxLo", "ctxHi", [], True)
print("F2A subtrees %d (sizes %s), top cuts %d" % (len(subs), [size(s[2]) for s in subs], len(CTX)), flush=True)
json.dump({"F1": size(trees["F1"]), "F2B": size(trees["F2B"]), "F2A": size(trees["F2A"]),
           "subs": [size(s[2]) for s in subs]}, open(WD + "s43_sizes.json", "w"))


# ---------------------------------------------------------------- Lean output (v2: Tab, Glue, S0..Sn, IP)
NV = 137
tabP = [P.get(v, 0) for v in range(NV)]
tabFN = [FN.get(v, 0) for v in range(NV)]
tabMF = [MF.get(v, 0) for v in range(NV)]
tabSG = [SG.get(v, 0) for v in range(NV)]
tabG = [G.get(v, F(0)) for v in range(NV)]
ctx_lines = []
for kind, parent, w, k, n in CTX:
    if kind == "hi":
        ctx_lines.append("/-- The upper bounds after `x_%d ≤ %d`. -/\ndef ctxHi%d : ℕ → ℕ := upd %s %d (min (%s %d) %d)"
                         % (w, k, n, parent, w, parent, w, k))
    else:
        ctx_lines.append("/-- The lower bounds after `x_%d ≥ %d`. -/\ndef ctxLo%d : ℕ → ℕ := upd %s %d (max (%s %d) (%d + 1))"
                         % (w, k + 1, n, parent, w, parent, w, k))


def header(what, imports):
    return """/-
Erdős Problem 64 for cubic planar graphs: %s (generated by
fullproof/lean/T54M/scripts/s43_ip17gen.py; agent T54M, 2026-12-10).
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

tab_src = header("the tables, rows and contexts of the size-17 IP certificate", ["T54M17IPCert", "T54M17IPData"]) + """
/-!
# Tables, rows and contexts of the IP certificate at 17

Tables by variable value (`0..136`; zero outside `vars17`): path length, `=F`, M, six-type, gain. Rows of the three
leaves (`probF1`, `probF2A`, `probF2B`), the start bounds (`ctxLo`, `ctxHi`) and the bounds at the cut points of the
F2A tree. `ip17_tabs`: the tables agree with `tdxM`, `keyFN`, `keyMF`, `keySix`, `u17` on `vars17`.
-/
""" + OPEN + """def ipP17 : List ℕ := %s
def ipFN17 : List ℕ := %s
def ipMF17 : List ℕ := %s
def ipSG17 : List ℕ := %s
def ipG17 : List ℚ := [%s]

/-- The gain of an IP variable. -/
def gT17 (v : ℕ) : ℚ := ipG17.getD v 0

def capRow17 : Row := ⟨fun v => (ipP17.getD v 0 : ℚ), 17⟩
def fnLoRow17 : Row := ⟨fun v => (ipFN17.getD v 0 : ℚ), 1⟩
def fnHiRow17 : Row := ⟨fun v => -(ipFN17.getD v 0 : ℚ), -2⟩
def mARow17 : Row := ⟨fun v => 6 * (ipSG17.getD v 0 : ℚ) + (ipMF17.getD v 0 : ℚ), 14⟩
def sgLoRow17 : Row := ⟨fun v => (ipSG17.getD v 0 : ℚ), 2⟩
def mBRow17 : Row := ⟨fun v => (ipMF17.getD v 0 : ℚ), 2⟩
def sgHiRow17 : Row := ⟨fun v => -(ipSG17.getD v 0 : ℚ), -3⟩

def probF1 : List Row := [capRow17, fnLoRow17]
def probF2A : List Row := [capRow17, fnHiRow17, mARow17, sgLoRow17]
def probF2B : List Row := [capRow17, fnHiRow17, mBRow17, sgHiRow17]

/-- The start bounds: `0 ≤ x_v ≤ 17 / |P_v|`. -/
def ctxLo : ℕ → ℕ := fun _ => 0
def ctxHi : ℕ → ℕ := fun v => 17 / ipP17.getD v 0

%s

theorem ip17_tabs : ∀ v ∈ vars17, ipP17.getD v 0 = Tree.tdxM (keyOfVar v) ∧ 0 < ipP17.getD v 0 ∧
    ipFN17.getD v 0 = keyFN (keyOfVar v) ∧ ipMF17.getD v 0 = keyMF (keyOfVar v) ∧
    ipSG17.getD v 0 = keySix (keyOfVar v) ∧ gT17 v = u17 v - (Tree.tdxM (keyOfVar v) : ℚ) / 3 := by
  decide +kernel
""" % (str(tabP), str(tabFN), str(tabMF), str(tabSG), ", ".join(qlean(g) for g in tabG), "\n\n".join(ctx_lines)) \
    + CLOSE + "#print axioms Erdos64.Planar.Top.T54M.ip17_tabs\n"
open(TOP + "T54M17IPTab.lean", "w").write(tab_src)

glue_src = header("the reduction of `IP17` to the three certificate leaves", ["T54M17IPTab"]) + """
/-!
# `IP17` from three leaf statements

`IP17Leaf prob`: every `x` that satisfies the rows `prob` and the start bounds has total at most `22/3` or is one of
the points `ptsIP17`. `ip17Leaf_of_ok`: a checked certificate gives the leaf statement (`PCert.sound`).
`ip17_of_leaves`: the leaves F1 (at most one `=F` member), F2A (two or more `=F` members, at most two six-type
members: `∑ (6 six + M) ≤ 14`) and F2B (three or more six-type members: `∑ M ≤ 2`) give `IP17`.
-/
""" + OPEN + """/-- The conclusion of a certificate for the rows `prob` at the start bounds. -/
def IP17Leaf (prob : List Row) : Prop :=
  ∀ x : ℕ → ℕ, (∀ r ∈ prob, HoldsV vars17 r x) → PInv vars17 ctxLo ctxHi [] x →
    vsum vars17 gT17 x ≤ 22 / 3 ∨ ∃ q ∈ ptsIP17, ∀ v ∈ vars17, x v = q.count v

theorem ip17Leaf_of_ok (prob : List Row) (C : PCert)
    (hok : C.ok vars17 gT17 (22 / 3) ptsIP17 prob ctxLo ctxHi [] = true) : IP17Leaf prob :=
  fun x hR hinv => PCert.sound vars17 vars17_nodup gT17 (22 / 3) ptsIP17 prob x hR C ctxLo ctxHi [] hok hinv

theorem vsum_congr17 (a b : ℕ → ℚ) (x : ℕ → ℕ) (h : ∀ v ∈ vars17, a v = b v) :
    vsum vars17 a x = vsum vars17 b x := by
  unfold vsum
  congr 1
  exact List.map_congr_left fun v hv => by rw [h v hv]

/-- **`IP17` from the three leaves.** -/
theorem ip17_of_leaves (h1 : IP17Leaf probF1) (h2A : IP17Leaf probF2A) (h2B : IP17Leaf probF2B) : IP17 := by
  intro x hcap hM hsurv
  have hT := ip17_tabs
  have eP : vsum vars17 (fun v => (ipP17.getD v 0 : ℚ)) x = ipSum17 x (fun v => (Tree.tdxM (keyOfVar v) : ℚ)) :=
    vsum_congr17 _ _ x fun v hv => by rw [(hT v hv).1]
  have eFN : vsum vars17 (fun v => (ipFN17.getD v 0 : ℚ)) x = ipSum17 x (fun v => (keyFN (keyOfVar v) : ℚ)) :=
    vsum_congr17 _ _ x fun v hv => by rw [(hT v hv).2.2.1]
  have eMF : vsum vars17 (fun v => (ipMF17.getD v 0 : ℚ)) x = ipSum17 x (fun v => (keyMF (keyOfVar v) : ℚ)) :=
    vsum_congr17 _ _ x fun v hv => by rw [(hT v hv).2.2.2.1]
  have eSG : vsum vars17 (fun v => (ipSG17.getD v 0 : ℚ)) x = ipSum17 x (fun v => (keySix (keyOfVar v) : ℚ)) :=
    vsum_congr17 _ _ x fun v hv => by rw [(hT v hv).2.2.2.2.1]
  have eG : vsum vars17 gT17 x = ipSum17 x (fun v => u17 v - (Tree.tdxM (keyOfVar v) : ℚ) / 3) :=
    vsum_congr17 _ _ x fun v hv => (hT v hv).2.2.2.2.2
  have hcap' : vsum vars17 (fun v => (ipP17.getD v 0 : ℚ)) x ≤ 17 := by
    rw [eP]
    exact hcap
  have hcapR : HoldsV vars17 capRow17 x := hcap'
  have hinv0 : PInv vars17 ctxLo ctxHi [] x := by
    refine ⟨fun v hv => ⟨Nat.zero_le _, ?_⟩, by simp⟩
    have h1 := term_le_vsum vars17 (fun v => (ipP17.getD v 0 : ℚ)) x (fun j _ => Nat.cast_nonneg _) hv
    have h2 : ((ipP17.getD v 0 : ℕ) : ℚ) * (x v : ℚ) ≤ 17 := le_trans h1 hcap'
    have h3 : ipP17.getD v 0 * x v ≤ 17 := by exact_mod_cast h2
    exact (Nat.le_div_iff_mul_le (hT v hv).2.1).2 (by rw [Nat.mul_comm]; exact h3)
  have fin : (vsum vars17 gT17 x ≤ 22 / 3 ∨ ∃ q ∈ ptsIP17, ∀ v ∈ vars17, x v = q.count v) →
      ∃ q ∈ ptsIP17, ∀ v ∈ vars17, x v = q.count v := by
    rintro (h | h)
    · rw [eG] at h
      exact absurd hsurv (not_lt.2 h)
    · exact h
  obtain ⟨nF, hnF⟩ : ∃ n : ℕ, vsum vars17 (fun v => (ipFN17.getD v 0 : ℚ)) x = (n : ℚ) :=
    ⟨_, vsum_natCast vars17 (fun v => ipFN17.getD v 0) x⟩
  obtain ⟨nS, hnS⟩ : ∃ n : ℕ, vsum vars17 (fun v => (ipSG17.getD v 0 : ℚ)) x = (n : ℚ) :=
    ⟨_, vsum_natCast vars17 (fun v => ipSG17.getD v 0) x⟩
  by_cases hF : nF ≤ 1
  · -- F1
    apply fin
    refine h1 x ?_ hinv0
    intro r hr
    simp only [probF1, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hcapR
    · show vsum vars17 (fun v => (ipFN17.getD v 0 : ℚ)) x ≤ 1
      rw [hnF]
      exact_mod_cast hF
  · have h2 : (2 : ℚ) ≤ ipSum17 x (fun v => (keyFN (keyOfVar v) : ℚ)) := by
      rw [← eFN, hnF]
      exact_mod_cast (by omega : 2 ≤ nF)
    have hMr := hM h2
    have hfnHi : HoldsV vars17 fnHiRow17 x := by
      show vsum vars17 (fun v => -(ipFN17.getD v 0 : ℚ)) x ≤ -2
      have e : vsum vars17 (fun v => -(ipFN17.getD v 0 : ℚ)) x = -vsum vars17 (fun v => (ipFN17.getD v 0 : ℚ)) x :=
        vsum_neg vars17 _ x
      rw [e, eFN]
      linarith
    by_cases hS : nS ≤ 2
    · -- F2A
      have hSq : ipSum17 x (fun v => (keySix (keyOfVar v) : ℚ)) ≤ 2 := by
        rw [← eSG, hnS]
        exact_mod_cast hS
      rw [min_eq_left hSq] at hMr
      apply fin
      refine h2A x ?_ hinv0
      intro r hr
      simp only [probF2A, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact hcapR
      · exact hfnHi
      · show vsum vars17 (fun v => 6 * (ipSG17.getD v 0 : ℚ) + (ipMF17.getD v 0 : ℚ)) x ≤ 14
        have e : vsum vars17 (fun v => 6 * (ipSG17.getD v 0 : ℚ) + (ipMF17.getD v 0 : ℚ)) x =
            6 * vsum vars17 (fun v => (ipSG17.getD v 0 : ℚ)) x + vsum vars17 (fun v => (ipMF17.getD v 0 : ℚ)) x :=
          vsum_lin vars17 _ _ 6 x
        rw [e, eSG, eMF]
        linarith
      · show vsum vars17 (fun v => (ipSG17.getD v 0 : ℚ)) x ≤ 2
        rw [eSG]
        exact hSq
    · -- F2B
      have hSq : (2 : ℚ) < ipSum17 x (fun v => (keySix (keyOfVar v) : ℚ)) := by
        rw [← eSG, hnS]
        exact_mod_cast (by omega : 2 < nS)
      rw [min_eq_right (le_of_lt hSq)] at hMr
      apply fin
      refine h2B x ?_ hinv0
      intro r hr
      simp only [probF2B, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact hcapR
      · exact hfnHi
      · show vsum vars17 (fun v => (ipMF17.getD v 0 : ℚ)) x ≤ 2
        rw [eMF]
        linarith
      · show vsum vars17 (fun v => -(ipSG17.getD v 0 : ℚ)) x ≤ -3
        have e : vsum vars17 (fun v => -(ipSG17.getD v 0 : ℚ)) x =
            -vsum vars17 (fun v => (ipSG17.getD v 0 : ℚ)) x :=
          vsum_neg vars17 _ x
        rw [e, hnS]
        have : (3 : ℚ) ≤ (nS : ℚ) := by exact_mod_cast (by omega : 3 ≤ nS)
        linarith
""" + CLOSE + """#print axioms Erdos64.Planar.Top.T54M.ip17Leaf_of_ok
#print axioms Erdos64.Planar.Top.T54M.ip17_of_leaves
"""
open(TOP + "T54M17IPGlue.lean", "w").write(glue_src)


# The Q-form certificate modules (T54M17IPS0..) and the Q form of T54M17IP.lean are SUPERSEDED (2026-12-10, too heavy
# for the kernel): this script now writes only T54M17IPTab.lean and T54M17IPGlue.lean. The certificate modules come
# from s44_ip17ngen.py (Nat form; it runs the search part of this file and writes T54M17IPNTab, T54M17IPN0..N20 and
# T54M17IP.lean). Run order for a replay: s43 (Tab, Glue), then s44.
print("wrote T54M17IPTab, T54M17IPGlue (certificates: run s44_ip17ngen.py)", flush=True)
