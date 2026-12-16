"""BRG2: data checks, LP certificates and Lean generation for faces of length 12 and 20..24.

Hypothesis H1 (BRG2_LOG.md). Exact Fractions only. Read-only use of ip/hkip_spec.py, ip/lp_exact.py,
ip/smalln_cf.py and of the Lean sources.

Checks:
  1. per key: |P| from TypeData.lean equals hkip_spec p for every class; Table 5.4 per-key maximum (key 17 =
     22/3) equals Brg15's t54max; =P status and text M (variant C, row (17)) agree over the classes;
     text M equals Arith.lean's shape table (name match) for every =P key;
  2. T-list at 12 (tlistRoutes12, both orientations) and smalln_cf.types_for(12): same allowed keys, same p,
     u, inP;
  3. the sorted pairs of the keys allowed at 12 are all in lgiFamPairs;
  4. LP certificates (lp_exact.simplex) for the two leaves at 12 and 20..24, rows exactly as in Lean:
     leaf A [cap, lo(=P count <= 1)], leaf B [cap, hi(=P count >= 2), M-row with rhs alpha(n) - n - 1];
     an exact replica of Cert.ok (BrgLP.lean) accepts every certificate;
  5. with --write: the tables keyIsPList / keyMList in Top/BrgSplit.lean equal the computed ones, and
     Top/Brg12.lean, Top/Brg2024.lean are written.
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I gen_brg2.py [--write]
"""
import glob
import re
import sys
from fractions import Fraction as F

LEAN = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/"
IPDIR = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/ip"
sys.path.insert(0, IPDIR)
import hkip_spec as HS  # noqa: E402
import smalln_cf as SN  # noqa: E402
from lp_exact import simplex  # noqa: E402

WRITE = "--write" in sys.argv

# ---------------------------------------------------------------- 1. per-key data
KEY2SPEC = {1: ["S3a", "S3b", "S3c"], 2: ["S35a", "S35b"], 3: ["S5"], 4: ["S353"], 5: ["S636"], 6: ["S6365"],
            7: ["S36633"], 8: ["S3563"], 9: ["S636633"], 10: ["S63653"], 11: ["S36"], 12: ["S365"],
            13: ["S9353"], 14: ["S393953"], 15: ["S39335"], 16: ["S53935"], 17: ["S3663663"], 18: ["S36563"],
            19: ["S936"], 20: ["S3936"], 21: ["S35C"], 22: ["T6"], 23: ["T65"], 24: ["T653"], 25: ["T6656"],
            26: ["T66566"], 27: ["T663"], 28: ["S9335C"], 29: ["S39335C"], 30: ["S5935C"], 31: ["S539335C"],
            32: ["S5C39335C"], 33: ["S95C3"], 34: ["S395C3"], 35: ["SBIG"], 36: ["T9"]}
tsrc = open(LEAN + "HK/S3/TypeData.lean").read()
PLEN, TNAME = {}, {}
for k in range(1, 37):
    mm = re.search(r'def hk%02d : ClusterType where\s*name := "(.*?)".*?path := \[(.*?)\]' % k, tsrc, re.S)
    TNAME[k] = mm.group(1)
    PLEN[k] = len(mm.group(2).split(","))
T54, ISP, MTXT = {}, {}, {}
for k, names in KEY2SPEC.items():
    T54[k] = max(HS.u_coef("C", nm) for nm in names)
    for nm in names:
        assert HS.p_coef(nm) == PLEN[k], (k, nm)
    ps = {nm not in HS.NOT_P for nm in names}
    assert len(ps) == 1, (k, ps)
    ISP[k] = ps.pop()
    if ISP[k]:
        ms = {int(HS.m_coef("C", nm, 17)) for nm in names}
        assert len(ms) == 1, (k, ms)
        MTXT[k] = ms.pop()
    else:
        MTXT[k] = 0
T54[17] = F(22, 3)   # RD9 candidate (VARIANT17), as Brg15's t54max
b15 = open(LEAN + "Top/Brg15.lean").read()
m = re.search(r'def t54max \(k : ℕ\) : ℚ := \[(.*?)\]\.getD k 0', b15)
t54lean = [F(x.replace(" ", "")) for x in m.group(1).split(",")]
assert len(t54lean) == 37 and all(t54lean[k] == T54[k] for k in range(1, 37)), "t54max mismatch"
assert sum(ISP.values()) == 28, sum(ISP.values())
print("=P keys:", [k for k in range(1, 37) if ISP[k]])
print("not =P:", [k for k in range(1, 37) if not ISP[k]])
print("text M:", {k: MTXT[k] for k in range(1, 37) if ISP[k]})

# text M against Arith.lean's shape table (names normalised)
asrc = open(LEAN + "HK/S4/Arith.lean").read()
SHAPE = {}
for mm in re.finditer(r'\((\d+), \[[\d, ]*\]\),?\s*-- (\d+): (\(.*?\))\s', asrc):
    SHAPE[mm.group(3)] = int(mm.group(1))
assert len(SHAPE) == 30, len(SHAPE)
SUP = str.maketrans("³⁶⁵", "365")


def norm(s):
    return s.replace("^3", "\u00b3").replace(" ", "")


hit = 0
for k in range(1, 37):
    nm = norm(TNAME[k])
    if nm in SHAPE:
        hit += 1
        if ISP[k]:
            assert SHAPE[nm] == MTXT[k], (k, nm, SHAPE[nm], MTXT[k])
        else:
            print("   (not =P but in the shape table:", k, nm, SHAPE[nm], ")")
    elif ISP[k]:
        print("   =P key without a name match in Arith:", k, TNAME[k], "M =", MTXT[k])
print("Arith name matches:", hit)

# ---------------------------------------------------------------- 2. T-list at 12
msrc = open(LEAN + "HK/S4/MrowTList.lean").read()


def tlist(n):
    mm = re.search(r'def tlistRoutes%d : List \(ClusterType × List ℕ\) := \[(.*?)\]\n\n' % n, msrc, re.S)
    ents = [(int(t.group(1)), bool(t.group(2))) for t in re.finditer(r'\(hk(\d\d)(\.mirror)?, \[', mm.group(1))]
    return ents


ent12 = tlist(12)
idx12 = {e: i for i, e in enumerate(ent12)}
excl12 = []
for k, _ in ent12:
    if k not in excl12:
        excl12.append(k)
excl12.sort()
assert all((k, False) in idx12 and (k, True) in idx12 for k in excl12)
allowed12 = [k for k in range(1, 37) if k not in excl12]
print("T-list 12: entries", len(ent12), "excluded", len(excl12), "allowed", allowed12)
NAME2KEY = {"S3": 1, "S3_a": 1, "S3_b": 1, "S3_c": 1, "S35": 2, "S35_a": 2, "S35_b": 2, "S5": 3, "S353": 4,
            "S636": 5, "S6365": 6, "S36633": 7, "S3563": 8, "S636633": 9, "S63653": 10, "S36": 11, "S365": 12,
            "S9353": 13, "S393953": 14, "S39335": 15, "S53935": 16, "S3663663": 17, "S36563": 18, "S936": 19,
            "S3936": 20, "S35C": 21, "T6": 22, "T65": 23, "T653": 24, "T6656": 25, "T66566": 26, "T663": 27,
            "S9335C": 28, "S39335C": 29, "S5935C": 30, "S539335C": 31, "S5C39335C": 32, "S95C3": 33,
            "S395C3": 34, "SBIG": 35, "T9": 36}
v12 = SN.types_for(12)
print("smalln_cf at 12:", [(v["name"], v["p"], str(v["u"]), v["inP"]) for v in v12])
assert sorted({NAME2KEY[v["name"]] for v in v12}) == allowed12
for v in v12:
    k = NAME2KEY[v["name"]]
    assert v["p"] == PLEN[k] and v["inP"] == ISP[k], (v, k)
    assert F(v["u"]) <= T54[k], (v, k)
umax12 = {k: max(F(v["u"]) for v in v12 if NAME2KEY[v["name"]] == k) for k in allowed12}
assert all(umax12[k] == T54[k] for k in allowed12), (umax12, {k: T54[k] for k in allowed12})

# ---------------------------------------------------------------- 3. pairs at 12


def plist(path, name):
    src = open(path).read()
    mm = re.search(r'def %s : List \(ℕ × ℕ\) :=\s*\[(.*?)\]' % name, src, re.S)
    return [(int(a), int(b)) for a, b in re.findall(r'\((\d+),\s*(\d+)\)', mm.group(1))]


L3 = LEAN + "HK/S3/"
tdx = []
for i in range(1, 12):
    nm = "tdxFamChunk_%02d" % i
    hits = [f for f in glob.glob(L3 + "*.lean") if ("def %s " % nm) in open(f).read()]
    tdx += plist(hits[0], nm)
lgi = tdx + [(11, 11), (17, 18), (17, 19), (17, 20)]
assert len(lgi) == 406
pairs12 = sorted({(min(a, b), max(a, b)) for a in allowed12 for b in allowed12})
assert all(p in lgi for p in pairs12), [p for p in pairs12 if p not in lgi]
print("pairs at 12:", len(pairs12), "all in lgiFamPairs")

# ---------------------------------------------------------------- 4. certificates


def alpha(n):
    a = 1
    while a <= n:
        a *= 2
    return a


def comb(L, j):
    return sum((y * r[0](j) for (y, r) in L), F(0))


def dual_ok(vs, g, target, L):
    return all(y >= 0 for (y, _) in L) and all(g(j) <= comb(L, j) for j in vs) and \
        sum((y * r[1] for (y, r) in L), F(0)) <= target


def cert_ok(vs, g, target, y, rows):
    return len(y) == len(rows) and dual_ok(vs, g, target, list(zip(y, rows)))


def pform(j):
    return 1 if ISP[j] else 0


CERTS = {}
for n in (12, 20, 21, 22, 23, 24):
    vs = allowed12 if n == 12 else list(range(1, 37))
    g = (lambda j: T54[j] - F(1, 3) * PLEN[j])
    target = F(n) - 4 - F(1, 3) * n
    b = alpha(n) - n - 1
    cap = (lambda j: F(PLEN[j]), F(n))
    lo = (lambda j: F(pform(j)), F(1))
    hi = (lambda j: -F(pform(j)), -F(2))
    mrow = (lambda j: F(MTXT[j]), F(b))
    out = {}
    for leaf, rows in (("A", [cap, lo]), ("B", [cap, hi, mrow])):
        res = simplex([g(j) for j in vs], [[r[0](j) for j in vs] for r in rows], [r[1] for r in rows])
        assert res["status"] == "opt", (n, leaf, res["status"])
        y = [F(x) for x in res["y"]]
        ok = cert_ok(vs, g, target, y, rows)
        assert ok, (n, leaf, y)
        out[leaf] = (y, target - res["value"])
    CERTS[n] = (out, b)
    print("n=%d b=%d target %s | A y=%s slack %s | B y=%s slack %s" % (
        n, b, target, [str(x) for x in out["A"][0]], out["A"][1], [str(x) for x in out["B"][0]], out["B"][1]))


def q(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else "%d / %d" % (x.numerator, x.denominator)


isp_list = ", ".join("true" if (k and ISP[k]) else "false" for k in range(37))
m_list = ", ".join(str(MTXT[k]) if k else "0" for k in range(37))
print("keyIsPList := [%s]" % isp_list)
print("keyMList := [%s]" % m_list)

if not WRITE:
    sys.exit(0)

# ---------------------------------------------------------------- 5. tables of BrgSplit.lean, and emit
ssrc = open(LEAN + "Top/BrgSplit.lean").read()
assert ("def keyIsPList : List Bool := [%s]" % isp_list) in ssrc, "keyIsPList differs"
assert ("def keyMList : List ℕ := [%s]" % m_list) in ssrc, "keyMList differs"

rc = " | ".join(["rfl"] * len(excl12))
cases = []
for k in excl12:
    i0, i1 = idx12[(k, False)], idx12[(k, True)]
    cases.append("  · cases m\n"
                 "    · exact ⟨tlistRoutes12.get ⟨%d, by decide⟩, List.get_mem _ _, rfl⟩\n"
                 "    · exact ⟨tlistRoutes12.get ⟨%d, by decide⟩, List.get_mem _ _, rfl⟩" % (i0, i1))
(y12, b12) = CERTS[12]
yA = ", ".join(q(x) for x in y12["A"][0])
yB = ", ".join(q(x) for x in y12["B"][0])

head = '''/-
Erdős Problem 64 for cubic planar graphs: faces of length %s, an instance of the integer-program bridge with
the =P split (agent BRG2, 2026-12-02). Generated by `fullproof/lean/BRG2/scripts/gen_brg2.py`; do not edit by hand.
-/
module

public import Erdos64.Planar.Top.BrgSplit
'''

f12 = head % "12" + r'''
/-!
# Faces of length 12 (the size-12 part of `BoundMidLow`)

At `|f| = 12` the T-list (`tlist_exclude12`, PROVED: a route of value `4` gives a cycle of length `16`) removes
32 of the 36 keys, both orientations. The keys that remain are `1, 2, 3, 4` (the types `(3)`, `(3,5)`, `(5)`,
`(3,5,3)`); the keys `1, 2, 4` are `=P` (text `M` = `1, 3, 3`). The ten sorted pairs of these keys are all
row-only pairs of `lgiFamPairs` (PROVED for every length), so no pair input is needed, and `(27, 27)` cannot
occur (key `27` is excluded).

The integer program splits on the `=P` count (`brg_face_splitP`): leaf A (count at most `1`) has the dual
`(cap, count) = (%s)`; leaf B (count at least `2`) uses the M-row `∑ M x ≤ α(12) - 12 - 1 = 3` (named input `MRowAt`) and
has the dual `(cap, count, M) = (%s)`. Slack (COMPUTED): leaf A `%s`, leaf B `%s`.

* `excl12_route`, `excl12_absurd`, `keyOf_mem12`: the T-list at 12 (explicit index and `rfl`).
* `pairs12`, `pairs12_ok`, `uncov12`: the pairs at 12 (all proved).
* `cert12A_ok`, `cert12B_ok`, `alpha12_rhs`: the two certificates (`decide +kernel`) and the M-row rhs.
* `brg_face12`: `BoundMidLowAt H 12` from four named inputs at length 12: M-2 (`ChainPosAt`), M-3 (`VsAt`), the
  M-row (`MRowAt`) and Table 5.4 for the keys `1, 2, 3, 4` (`ChfTableAt`).
* `brg_face12_shared`: the same from the shared forms `CnsChainPos`, `CnsVsPiF` (at `n0 ≤ 12`) and `CnsChfTable`
  (at `n1 ≤ 12`, below `t54max` on the four keys).
-/

@[expose] public section

namespace Erdos64.Planar.Top.Brg

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The keys that the T-list allows at length 12. -/
def allowed12 : List ℕ := [%s]

/-- The keys that the T-list excludes at length 12 (route value `4`, `tlistRoutes12`). -/
def excl12 : List ℕ := [%s]

theorem keys12_cover : ∀ k < 37, 1 ≤ k → k ∈ allowed12 ∨ k ∈ excl12 := by
  decide +kernel

theorem allowed12_range : ∀ k ∈ allowed12, 1 ≤ k ∧ k ≤ 36 := by
  decide +kernel

/-- Every oriented type of an excluded key is a type of `tlistRoutes12`. -/
theorem excl12_route (k : ℕ) (hk : k ∈ excl12) (m : Bool) :
    ∃ p ∈ tlistRoutes12, Tree.tdxKeyT k m = p.1 := by
  simp only [excl12, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with %s
%s

/-- A cluster of an excluded key does not occur on a face of length 12 (`tlist_exclude12`). -/
theorem excl12_absurd (H : HK.HKData G) {f : H.ρ.Face} (hf : H.ρ.faceLen f = 12) (c : Cluster H f)
    (k : ℕ) (m : Bool) (hk : k ∈ excl12) (hT : c.T = Tree.tdxKeyT k m) : False := by
  obtain ⟨p, hp, hpe⟩ := excl12_route k hk m
  exact H.tlist_exclude12 c hf ⟨p, hp, hT.trans hpe⟩

/-- The key of every cluster on a face of length 12 is allowed. -/
theorem keyOf_mem12 (H : HK.HKData G) {f : H.ρ.Face} (hf : H.ρ.faceLen f = 12) (c : Cluster H f) :
    keyOf c ∈ allowed12 := by
  obtain ⟨h1, h36, m, hm⟩ := keyOf_spec c
  rcases keys12_cover (keyOf c) (by omega) h1 with ha | he
  · exact ha
  · exact (excl12_absurd H hf c (keyOf c) m he hm).elim

/-! ### Pairs at length 12 -/

/-- All sorted pairs of allowed keys at 12 (all row-only pairs of `lgiFamPairs`). -/
def pairs12 : List (ℕ × ℕ) := [%s]

theorem pairs12_complete : ∀ k ∈ allowed12, ∀ k' ∈ allowed12, Tree.cnsSort k k' ∈ pairs12 := by
  decide +kernel

theorem pairs12_lgi : ∀ p ∈ pairs12, p ∈ Tree.lgiFamPairs := by
  decide +kernel

theorem pairs12_ok (H : HK.HKData G) : ∀ p ∈ pairs12, TdxPairAt H 12 p.1 p.2 :=
  fun p hp => tdxPairAt_of_ok H (Tree.lgi_family_proved H 12 p (pairs12_lgi p hp)) le_rfl

/-- The uncovered pairs at 12: a pair of keys outside `pairs12` has an excluded key. -/
theorem uncov12 (H : HK.HKData G) {f : H.ρ.Face} (hf : H.ρ.faceLen f = 12) (R : Finset (Cluster H f)) :
    Tree.CnsUncovAbsent {p | p ∈ pairs12} R := by
  intro c _ c' _ _ _ k k' m m' hk1 hk36 hk1' hk36' hT hT' hk
  rcases keys12_cover k (by omega) hk1 with ha | he
  · rcases keys12_cover k' (by omega) hk1' with ha' | he'
    · exact hk (pairs12_complete k ha k' ha')
    · exact excl12_absurd H hf c' k' m' he' hT'
  · exact excl12_absurd H hf c k m he hT

/-! ### The certificates -/

/-- Leaf A (`=P` count at most `1`): rows `[cap, count]`. -/
def cert12A : Cert := .dual [%s]

/-- Leaf B (`=P` count at least `2`): rows `[cap, count, M]`. -/
def cert12B : Cert := .dual [%s]

theorem cert12A_ok : cert12A.ok allowed12 (fun j => t54max j - 1 / 3 * (Tree.tdxM j : ℚ))
    (((12 : ℕ) : ℚ) - 4 - 1 / 3 * ((12 : ℕ) : ℚ)) [capRow Tree.tdxM 12, loRow pForm 1] = true := by
  decide +kernel

theorem cert12B_ok : cert12B.ok allowed12 (fun j => t54max j - 1 / 3 * (Tree.tdxM j : ℚ))
    (((12 : ℕ) : ℚ) - 4 - 1 / 3 * ((12 : ℕ) : ℚ)) [capRow Tree.tdxM 12, hiRow pForm 1, mRowB %d] = true := by
  decide +kernel

/-- The right-hand side of the M-row at 12: `α(12) - 12 - 1 = 16 - 13 = 3`. -/
theorem alpha12_rhs : (HK.S4.alpha 12 : ℚ) - ((12 : ℕ) : ℚ) - 1 ≤ %d := by
  rw [HK.S4.alpha_eq_of_sandwich (x := 12) (k := 3) (by norm_num) (by norm_num)]
  norm_num

/-! ### Faces of length 12 -/

/-- **Faces of length 12** (the size-12 part of `BoundMidLow`), from four named inputs at length 12: M-2
(chain position), M-3 (at most `1/3` off the paths), the M-row ([HK] 4.5(1), `MRowAt`) and Table 5.4 for the
keys `1, 2, 3, 4`. No pair input: the ten pairs are proved. -/
theorem brg_face12 (H : HK.HKData G) (hCP : ChainPosAt H 12) (hV : VsAt H 12) (hM : MRowAt H 12)
    (hT : ChfTableAt H 12 allowed12 t54max) : BoundMidLowAt H 12 :=
  brg_face_splitP H 12 (by norm_num) {p | p ∈ pairs12} (pairs12_ok H) (fun _ hf R => uncov12 H hf R)
    allowed12 (fun _ hf c => keyOf_mem12 H hf c) hCP hV hM t54max hT %d alpha12_rhs cert12A cert12B
    cert12A_ok cert12B_ok

/-- **Faces of length 12 from the shared inputs**: `CnsChainPos` and `CnsVsPiF` at `n0 ≤ 12`, a per-key
table `CnsChfTable` at `n1 ≤ 12` that is at most `t54max` on the four allowed keys, and the M-row at 12. -/
theorem brg_face12_shared (H : HK.HKData G) (n0 n1 : ℕ) (h0 : n0 ≤ 12) (h1 : n1 ≤ 12)
    (hCP : CnsChainPos H n0) (hV : CnsVsPiF H n0) (hM : MRowAt H 12) (B : ℕ → ℚ) (hT : CnsChfTable H n1 B)
    (hB : ∀ k ∈ allowed12, B k ≤ t54max k) : BoundMidLowAt H 12 :=
  brg_face12 H (chainPosAt_of_cns H hCP h0) (vsAt_of_cns H hV h0) hM
    (chfTableAt_mono H (chfTableAt_of_cns H hT h1 allowed12 allowed12_range) hB)

end Erdos64.Planar.Top.Brg

end

''' % (", ".join(q(x) for x in y12["A"][0]), yB, y12["A"][1], y12["B"][1], ", ".join(map(str, allowed12)),
       ", ".join(map(str, excl12)), rc, "\n".join(cases),
       ", ".join("(%d, %d)" % p for p in pairs12), yA, yB, b12, b12, b12)
ax12 = ["keys12_cover", "allowed12_range", "excl12_route", "excl12_absurd", "keyOf_mem12", "pairs12_complete",
        "pairs12_lgi", "pairs12_ok", "uncov12", "cert12A_ok", "cert12B_ok", "alpha12_rhs", "brg_face12",
        "brg_face12_shared"]
f12 += "\n".join("#print axioms Erdos64.Planar.Top.Brg.%s" % t for t in ax12) + "\n"
open(LEAN + "Top/Brg12.lean", "w").write(f12)
print("wrote Brg12.lean:", f12.count("\n"), "lines")

# ---------------------------------------------------------------- Brg2024.lean
LOG2 = {20: 4, 21: 4, 22: 4, 23: 4, 24: 4}
parts = []
ax = []
for n in (20, 21, 22, 23, 24):
    (cs, b) = CERTS[n]
    yA = ", ".join(q(x) for x in cs["A"][0])
    yB = ", ".join(q(x) for x in cs["B"][0])
    parts.append(r'''
/-- Leaf A at %(n)d (`=P` count at most `1`), slack `%(sA)s`. -/
def cert%(n)dA : Cert := .dual [%(yA)s]

/-- Leaf B at %(n)d (`=P` count at least `2`, M-row rhs `%(b)d`), slack `%(sB)s`. -/
def cert%(n)dB : Cert := .dual [%(yB)s]

theorem cert%(n)dA_ok : cert%(n)dA.ok allKeys (fun j => t54max j - 1 / 3 * (Tree.tdxM j : ℚ))
    (((%(n)d : ℕ) : ℚ) - 4 - 1 / 3 * ((%(n)d : ℕ) : ℚ)) [capRow Tree.tdxM %(n)d, loRow pForm 1] = true := by
  decide +kernel

theorem cert%(n)dB_ok : cert%(n)dB.ok allKeys (fun j => t54max j - 1 / 3 * (Tree.tdxM j : ℚ))
    (((%(n)d : ℕ) : ℚ) - 4 - 1 / 3 * ((%(n)d : ℕ) : ℚ)) [capRow Tree.tdxM %(n)d, hiRow pForm 1, mRowB %(b)d] = true := by
  decide +kernel

/-- The right-hand side of the M-row at %(n)d: `α(%(n)d) - %(n)d - 1 = 32 - %(n1)d = %(b)d`. -/
theorem alpha%(n)d_rhs : (HK.S4.alpha %(n)d : ℚ) - ((%(n)d : ℕ) : ℚ) - 1 ≤ %(b)d := by
  rw [HK.S4.alpha_eq_of_sandwich (x := %(n)d) (k := %(lg)d) (by norm_num) (by norm_num)]
  norm_num

/-- **Faces of length %(n)d**, from the pairs at length %(n)d (all sorted pairs), M-2, M-3, the M-row and
Table 5.4 for all 36 keys. -/
theorem brg_face%(n)d (H : HK.HKData G) (hP : ∀ p ∈ Tree.cnsSetA, TdxPairAt H %(n)d p.1 p.2)
    (hCP : ChainPosAt H %(n)d) (hV : VsAt H %(n)d) (hM : MRowAt H %(n)d) (hT : ChfTableAt H %(n)d allKeys t54max) :
    BoundMidLowAt H %(n)d :=
  brg_face_splitP H %(n)d (by norm_num) Tree.cnsSetA hP (fun _ _ R => Tree.cns_uncov_A R) allKeys
    (fun _ _ c => keyOf_mem_allKeys c) hCP hV hM t54max hT %(b)d alpha%(n)d_rhs cert%(n)dA cert%(n)dB
    cert%(n)dA_ok cert%(n)dB_ok
''' % dict(n=n, yA=yA, yB=yB, b=b, sA=cs["A"][1], sB=cs["B"][1], n1=n + 1, lg=LOG2[n]))
    ax += ["cert%dA_ok" % n, "cert%dB_ok" % n, "alpha%d_rhs" % n, "brg_face%d" % n]

f2024 = head % "20 to 24" + r'''
/-!
# Faces of length 20 to 24 (the sizes 20..24 of `BoundMidLow`)

At these lengths no key is removed by a T-list, so the variables are all 36 keys (`allKeys`) and the pairs are
all sorted key pairs (`Tree.cnsSetA`). The integer program splits on the `=P` count (`brg_face_splitP`): leaf A
(count at most `1`) and leaf B (count at least `2`, M-row `∑ M x ≤ α(n) - n - 1 = 31 - n`, named input
`MRowAt`); each leaf has an LP dual (COMPUTED by `gen_brg2.py`, checked here by `decide +kernel`). No branch
and bound, no class split (Table 5.4 per key, key 17 at the RD9 candidate `22/3`).

* `brg_face20` .. `brg_face24`: `BoundMidLowAt H n` from the pairs at length `n` (`TdxPairAt` on `cnsSetA`),
  M-2, M-3, the M-row and Table 5.4 at `n`.
* `brg_face20to24`: the five sizes from the shared pair inputs (`pairsAll_at`): the open CTC pairs other
  than `(25, 25)` at `Lmin ≤ 20` (the form of the CTC family assembly), `(25, 25)` at `Lmin` (the statement of
  `ctc_pairZ_25_25`), `(27, 27)` at each length, and M-2, M-3, the M-row, Table 5.4 at each length.
* `brg_face20to24_shared`: the same with M-2, M-3 and Table 5.4 in the shared forms of `CnsLarge.lean`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.Brg

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
''' + "".join(parts) + r'''
/-- **Faces of length 20 to 24** (the sizes 20..24 of `BoundMidLow`) from the shared pair inputs and the
inputs at each length. -/
theorem brg_face20to24 (H : HK.HKData G) (Lmin : ℕ) (hL : Lmin ≤ 20)
    (hCtc : ∀ p ∈ Tree.ctcOpenPairs, p ≠ (25, 25) → Tree.TdxPairOK H Lmin p.1 p.2)
    (h2525 : Tree.TdxPairOK H Lmin 25 25)
    (h27 : ∀ n, 20 ≤ n → n ≤ 24 → TdxPairAt H n 27 27)
    (hCP : ∀ n, 20 ≤ n → n ≤ 24 → ChainPosAt H n) (hV : ∀ n, 20 ≤ n → n ≤ 24 → VsAt H n)
    (hM : ∀ n, 20 ≤ n → n ≤ 24 → MRowAt H n)
    (hT : ∀ n, 20 ≤ n → n ≤ 24 → ChfTableAt H n allKeys t54max) :
    ∀ n, 20 ≤ n → n ≤ 24 → BoundMidLowAt H n := by
  intro n h20 h24
  have hP := pairsAll_at H Lmin n (by omega) hCtc h2525 (h27 n h20 h24)
  have hCPn := hCP n h20 h24
  have hVn := hV n h20 h24
  have hMn := hM n h20 h24
  have hTn := hT n h20 h24
  obtain rfl | rfl | rfl | rfl | rfl : n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 := by omega
  · exact brg_face20 H hP hCPn hVn hMn hTn
  · exact brg_face21 H hP hCPn hVn hMn hTn
  · exact brg_face22 H hP hCPn hVn hMn hTn
  · exact brg_face23 H hP hCPn hVn hMn hTn
  · exact brg_face24 H hP hCPn hVn hMn hTn

theorem allKeys_range : ∀ k ∈ allKeys, 1 ≤ k ∧ k ≤ 36 := by
  decide +kernel

/-- **Faces of length 20 to 24 from the shared inputs** (the forms of `CnsLarge.lean`): the CTC pairs as in
`brg_face20to24`, `(27, 27)` at each length, `CnsChainPos` and `CnsVsPiF` at `n0 ≤ 20`, the M-row at each
length, and a per-key table `CnsChfTable` at `n1 ≤ 20` that is at most `t54max` on all 36 keys. -/
theorem brg_face20to24_shared (H : HK.HKData G) (Lmin n0 n1 : ℕ) (hL : Lmin ≤ 20) (h0 : n0 ≤ 20)
    (h1 : n1 ≤ 20) (hCtc : ∀ p ∈ Tree.ctcOpenPairs, p ≠ (25, 25) → Tree.TdxPairOK H Lmin p.1 p.2)
    (h2525 : Tree.TdxPairOK H Lmin 25 25) (h27 : ∀ n, 20 ≤ n → n ≤ 24 → TdxPairAt H n 27 27)
    (hCP : CnsChainPos H n0) (hV : CnsVsPiF H n0) (hM : ∀ n, 20 ≤ n → n ≤ 24 → MRowAt H n)
    (B : ℕ → ℚ) (hT : CnsChfTable H n1 B) (hB : ∀ k ∈ allKeys, B k ≤ t54max k) :
    ∀ n, 20 ≤ n → n ≤ 24 → BoundMidLowAt H n :=
  brg_face20to24 H Lmin hL hCtc h2525 h27
    (fun n h20 _ => chainPosAt_of_cns H hCP (by omega))
    (fun n h20 _ => vsAt_of_cns H hV (by omega)) hM
    (fun n h20 _ => chfTableAt_mono H (chfTableAt_of_cns H hT (by omega) allKeys allKeys_range) hB)

end Erdos64.Planar.Top.Brg

end

'''
ax += ["brg_face20to24", "allKeys_range", "brg_face20to24_shared"]
f2024 += "\n".join("#print axioms Erdos64.Planar.Top.Brg.%s" % t for t in ax) + "\n"
open(LEAN + "Top/Brg2024.lean", "w").write(f2024)
print("wrote Brg2024.lean:", f2024.count("\n"), "lines")
