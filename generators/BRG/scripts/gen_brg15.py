"""BRG: generate lean/Erdos64/Planar/Top/Brg15.lean and pre-check its certificate data (hypothesis H3).

Checks (exact Fractions):
  1. the keys excluded by tlistRoutes15 (parsed from MrowTList.lean, both orientations) and the allowed keys;
  2. smalln_cf.types_for(15) allows exactly the same keys (name -> key map below), with the same p and u;
  3. |P| of the allowed keys from TypeData.lean equals smalln_cf's p;
  4. an exact replica of Cert.ok (BrgLP.lean) on the emitted data returns True;
  5. the Table 5.4 per-key maxima of the emitted table equal hkip_spec (variant C) per key (documentation only;
     at 15 only the six allowed keys are used).
Usage: /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I gen_brg15.py [--write]
"""
import re
import sys
from fractions import Fraction as F

LEAN = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/"
IPDIR = "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/ip"
OUT = LEAN + "Top/Brg15.lean"
sys.path.insert(0, IPDIR)
import smalln_cf as SN  # noqa: E402
import hkip_spec as HS  # noqa: E402

# ---------------------------------------------------------------- 1. T-list at 15
src = open(LEAN + "HK/S4/MrowTList.lean").read()
m = re.search(r'def tlistRoutes15 : List \(ClusterType × List ℕ\) := \[(.*?)\]\n\n', src, re.S)
entries = [(int(t.group(1)), bool(t.group(2))) for t in re.finditer(r'\(hk(\d\d)(\.mirror)?, \[', m.group(1))]
assert len(entries) == 60, len(entries)
index = {e: i for i, e in enumerate(entries)}
excl = []
for k, mir in entries:
    if k not in excl:
        excl.append(k)
assert all((k, False) in index and (k, True) in index for k in excl)
allowed = [k for k in range(1, 37) if k not in excl]
print("excluded at 15:", len(excl), excl)
print("allowed at 15:", allowed)

# ---------------------------------------------------------------- 2. smalln_cf at 15
NAME2KEY = {"S3": 1, "S3_a": 1, "S3_b": 1, "S3_c": 1, "S35": 2, "S35_a": 2, "S35_b": 2, "S5": 3, "S353": 4,
            "S636": 5, "S6365": 6, "S36633": 7, "S3563": 8, "S636633": 9, "S63653": 10, "S36": 11, "S365": 12,
            "S9353": 13, "S393953": 14, "S39335": 15, "S53935": 16, "S3663663": 17, "S36563": 18, "S936": 19,
            "S3936": 20, "S35C": 21, "T6": 22, "T65": 23, "T653": 24, "T6656": 25, "T66566": 26, "T663": 27,
            "S9335C": 28, "S39335C": 29, "S5935C": 30, "S539335C": 31, "S5C39335C": 32, "S95C3": 33,
            "S395C3": 34, "SBIG": 35, "T9": 36}
vars15 = SN.types_for(15)
keys_sn = sorted({NAME2KEY[v["name"]] for v in vars15})
print("smalln_cf allowed at 15:", [(v["name"], NAME2KEY[v["name"]], v["p"], str(v["u"]), v["inP"]) for v in vars15])
assert keys_sn == allowed, (keys_sn, allowed)
assert not any(v["inP"] for v in vars15)
P_SN = {NAME2KEY[v["name"]]: v["p"] for v in vars15}
U_SN = {NAME2KEY[v["name"]]: F(v["u"]) for v in vars15}

# ---------------------------------------------------------------- 3. |P| from TypeData.lean
tsrc = open(LEAN + "HK/S3/TypeData.lean").read()
PLEN = {}
for k in range(1, 37):
    mm = re.search(r'def hk%02d : ClusterType where.*?path := \[(.*?)\]' % k, tsrc, re.S)
    PLEN[k] = len(mm.group(1).split(","))
for k in allowed:
    assert PLEN[k] == P_SN[k], (k, PLEN[k], P_SN[k])
print("|P| (TypeData) of allowed keys:", {k: PLEN[k] for k in allowed})

# ---------------------------------------------------------------- 5. Table 5.4 per key (max over classes)
KEY2SPEC = {1: ["S3a", "S3b", "S3c"], 2: ["S35a", "S35b"], 3: ["S5"], 4: ["S353"], 5: ["S636"], 6: ["S6365"],
            7: ["S36633"], 8: ["S3563"], 9: ["S636633"], 10: ["S63653"], 11: ["S36"], 12: ["S365"],
            13: ["S9353"], 14: ["S393953"], 15: ["S39335"], 16: ["S53935"], 17: ["S3663663"], 18: ["S36563"],
            19: ["S936"], 20: ["S3936"], 21: ["S35C"], 22: ["T6"], 23: ["T65"], 24: ["T653"], 25: ["T6656"],
            26: ["T66566"], 27: ["T663"], 28: ["S9335C"], 29: ["S39335C"], 30: ["S5935C"], 31: ["S539335C"],
            32: ["S5C39335C"], 33: ["S95C3"], 34: ["S395C3"], 35: ["SBIG"], 36: ["T9"]}
T54 = {}
for k, names in KEY2SPEC.items():
    T54[k] = max(HS.u_coef("C", nm) for nm in names)
    for nm in names:
        assert HS.p_coef(nm) == PLEN[k], (k, nm, HS.p_coef(nm), PLEN[k])
T54[17] = F(22, 3)   # RD9 addendum A4: VARIANT17 maximum over the sizes (open candidate); text value 20/3
for k in allowed:
    assert T54[k] == U_SN[k], (k, T54[k], U_SN[k])
print("Table 5.4 per-key maxima:", {k: str(v) for k, v in sorted(T54.items())})

# ---------------------------------------------------------------- 4. replica of Cert.ok
def comb(L, j):
    return sum((y * r[0](j) for (y, r) in L), F(0))


def comb_rhs(L):
    return sum((y * r[1] for (y, r) in L), F(0))


def dual_ok(vars_, g, target, L):
    return all(y >= 0 for (y, _) in L) and all(g(j) <= comb(L, j) for j in vars_) and comb_rhs(L) <= target


def cert_ok(vars_, g, target, cert, rows):
    if cert[0] == "dual":
        y = cert[1]
        return len(y) == len(rows) and dual_ok(vars_, g, target, list(zip(y, rows)))
    _, a, k, lo, hi = cert
    lo_row = (lambda j: F(a(j)), F(k))
    hi_row = (lambda j: -F(a(j)), -(F(k) + 1))
    return cert_ok(vars_, g, target, lo, rows + [lo_row]) and cert_ok(vars_, g, target, hi, rows + [hi_row])


n = 15
cap = (lambda j: F(PLEN[j]), F(n))
g = lambda j: T54[j] - F(1, 3) * PLEN[j]   # noqa: E731
target = F(n) - 4 - F(1, 3) * n
ok = cert_ok(allowed, g, target, ("dual", [F(1, 3)]), [cap])
print("target", target, "combined rhs", F(1, 3) * n, "Cert.ok replica:", ok)
for j in allowed:
    print("  key", j, "g =", g(j), "<= p/3 =", F(PLEN[j], 3), "slack", F(PLEN[j], 3) - g(j))
assert ok
# smalln_cf's own LP value at 15, leaf A, for comparison (objective in gain units, target 2n/3 - 4)
print("smalln_cf objective max (LP over cap only):", max(F(v["u"]) - F(v["p"], 3) for v in vars15) * 0 +
      max((F(v["u"]) - F(v["p"], 3)) / v["p"] for v in vars15) * n, "<= target", F(2 * n, 3) - 4)

# ---------------------------------------------------------------- the 19 open pairs (from H1)
pairs_all = sorted({(min(a, b), max(a, b)) for a in allowed for b in allowed})
proved = [(3, 3), (22, 22)]
pairs_open = [p for p in pairs_all if p not in proved]
assert len(pairs_open) == 19

# ---------------------------------------------------------------- emit Lean
def q(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else "%d / %d" % (x.numerator, x.denominator)


t54_list = ", ".join(q(T54[k]) if k else "0" for k in range(0, 37))
rcases_pat = " | ".join(["rfl"] * len(excl))
cases = []
for k in excl:
    i0, i1 = index[(k, False)], index[(k, True)]
    cases.append("  · cases m\n"
                 "    · exact ⟨tlistRoutes15.get ⟨%d, by decide⟩, List.get_mem _ _, rfl⟩\n"
                 "    · exact ⟨tlistRoutes15.get ⟨%d, by decide⟩, List.get_mem _ _, rfl⟩" % (i0, i1))
pairs_open_s = ", ".join("(%d, %d)" % p for p in pairs_open)

lean = r'''/-
Erdős Problem 64 for cubic planar graphs: faces of length 15, the pilot of the integer-program bridge
(agent BRG, 2026-12-01). Generated by `fullproof/lean/BRG/scripts/gen_brg15.py`; do not edit by hand.
-/
module

public import Erdos64.Planar.Top.BrgBridge
public import Erdos64.Planar.HK.S4.MrowTList
public import Erdos64.Planar.HK.S3.CtcFamily

/-!
# Faces of length 15 (the size-15 part of `BoundMidLow`)

At `|f| = 15` the T-list (`tlist_exclude15`, PROVED: a route of value `1` gives a cycle of length `16`)
removes 30 of the 36 keys, both orientations. The six keys that remain, `3, 22, 23, 25, 26, 36` (the types
`(5)`, `(6^3 6)`, `(6^3 6,5)`, the two `(6^6 5^6 6)` types and `(6^3 6)*`), are not `=P`, and Table 5.4
gives them at most `2/3` per path vertex. So the integer program needs only the capacity row: the dual
weight `1/3` on CAP gives `∑ (u - |P|/3) ≤ 15/3 = 5 ≤ 6 = 15 - 4 - 15/3` (`cert15_ok`, `decide +kernel`).
No count split, no M-row, no branch and bound.

* `excl15_route`: every oriented type of an excluded key is a type of `tlistRoutes15` (explicit index and
  `rfl`; `ClusterType` has no decidable equality).
* `pairs15Open`: the 19 sorted pairs of allowed keys that no proved family covers; `(3, 3)` is in
  `lgiFamPairs` and `(22, 22)` in `ctcFamPairs`. Every other key pair, `(27, 27)` included, is impossible
  at 15 by the T-list (`uncov15`).
* `t54max`: Table 5.4 per key (maximum over the classes; key 17 at the RD9 candidate `22/3`). Only the six
  allowed keys enter at 15.
* `brg_face15_of`: the size-15 instance of the bridge for any per-key table with a checked certificate.
* `brg_face15`: `BoundMidLowAt H 15` from four named inputs at length 15: the 19 pairs (`TdxPairAt`), M-2
  (`ChainPosAt`), M-3 (`VsAt`) and Table 5.4 for the six keys (`ChfTableAt`).
* `brg_face15_w`: the same with the weakest table input of this certificate, `chf c ≤ (11/15) |P(c)|` on the
  six keys (dual `2/5` on CAP); Table 5.4 is below it (`t54max_le_w15`).
* `brg_face15_shared`: the same from the shared forms (the CTC input on `ctcOpenPairs` at `Lmin ≤ 15`,
  `CnsChainPos`, `CnsVsPiF` at `n0 ≤ 15`, and a per-key table `CnsChfTable` at `n1 ≤ 15` below `t54max` on
  the six keys).
-/

@[expose] public section

namespace Erdos64.Planar.Top.Brg

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The keys that the T-list allows at length 15. -/
def allowed15 : List ℕ := [%(allowed)s]

/-- The keys that the T-list excludes at length 15 (route value `1`, `tlistRoutes15`). -/
def excl15 : List ℕ := [%(excl)s]

theorem keys15_cover : ∀ k < 37, 1 ≤ k → k ∈ allowed15 ∨ k ∈ excl15 := by
  decide +kernel

theorem allowed15_range : ∀ k ∈ allowed15, 1 ≤ k ∧ k ≤ 36 := by
  decide +kernel

/-- Every oriented type of an excluded key is a type of `tlistRoutes15`. -/
theorem excl15_route (k : ℕ) (hk : k ∈ excl15) (m : Bool) :
    ∃ p ∈ tlistRoutes15, Tree.tdxKeyT k m = p.1 := by
  simp only [excl15, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with %(rcases)s
%(cases)s

/-- A cluster of an excluded key does not occur on a face of length 15 (`tlist_exclude15`). -/
theorem excl15_absurd (H : HK.HKData G) {f : H.ρ.Face} (hf : H.ρ.faceLen f = 15) (c : Cluster H f)
    (k : ℕ) (m : Bool) (hk : k ∈ excl15) (hT : c.T = Tree.tdxKeyT k m) : False := by
  obtain ⟨p, hp, hpe⟩ := excl15_route k hk m
  exact H.tlist_exclude15 c hf ⟨p, hp, hT.trans hpe⟩

/-! ### Pairs at length 15 -/

/-- The sorted pairs of allowed keys at 15 that no proved family covers (all are contact pairs of
`ctcOpenPairs`). -/
def pairs15Open : List (ℕ × ℕ) := [%(pairs_open)s]

/-- All sorted pairs of allowed keys at 15. -/
def pairs15 : List (ℕ × ℕ) := (3, 3) :: (22, 22) :: pairs15Open

theorem pairs15_complete : ∀ k ∈ allowed15, ∀ k' ∈ allowed15, Tree.cnsSort k k' ∈ pairs15 := by
  decide +kernel

theorem pairs15Open_sub : ∀ p ∈ pairs15Open, p ∈ Tree.ctcOpenPairs := by
  decide +kernel

theorem pairs15_ok (H : HK.HKData G) (hP : ∀ p ∈ pairs15Open, TdxPairAt H 15 p.1 p.2) :
    ∀ p ∈ pairs15, TdxPairAt H 15 p.1 p.2 := by
  intro p hp
  simp only [pairs15, List.mem_cons] at hp
  rcases hp with rfl | rfl | hp
  · exact tdxPairAt_of_ok H (Tree.lgi_family_proved H 15 (3, 3) (by decide +kernel)) le_rfl
  · exact tdxPairAt_of_ok H (Tree.ctc_family_proved H 15 (22, 22) (by decide +kernel)) le_rfl
  · exact hP p hp

/-- The uncovered pairs at 15: a pair of keys outside `pairs15` has an excluded key. -/
theorem uncov15 (H : HK.HKData G) {f : H.ρ.Face} (hf : H.ρ.faceLen f = 15) (R : Finset (Cluster H f)) :
    Tree.CnsUncovAbsent {p | p ∈ pairs15} R := by
  intro c _ c' _ _ _ k k' m m' hk1 hk36 hk1' hk36' hT hT' hk
  rcases keys15_cover k (by omega) hk1 with ha | he
  · rcases keys15_cover k' (by omega) hk1' with ha' | he'
    · exact hk (pairs15_complete k ha k' ha')
    · exact excl15_absurd H hf c' k' m' he' hT'
  · exact excl15_absurd H hf c k m he hT

/-! ### Table 5.4 and the certificate -/

/-- Table 5.4 per key (index = key; maximum over the classes of keys 1 and 2; key 17 at the RD9
candidate `22/3`). At length 15 only the keys of `allowed15` enter: `1, 2, 8/3, 7/6, 2, 5/3`. -/
def t54max (k : ℕ) : ℚ := [%(t54)s].getD k 0

/-- The certificate at 15: the dual weight `1/3` on the capacity row. -/
def cert15 : Cert := .dual [1 / 3]

theorem cert15_ok : cert15.ok allowed15 (fun j => t54max j - 1 / 3 * (Tree.tdxM j : ℚ))
    (((15 : ℕ) : ℚ) - 4 - 1 / 3 * ((15 : ℕ) : ℚ)) [capRow Tree.tdxM 15] = true := by
  decide +kernel

/-! ### Faces of length 15 -/

/-- **The size-15 instance of the bridge**, for any per-key table `B` with a checked certificate `C` on
the capacity row: faces of length 15 end with charge at most `0`, given the 19 pairs of `pairs15Open`
([HK] 3.4(1)), M-2 (chain position), M-3 (at most `1/3` off the paths) and the table `B` for the six
allowed keys. -/
theorem brg_face15_of (H : HK.HKData G) (hP : ∀ p ∈ pairs15Open, TdxPairAt H 15 p.1 p.2)
    (hCP : ChainPosAt H 15) (hV : VsAt H 15) (B : ℕ → ℚ) (C : Cert)
    (hC : C.ok allowed15 (fun j => B j - 1 / 3 * (Tree.tdxM j : ℚ))
      (((15 : ℕ) : ℚ) - 4 - 1 / 3 * ((15 : ℕ) : ℚ)) [capRow Tree.tdxM 15] = true)
    (hT : ChfTableAt H 15 allowed15 B) : BoundMidLowAt H 15 := by
  intro d₀ hf
  obtain ⟨R, hR, hdisj, hcover, hvs⟩ := brg_family H 15 (by norm_num) hCP hV {p | p ∈ pairs15}
    (pairs15_ok H hP) d₀ hf (fun R _ => uncov15 H hf R)
  have hkey : ∀ c ∈ R, keyOf c ∈ allowed15 := by
    intro c _
    obtain ⟨h1, h36, m, hm⟩ := keyOf_spec c
    rcases keys15_cover (keyOf c) (by omega) h1 with ha | he
    · exact ha
    · exact (excl15_absurd H hf c (keyOf c) m he hm).elim
  have hu : ∀ c ∈ R, chf H c ≤ B (keyOf c) := by
    intro c hc
    obtain ⟨-, -, m, hm⟩ := keyOf_spec c
    exact hT d₀ hf c (hR c hc) (keyOf c) m (hkey c hc) hm
  exact brg_chStar_le_zero H d₀ 15 hf (by norm_num) R hdisj hcover hvs keyOf Tree.tdxM
    (fun c _ => pathLen_keyOf c) B hu allowed15 hkey [] (fun r hr => by simp at hr) C hC

/-- **Faces of length 15** (the size-15 part of `BoundMidLow`), from four named inputs at length 15:
the 19 pairs of `pairs15Open` ([HK] 3.4(1)), M-2 (chain position), M-3 (at most `1/3` off the paths) and
Table 5.4 for the six allowed keys. -/
theorem brg_face15 (H : HK.HKData G) (hP : ∀ p ∈ pairs15Open, TdxPairAt H 15 p.1 p.2)
    (hCP : ChainPosAt H 15) (hV : VsAt H 15) (hT : ChfTableAt H 15 allowed15 t54max) :
    BoundMidLowAt H 15 :=
  brg_face15_of H hP hCP hV t54max cert15 cert15_ok hT

/-! ### The weakest table input of this certificate -/

/-- A uniform bound of `11/15` per path vertex. -/
def t54w15 (k : ℕ) : ℚ := 11 / 15 * (Tree.tdxM k : ℚ)

/-- The certificate for `t54w15`: the dual weight `2/5` on the capacity row (tight: `2/5 · 15 = 6`). -/
def cert15w : Cert := .dual [2 / 5]

theorem cert15w_ok : cert15w.ok allowed15 (fun j => t54w15 j - 1 / 3 * (Tree.tdxM j : ℚ))
    (((15 : ℕ) : ℚ) - 4 - 1 / 3 * ((15 : ℕ) : ℚ)) [capRow Tree.tdxM 15] = true := by
  decide +kernel

/-- Table 5.4 is below `11/15` per path vertex on the six allowed keys. -/
theorem t54max_le_w15 : ∀ k ∈ allowed15, t54max k ≤ t54w15 k := by
  decide +kernel

/-- **Faces of length 15 with the weakest table input**: `chf c ≤ (11/15) |P(c)|` for the clusters of the
six allowed keys suffices (Table 5.4 gives it with room, `t54max_le_w15`). -/
theorem brg_face15_w (H : HK.HKData G) (hP : ∀ p ∈ pairs15Open, TdxPairAt H 15 p.1 p.2)
    (hCP : ChainPosAt H 15) (hV : VsAt H 15) (hT : ChfTableAt H 15 allowed15 t54w15) :
    BoundMidLowAt H 15 :=
  brg_face15_of H hP hCP hV t54w15 cert15w cert15w_ok hT

/-- **Faces of length 15 from the shared inputs**: the CTC input on `ctcOpenPairs` at `Lmin ≤ 15`,
`CnsChainPos` and `CnsVsPiF` at `n0 ≤ 15`, and a per-key table `CnsChfTable` at `n1 ≤ 15` that is at
most `t54max` on the six allowed keys. -/
theorem brg_face15_shared (H : HK.HKData G) (Lmin n0 n1 : ℕ) (hL : Lmin ≤ 15) (h0 : n0 ≤ 15)
    (h1 : n1 ≤ 15) (hCtc : ∀ p ∈ Tree.ctcOpenPairs, Tree.TdxPairOK H Lmin p.1 p.2)
    (hCP : CnsChainPos H n0) (hV : CnsVsPiF H n0) (B : ℕ → ℚ) (hT : CnsChfTable H n1 B)
    (hB : ∀ k ∈ allowed15, B k ≤ t54max k) : BoundMidLowAt H 15 :=
  brg_face15 H (fun p hp => tdxPairAt_of_ok H (hCtc p (pairs15Open_sub p hp)) hL)
    (chainPosAt_of_cns H hCP h0) (vsAt_of_cns H hV h0)
    (chfTableAt_mono H (chfTableAt_of_cns H hT h1 allowed15 allowed15_range) hB)

end Erdos64.Planar.Top.Brg

end

#print axioms Erdos64.Planar.Top.Brg.keys15_cover
#print axioms Erdos64.Planar.Top.Brg.excl15_route
#print axioms Erdos64.Planar.Top.Brg.excl15_absurd
#print axioms Erdos64.Planar.Top.Brg.pairs15_complete
#print axioms Erdos64.Planar.Top.Brg.pairs15Open_sub
#print axioms Erdos64.Planar.Top.Brg.pairs15_ok
#print axioms Erdos64.Planar.Top.Brg.uncov15
#print axioms Erdos64.Planar.Top.Brg.cert15_ok
#print axioms Erdos64.Planar.Top.Brg.brg_face15_of
#print axioms Erdos64.Planar.Top.Brg.brg_face15
#print axioms Erdos64.Planar.Top.Brg.cert15w_ok
#print axioms Erdos64.Planar.Top.Brg.t54max_le_w15
#print axioms Erdos64.Planar.Top.Brg.brg_face15_w
#print axioms Erdos64.Planar.Top.Brg.brg_face15_shared
''' % {"allowed": ", ".join(map(str, allowed)), "excl": ", ".join(map(str, excl)), "rcases": rcases_pat,
       "cases": "\n".join(cases), "pairs_open": pairs_open_s, "t54": t54_list}

if "--write" in sys.argv:
    open(OUT, "w").write(lean)
    print("wrote", OUT, len(lean.splitlines()), "lines")
else:
    print("dry run; Lean file has", len(lean.splitlines()), "lines")
