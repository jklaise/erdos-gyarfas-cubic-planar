"""Generate Top/T54M18IP.lean (Step 13, 2026-12-04): the size-18 integer program in Lean form (F-split, =F M-row (18)
with w = 6 in two branches, row R9c') with branch-and-bound certificates (`BrgLP.Cert`, most-fractional split, as
s34), and the key data of the =F M-row (`keyFN`, `keyMF`, `keySix`). Variables: keys 1..36 (key 1 = no 9-flank 7/5,
key 2 = S35b 7/3, key 8 = no 9-flank 4) and 37 = key 1 with a 9-flank (3/2), 38 = S35a (8/3), 39 = key 8 with a
9-flank (13/3). Values PROVED in Lean (T54M, every length >= 11). Usage: python3 -I gen_t18ip.py"""
import sys
from fractions import Fraction as F

sys.path.insert(0, "/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/ip")
from lp_exact import simplex  # noqa: E402

L = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/Top/"
TDXM = [0, 2, 3, 2, 4, 4, 5, 5, 5, 6, 6, 3, 4, 5, 6, 5, 6, 8, 6, 4, 5, 3, 3, 4, 5, 3, 4, 5, 4, 5, 5, 6, 6, 4, 5, 8, 3]
UW = [0, F(3, 2), F(17, 6), 1, F(10, 3), F(10, 3), 4, F(11, 3), F(9, 2), 5, F(35, 6), 2, F(8, 3), F(11, 3), F(29, 6),
      F(13, 3), F(17, 3), F(20, 3), F(13, 3), F(8, 3), F(23, 6), F(17, 6), 2, F(8, 3), F(9, 2), 2, 2, F(11, 3), F(19, 6),
      F(13, 3), F(23, 6), F(17, 3), F(17, 3), F(19, 6), F(13, 3), F(20, 3), 2]
IMPROVED = {1: F(7, 5), 2: F(7, 3), 4: F(8, 3), 8: F(4), 10: F(16, 3), 15: F(25, 6), 16: F(16, 3), 21: F(8, 3),
            25: F(7, 6), 31: F(11, 2), 36: F(5, 3), 37: F(3, 2), 38: F(8, 3), 39: F(13, 3)}
ISP = [False, True, True, False, True, True, True, True, True, True, True, False, False, True, True, True, True, True,
       True, True, True, True, False, False, True, False, False, True, True, True, True, True, True, True, True, True,
       False]
KEYM = [0, 1, 3, 0, 3, 4, 6, 6, 5, 8, 7, 0, 0, 8, 8, 7, 7, 10, 8, 7, 7, 4, 0, 0, 8, 0, 0, 9, 8, 8, 7, 8, 9, 8, 9, 14, 0]
NOTF = {3, 22, 23, 25, 26, 36}
SIX = {22, 23, 36}
KEYFN = [0] + [0 if k in NOTF else 1 for k in range(1, 37)]
KEYMF = [0] + [(KEYM[k] if ISP[k] else {11: 3, 12: 4}.get(k, 0)) if k not in NOTF else 0 for k in range(1, 37)]
KEYSIX = [0] + [1 if k in SIX else 0 for k in range(1, 37)]
BASE = {37: 1, 38: 2, 39: 8}
VARS = list(range(1, 40))


def key(j):
    return BASE.get(j, j)


PV = {j: TDXM[key(j)] for j in VARS}
U = {j: IMPROVED.get(j, F(UW[j]) if j <= 36 else None) for j in VARS}
FN = {j: KEYFN[key(j)] for j in VARS}
MF = {j: KEYMF[key(j)] for j in VARS}
SG = {j: KEYSIX[key(j)] for j in VARS}
R9 = {j: 1 if j in (37, 38, 39) else 0 for j in VARS}
G = {j: U[j] - F(PV[j], 3) for j in VARS}
N = 18
TARGET = F(2 * N, 3) - 4
assert TARGET == 8
ROWS = {
    "cap": ({j: F(PV[j]) for j in VARS}, F(N)),
    "f1": ({j: F(FN[j]) for j in VARS}, F(1)),
    "f2": ({j: F(-FN[j]) for j in VARS}, F(-2)),
    "mA": ({j: F(MF[j] + 6 * SG[j]) for j in VARS}, F(13)),
    "mB": ({j: F(MF[j]) for j in VARS}, F(1)),
    "r9": ({j: F(R9[j]) for j in VARS}, F(2)),
}


def lp(rows):
    A = [[r[0][j] for j in VARS] for r in rows]
    b = [r[1] for r in rows]
    return simplex([G[j] for j in VARS], A, b), b


def check(rows, y):
    assert len(y) == len(rows) and all(w >= 0 for w in y)
    for j in VARS:
        assert sum(w * r[0][j] for w, r in zip(y, rows)) >= G[j], j
    rhs = sum(w * r[1] for w, r in zip(y, rows))
    assert rhs <= TARGET, rhs


def solve(rows):
    r, b = lp(rows)
    if r["status"] != "opt":
        yf = list(r["y"])
        bf = sum(w * bb for w, bb in zip(yf, b))
        assert bf < 0
        Mc = max(max(G[j] / PV[j] for j in VARS), F(0))
        K = max((Mc * N - TARGET) / (-bf), F(0))
        y = [K * w for w in yf]
        y[0] += Mc
        check(rows, y)
        return ("dual", y)
    if r["value"] <= TARGET:
        y = list(r["y"])
        check(rows, y)
        return ("dual", y)
    x = r["x"]
    fr = [(abs(F(1, 2) - (x[i] - (x[i].numerator // x[i].denominator))), VARS[i]) for i in range(len(VARS))
          if x[i].denominator != 1]
    assert fr, "integral point above the target"
    j = min(fr)[1]
    xj = x[VARS.index(j)]
    k = xj.numerator // xj.denominator
    lo = ({jj: F(1 if jj == j else 0) for jj in VARS}, F(k))
    hi = ({jj: F(-1 if jj == j else 0) for jj in VARS}, F(-(k + 1)))
    return ("split", j, k, solve(rows + [lo]), solve(rows + [hi]))


def q(v):
    v = F(v)
    return "%d" % v.numerator if v.denominator == 1 else "%d / %d" % (v.numerator, v.denominator)


def lean(c, ind):
    if c[0] == "dual":
        return ".dual [" + ", ".join(q(w) for w in c[1]) + "]"
    _, j, k, lo, hi = c
    pad = " " * (ind + 2)
    return ".split (vx %d) %d\n%s(%s)\n%s(%s)" % (j, k, pad, lean(lo, ind + 2), pad, lean(hi, ind + 2))


def leaves(c):
    return 1 if c[0] == "dual" else leaves(c[3]) + leaves(c[4])


c1 = solve([ROWS[n] for n in ("cap", "f1", "r9")])
cA = solve([ROWS[n] for n in ("cap", "f2", "mA", "r9")])
cB = solve([ROWS[n] for n in ("cap", "f2", "mB", "r9")])
print("leaves F1 %d, F2A %d, F2B %d" % (leaves(c1), leaves(cA), leaves(cB)))


def lst(vals):
    return "[" + ", ".join(q(v) for v in vals) + "]"


text = '''/-
Erdős Problem 64 for cubic planar graphs: the size-18 integer program with the Table 5.4 values PROVED in Lean (agent
T54M, 2026-12-04). Generated by `fullproof/lean/T54M/scripts/gen_t18ip.py`. Pure arithmetic and type data; no graph.
-/
module

public import Erdos64.Planar.Top.T54M19IP

/-!
# The size-18 program

Variables `1..39`: the keys `1..36` (key `1`: no 9-face at an end, `7/5`; key `2`: the class `S35b`, `7/3`; key `8`:
no 9-face at an end, `4`), `37` (key 1 with a 9-face at an end, `3/2`), `38` (`S35a`, `8/3`), `39` (key 8 with a
9-face at an end, `13/3`). Per variable: path length `pv18` (= `tdxM`), value `u18` (PROVED, every length `≥ 11`),
the `=F` indicator `fn18`, the M value `mf18` of the =F row (18), the six-type indicator `sg18` (keys 22, 23, 36).
Rows: capacity `capR18` (`∑ pv x ≤ 18`); the split on the `=F` count (`f1R18`: at most 1; `f2R18`: at least 2); the
two branches of the =F M-row (18) with w = 6 (`mAR18`: `∑ (MF + 6 six) x ≤ 13` when the six-count is at most 2;
`mBR18`: `∑ MF x ≤ 13 - 12 = 1` when it is at least 2); the row R9c' `r9R18` (`x₃₇ + x₃₈ + x₃₉ ≤ 2`).
Target: `∑ (u - pv/3) x ≤ 18 - 4 - 18/3 = 8`. Certificates (COMPUTED, s34 model, most-fractional split): `cert18F1`
(%d leaf), `cert18FA` (%d leaves), `cert18FB` (%d leaf). `keyFN`, `keyMF`, `keySix` are the key data of the =F row (18)
(MROW2 1.4, CA's C variant: =F = all keys but 3, 22, 23, 25, 26, 36; MF = text M on =P keys, 3 on key 11, 4 on key 12).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open Finset Erdos64.Planar.Top.Brg HK.S3

/-- The =F indicator of a key. -/
def keyFN (k : ℕ) : ℕ := (%s : List ℕ).getD k 0

/-- The M value of a key in the =F row (18). -/
def keyMF (k : ℕ) : ℕ := (%s : List ℕ).getD k 0

/-- The six-type indicator of a key (keys 22, 23, 36). -/
def keySix (k : ℕ) : ℕ := (%s : List ℕ).getD k 0

def vars18 : List ℕ := List.range' 1 39

def pv18 (j : ℕ) : ℕ := (%s : List ℕ).getD j 0

def u18 (j : ℕ) : ℚ := (%s : List ℚ).getD j 0

def fn18 (j : ℕ) : ℕ := (%s : List ℕ).getD j 0

def mf18 (j : ℕ) : ℕ := (%s : List ℕ).getD j 0

def sg18 (j : ℕ) : ℕ := (%s : List ℕ).getD j 0

def g18 (j : ℕ) : ℚ := u18 j - (pv18 j : ℚ) / 3

def capR18 : Row := R10F.natRow pv18 18
def f1R18 : Row := R10F.natRow fn18 1
def f2R18 : Row := R10F.negRow fn18 2
def mAR18 : Row := R10F.natRow (fun j => mf18 j + 6 * sg18 j) 13
def mBR18 : Row := R10F.natRow mf18 1
def r9R18 : Row := R10F.natRow (fun j => if j = 37 ∨ j = 38 ∨ j = 39 then 1 else 0) 2

def cert18F1 : Cert :=
  %s

def cert18FA : Cert :=
  %s

def cert18FB : Cert :=
  %s

theorem cert18F1_ok : cert18F1.ok vars18 g18 8 [capR18, f1R18, r9R18] = true := by
  decide +kernel

theorem cert18FA_ok : cert18FA.ok vars18 g18 8 [capR18, f2R18, mAR18, r9R18] = true := by
  decide +kernel

theorem cert18FB_ok : cert18FB.ok vars18 g18 8 [capR18, f2R18, mBR18, r9R18] = true := by
  decide +kernel

theorem data18_keys : ∀ k ∈ allKeys, pv18 k = Tree.tdxM k ∧ fn18 k = keyFN k ∧ mf18 k = keyMF k ∧
    sg18 k = keySix k ∧ k ∈ vars18 := by
  decide +kernel

theorem data18_cls : pv18 37 = Tree.tdxM 1 ∧ fn18 37 = keyFN 1 ∧ mf18 37 = keyMF 1 ∧ sg18 37 = keySix 1 ∧
    37 ∈ vars18 ∧ pv18 38 = Tree.tdxM 2 ∧ fn18 38 = keyFN 2 ∧ mf18 38 = keyMF 2 ∧ sg18 38 = keySix 2 ∧
    38 ∈ vars18 ∧ pv18 39 = Tree.tdxM 8 ∧ fn18 39 = keyFN 8 ∧ mf18 39 = keyMF 8 ∧ sg18 39 = keySix 8 ∧
    39 ∈ vars18 := by
  decide +kernel

theorem alpha18_rhs : (HK.S4.alpha 18 : ℚ) - ((18 : ℕ) : ℚ) - 1 = 13 := by
  rw [HK.S4.alpha_eq_of_sandwich (x := 18) (k := 4) (by norm_num) (by norm_num)]
  norm_num

section Abstract

variable {ι : Type*} (R : Finset ι) (v : ι → ℕ)

/-- **The size-18 program.** -/
theorem ip18_bound (hv : ∀ c ∈ R, v c ∈ vars18) (hcap : capR18.Holds R v)
    (hM : 2 ≤ ∑ c ∈ R, fn18 (v c) → mAR18.Holds R v ∨ mBR18.Holds R v) (h9 : r9R18.Holds R v) :
    ∑ c ∈ R, g18 (v c) ≤ 8 := by
  by_cases h1 : ∑ c ∈ R, fn18 (v c) ≤ 1
  · refine Cert.sound R v vars18 g18 8 hv cert18F1 [capR18, f1R18, r9R18] cert18F1_ok ?_
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hcap
    · exact R10F.holds_of_nat_le R v fn18 1 h1
    · exact h9
  · have h2 : 2 ≤ ∑ c ∈ R, fn18 (v c) := by omega
    rcases hM h2 with hA | hB
    · refine Cert.sound R v vars18 g18 8 hv cert18FA [capR18, f2R18, mAR18, r9R18] cert18FA_ok ?_
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact hcap
      · exact R10F.holds_neg_of_nat_le R v fn18 2 h2
      · exact hA
      · exact h9
    · refine Cert.sound R v vars18 g18 8 hv cert18FB [capR18, f2R18, mBR18, r9R18] cert18FB_ok ?_
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact hcap
      · exact R10F.holds_neg_of_nat_le R v fn18 2 h2
      · exact hB
      · exact h9

end Abstract

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.cert18F1_ok
#print axioms Erdos64.Planar.Top.T54M.cert18FA_ok
#print axioms Erdos64.Planar.Top.T54M.cert18FB_ok
#print axioms Erdos64.Planar.Top.T54M.data18_keys
#print axioms Erdos64.Planar.Top.T54M.data18_cls
#print axioms Erdos64.Planar.Top.T54M.alpha18_rhs
#print axioms Erdos64.Planar.Top.T54M.ip18_bound
''' % (leaves(c1), leaves(cA), leaves(cB), lst(KEYFN), lst(KEYMF), lst(KEYSIX),
       lst([0] + [PV[j] for j in VARS]), lst([0] + [U[j] for j in VARS]), lst([0] + [FN[j] for j in VARS]),
       lst([0] + [MF[j] for j in VARS]), lst([0] + [SG[j] for j in VARS]),
       lean(c1, 2), lean(cA, 2), lean(cB, 2))
open(L + "T54M18IP.lean", "w").write(text)
print("lines", text.count("\n"))
