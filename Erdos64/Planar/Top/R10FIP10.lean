/-
Erdős Problem 64 for cubic planar graphs: the integer program of `Exc10` at faces of length 10 (agent R10F,
2026-12-03). Pure arithmetic; no graph.
-/
module

public import Erdos64.Planar.Top.BrgLP

/-!
# The size-10 integer program for `Exc10`

Variables: the keys `1, 2, 3, 4, 5, 8, 11, 12, 21, 26` that the T-list allows at length `10`, where key `1` stands
for a single `3`-face with a flank of length `10` (`S3_c`), and the index `37` for a single `3`-face with no flank of
length `10` (`S3_a`). Per variable `j`: path length `pv10 j`, charge bound `u10 j` (Table 5.4 at length 10), the
numbers of `3`-rows `t310 j`, of `6`-rows `s610 j` and of `6`-rows with no `3`-row next to them in the cluster
`s6010 j`, of `5`-rows `five10 j`, of path ends whose end row is not a `3`-face `n310 j`, the `=P` form `pf10 j` and
the text `M` value `m10 j` (both as `pForm`/`keyM` of `BrgSplit.lean` on the keys), and `s3c10 j` (`1` for `S3_c`).

The claim is `∑ (u - pv/3) ≤ 3`, i.e. a face of length `10` ends with `chStar ≤ 4 - 10 + 10/3 + 3 = 1/3`.

Rows: the capacity row; the `=P` split (branch A: count at most `1`, with the two `=F` pair rows `p511R`, `p512R`;
branch B: count at least `2` with the M-row `∑ M ≤ 5`); `item1R` (at most one `5`-row: star tree `10 + 5 + 5 = 20`);
`s3cR` (`#S3_c ≤ #non-3 ends + 2 #free vertices`: the 16-cycle of a `10`-face next to `f` between two `3`-faces);
the K336/K3335 split on the number `t` of `3`-rows (`t = 2`: no `6`-row without a `3`-row next to it; `t ≥ 3`: no
`6`-row and no `S5`). Seven LP leaves, certificates computed by `fullproof/lean/R10F/scripts/r10f_cert10.py`.

* `ip10_bound`: the claim from the rows, by the seven certificates.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F

open Finset Erdos64.Planar.Top.Brg

/-- The variables of the size-10 program. -/
def vars10 : List ℕ := [1, 2, 3, 4, 5, 8, 11, 12, 21, 26, 37]

/-- Path length. -/
def pv10 : ℕ → ℕ
  | 1 => 2 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 4 | 8 => 5 | 11 => 3 | 12 => 4 | 21 => 3 | 26 => 4 | 37 => 2
  | _ => 0

/-- Charge bound (Table 5.4 at length 10; `S3_c` `4/3`, `S3_a` `6/5`). -/
def u10 : ℕ → ℚ
  | 1 => 4 / 3 | 2 => 7 / 3 | 3 => 1 | 4 => 8 / 3 | 5 => 10 / 3 | 8 => 4 | 11 => 2 | 12 => 8 / 3 | 21 => 8 / 3
  | 26 => 2 | 37 => 6 / 5 | _ => 0

/-- Number of `3`-rows. -/
def t310 : ℕ → ℕ
  | 1 => 1 | 2 => 1 | 3 => 0 | 4 => 2 | 5 => 1 | 8 => 2 | 11 => 1 | 12 => 1 | 21 => 1 | 26 => 0 | 37 => 1
  | _ => 0

/-- Number of `6`-rows with no `3`-row next to them in the cluster. -/
def s6010 : ℕ → ℕ
  | 26 => 2
  | _ => 0

/-- Number of `6`-rows. -/
def s610 : ℕ → ℕ
  | 5 => 2 | 8 => 1 | 11 => 1 | 12 => 1 | 26 => 2
  | _ => 0

/-- Number of `5`-rows. -/
def five10 : ℕ → ℕ
  | 2 => 1 | 3 => 1 | 4 => 1 | 8 => 1 | 12 => 1 | 21 => 1 | 26 => 1
  | _ => 0

/-- Number of path ends whose end row is not a `3`-face. -/
def n310 : ℕ → ℕ
  | 2 => 1 | 3 => 2 | 5 => 2 | 11 => 1 | 12 => 1 | 21 => 1 | 26 => 2
  | _ => 0

/-- The `=P` form (`pForm` of the key). -/
def pf10 : ℕ → ℕ
  | 1 => 1 | 2 => 1 | 4 => 1 | 5 => 1 | 8 => 1 | 21 => 1 | 37 => 1
  | _ => 0

/-- The text `M` value (`keyM` of the key). -/
def m10 : ℕ → ℕ
  | 1 => 1 | 2 => 3 | 4 => 3 | 5 => 4 | 8 => 5 | 21 => 4 | 37 => 1
  | _ => 0

/-- `1` for `S3_c` (key `1` with a flank of length `10`). -/
def s3c10 : ℕ → ℕ
  | 1 => 1
  | _ => 0

/-- The indicator of the key `3` (`S5`). -/
def x3n : ℕ → ℕ
  | 3 => 1
  | _ => 0

/-- The objective `u - pv/3`. -/
def g10 (j : ℕ) : ℚ := u10 j - (pv10 j : ℚ) / 3

/-! ### Rows -/

/-- A row with natural coefficients and right-hand side. -/
def natRow (a : ℕ → ℕ) (b : ℕ) : Row := ⟨fun j => (a j : ℚ), (b : ℚ)⟩

/-- The negated row `-∑ a ≤ -b` (that is, `∑ a ≥ b`). -/
def negRow (a : ℕ → ℕ) (b : ℕ) : Row := ⟨fun j => -(a j : ℚ), -(b : ℚ)⟩

def capR : Row := natRow pv10 10
def cntLoR : Row := natRow pf10 1
def cntHiR : Row := negRow pf10 2
def mrowR : Row := natRow m10 5
def item1R : Row := natRow five10 1
def s3cR : Row := ⟨fun j => (s3c10 j : ℚ) - (n310 j : ℚ) + 2 * (pv10 j : ℚ), 20⟩
def p511R : Row := ⟨fun j => (if j = 11 then 1 else 0) + 3 * (if j = 5 then 1 else 0), 3⟩
def p512R : Row := ⟨fun j => (if j = 12 then 1 else 0) + 2 * (if j = 5 then 1 else 0), 2⟩
def t1R : Row := natRow t310 1
def t2loR : Row := natRow t310 2
def t2hiR : Row := negRow t310 2
def s0R : Row := natRow s6010 0
def t3hiR : Row := negRow t310 3
def sR : Row := natRow s610 0
def x3R : Row := natRow x3n 0

/-- The integer form of the split on the number of `S636` (key `5`). -/
def x5form (j : ℕ) : ℤ := if j = 5 then 1 else 0

/-! ### The seven certificates -/

def rowsA1 : List Row := [capR, cntLoR, p511R, p512R, item1R, s3cR, t1R]
def rowsA2 : List Row := [capR, cntLoR, p511R, p512R, item1R, s3cR, t2loR, t2hiR, s0R]
def rowsA3 : List Row := [capR, cntLoR, p511R, p512R, item1R, s3cR, t3hiR, sR, x3R]
def rowsB1 : List Row := [capR, cntHiR, mrowR, item1R, s3cR, t1R]
def rowsB2 : List Row := [capR, cntHiR, mrowR, item1R, s3cR, t2loR, t2hiR, s0R]
def rowsB3 : List Row := [capR, cntHiR, mrowR, item1R, s3cR, t3hiR, sR, x3R]

def certA1 : Cert := .dual [0, 1 / 3, 1 / 3, 0, 2 / 3, 0, 2 / 3]
def certA2 : Cert := .split x5form 0 (.dual [0, 0, 0, 0, 2 / 3, 0, 1, 0, 0, 1])
  (.dual [5 / 9, 46 / 9, 23 / 9, 23 / 9, 0, 0, 0, 23 / 9, 0, 46 / 3])
def certA3 : Cert := .dual [5 / 9, 23 / 9, 0, 0, 23 / 9, 0, 23 / 9, 23 / 9, 0]
def certB1 : Cert := .dual [5 / 9, 23 / 9, 0, 0, 0, 23 / 9]
def certB2 : Cert := .dual [0, 7 / 9, 4 / 9, 1 / 3, 0, 1, 0, 1 / 6]
def certB3 : Cert := .dual [0, 0, 1 / 3, 0, 1 / 15, 0, 13 / 15, 1 / 5]

theorem certA1_ok : certA1.ok vars10 g10 3 rowsA1 = true := by decide +kernel
theorem certA2_ok : certA2.ok vars10 g10 3 rowsA2 = true := by decide +kernel
theorem certA3_ok : certA3.ok vars10 g10 3 rowsA3 = true := by decide +kernel
theorem certB1_ok : certB1.ok vars10 g10 3 rowsB1 = true := by decide +kernel
theorem certB2_ok : certB2.ok vars10 g10 3 rowsB2 = true := by decide +kernel
theorem certB3_ok : certB3.ok vars10 g10 3 rowsB3 = true := by decide +kernel

/-! ### The program -/

section Abstract

variable {ι : Type*} (R : Finset ι) (v : ι → ℕ)

theorem holds_of_nat_le (a : ℕ → ℕ) (b : ℕ) (h : ∑ c ∈ R, a (v c) ≤ b) :
    (natRow a b).Holds R v := by
  show ∑ c ∈ R, ((a (v c) : ℕ) : ℚ) ≤ (b : ℚ)
  exact_mod_cast h

theorem holds_neg_of_nat_le (a : ℕ → ℕ) (b : ℕ) (h : b ≤ ∑ c ∈ R, a (v c)) :
    (negRow a b).Holds R v := by
  show ∑ c ∈ R, -((a (v c) : ℕ) : ℚ) ≤ -(b : ℚ)
  rw [Finset.sum_neg_distrib]
  have hq : (b : ℚ) ≤ ((∑ c ∈ R, a (v c) : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at hq
  linarith

/-- **The size-10 program.** Given the capacity row, `item1R`, `s3cR`, the branch rows (A: the two `=F` pair rows;
B: the M-row) and the K336/K3335 consequences on the number `t` of `3`-rows, the objective is at most `3`. -/
theorem ip10_bound (hv : ∀ c ∈ R, v c ∈ vars10)
    (hcap : capR.Holds R v) (hitem1 : item1R.Holds R v) (hs3c : s3cR.Holds R v)
    (hA : ∑ c ∈ R, pf10 (v c) ≤ 1 → p511R.Holds R v ∧ p512R.Holds R v)
    (hB : 2 ≤ ∑ c ∈ R, pf10 (v c) → mrowR.Holds R v)
    (hK2 : 2 ≤ ∑ c ∈ R, t310 (v c) → ∑ c ∈ R, s6010 (v c) = 0)
    (hK3 : 3 ≤ ∑ c ∈ R, t310 (v c) → ∑ c ∈ R, s610 (v c) = 0 ∧ ∑ c ∈ R, x3n (v c) = 0) :
    ∑ c ∈ R, g10 (v c) ≤ 3 := by
  have ht1 : ∑ c ∈ R, t310 (v c) ≤ 1 → t1R.Holds R v := fun h => holds_of_nat_le R v t310 1 h
  have ht2lo : ∑ c ∈ R, t310 (v c) ≤ 2 → t2loR.Holds R v := fun h => holds_of_nat_le R v t310 2 h
  have ht2hi : 2 ≤ ∑ c ∈ R, t310 (v c) → t2hiR.Holds R v := fun h => holds_neg_of_nat_le R v t310 2 h
  have ht3hi : 3 ≤ ∑ c ∈ R, t310 (v c) → t3hiR.Holds R v := fun h => holds_neg_of_nat_le R v t310 3 h
  have hs0 : 2 ≤ ∑ c ∈ R, t310 (v c) → s0R.Holds R v :=
    fun h => holds_of_nat_le R v s6010 0 (le_of_eq (hK2 h))
  have hs : 3 ≤ ∑ c ∈ R, t310 (v c) → sR.Holds R v :=
    fun h => holds_of_nat_le R v s610 0 (le_of_eq (hK3 h).1)
  have hx3 : 3 ≤ ∑ c ∈ R, t310 (v c) → x3R.Holds R v :=
    fun h => holds_of_nat_le R v x3n 0 (le_of_eq (hK3 h).2)
  by_cases hP : ∑ c ∈ R, pf10 (v c) ≤ 1
  · have hlo : cntLoR.Holds R v := holds_of_nat_le R v pf10 1 hP
    obtain ⟨h511, h512⟩ := hA hP
    by_cases h1 : ∑ c ∈ R, t310 (v c) ≤ 1
    · refine Cert.sound R v vars10 g10 3 hv certA1 rowsA1 certA1_ok ?_
      intro r hr
      simp only [rowsA1, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hcap, hlo, h511, h512, hitem1, hs3c, ht1 h1]
    · by_cases h2 : ∑ c ∈ R, t310 (v c) ≤ 2
      · refine Cert.sound R v vars10 g10 3 hv certA2 rowsA2 certA2_ok ?_
        intro r hr
        simp only [rowsA2, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [hcap, hlo, h511, h512, hitem1, hs3c, ht2lo h2, ht2hi (by omega), hs0 (by omega)]
      · refine Cert.sound R v vars10 g10 3 hv certA3 rowsA3 certA3_ok ?_
        intro r hr
        simp only [rowsA3, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [hcap, hlo, h511, h512, hitem1, hs3c, ht3hi (by omega), hs (by omega), hx3 (by omega)]
  · have hP2 : 2 ≤ ∑ c ∈ R, pf10 (v c) := by omega
    have hhi : cntHiR.Holds R v := holds_neg_of_nat_le R v pf10 2 hP2
    have hM := hB hP2
    by_cases h1 : ∑ c ∈ R, t310 (v c) ≤ 1
    · refine Cert.sound R v vars10 g10 3 hv certB1 rowsB1 certB1_ok ?_
      intro r hr
      simp only [rowsB1, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hcap, hhi, hM, hitem1, hs3c, ht1 h1]
    · by_cases h2 : ∑ c ∈ R, t310 (v c) ≤ 2
      · refine Cert.sound R v vars10 g10 3 hv certB2 rowsB2 certB2_ok ?_
        intro r hr
        simp only [rowsB2, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [hcap, hhi, hM, hitem1, hs3c, ht2lo h2, ht2hi (by omega), hs0 (by omega)]
      · refine Cert.sound R v vars10 g10 3 hv certB3 rowsB3 certB3_ok ?_
        intro r hr
        simp only [rowsB3, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [hcap, hhi, hM, hitem1, hs3c, ht3hi (by omega), hs (by omega), hx3 (by omega)]

end Abstract

end Erdos64.Planar.Top.R10F

end

#print axioms Erdos64.Planar.Top.R10F.certA2_ok
#print axioms Erdos64.Planar.Top.R10F.ip10_bound
