/-
Erdős Problem 64 for cubic planar graphs: the size-10 program for `Exc10` without the S3C row (agent R10F, 2026-12-03).
Pure arithmetic; no graph.
-/
module

public import Erdos64.Planar.Top.R10FIP10

/-!
# The size-10 program without the S3C row

As `R10FIP10.lean`, but the row `s3cR` (the injection count of `S3_c` clusters) is replaced by the consequence
`t ≥ 5 → x(S3_c) = 0` (`hK5`): five `3`-rows on a `10`-face sit on alternate edges, so a flank of length `10` of a
single `3`-face lies between two `3`-faces and closes a `16`-cycle (`R10FDisc16.lean`). The leaf B3 splits on
`t ≤ 4` / `t ≥ 5`. Eight leaves; certificates computed and re-checked by `fullproof/lean/R10F/scripts/r10f_cert10.py`
and run 21 of the R10F log.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F

open Finset Erdos64.Planar.Top.Brg

def t4loR : Row := natRow t310 4
def t5hiR : Row := negRow t310 5
def xs3cR : Row := natRow s3c10 0

def rowsA1' : List Row := [capR, cntLoR, p511R, p512R, item1R, t1R]
def rowsA2' : List Row := [capR, cntLoR, p511R, p512R, item1R, t2loR, t2hiR, s0R]
def rowsA3' : List Row := [capR, cntLoR, p511R, p512R, item1R, t3hiR, sR, x3R]
def rowsB1' : List Row := [capR, cntHiR, mrowR, item1R, t1R]
def rowsB2' : List Row := [capR, cntHiR, mrowR, item1R, t2loR, t2hiR, s0R]
def rowsB3a : List Row := [capR, cntHiR, mrowR, item1R, t3hiR, t4loR, sR, x3R]
def rowsB3b : List Row := [capR, cntHiR, mrowR, item1R, t5hiR, sR, x3R, xs3cR]

def certA1' : Cert := .dual [0, 1 / 3, 1 / 3, 0, 2 / 3, 2 / 3]
def certA2' : Cert := .split x5form 0 (.dual [0, 0, 0, 0, 2 / 3, 1, 0, 0, 1])
  (.dual [5 / 9, 46 / 9, 23 / 9, 23 / 9, 0, 0, 23 / 9, 0, 46 / 3])
def certA3' : Cert := .dual [5 / 9, 23 / 9, 0, 0, 23 / 9, 23 / 9, 23 / 9, 0]
def certB1' : Cert := .dual [5 / 9, 23 / 9, 0, 0, 23 / 9]
def certB2' : Cert := .dual [0, 7 / 9, 4 / 9, 1 / 3, 1, 0, 1 / 6]
def certB3a : Cert := .dual [0, 0, 1 / 3, 0, 0, 1 / 3, 1, 1 / 3]
def certB3b : Cert := .dual [0, 0, 8 / 15, 0, 0, 4 / 3, 1 / 3, 2 / 15]

theorem certA1'_ok : certA1'.ok vars10 g10 3 rowsA1' = true := by decide +kernel
theorem certA2'_ok : certA2'.ok vars10 g10 3 rowsA2' = true := by decide +kernel
theorem certA3'_ok : certA3'.ok vars10 g10 3 rowsA3' = true := by decide +kernel
theorem certB1'_ok : certB1'.ok vars10 g10 3 rowsB1' = true := by decide +kernel
theorem certB2'_ok : certB2'.ok vars10 g10 3 rowsB2' = true := by decide +kernel
theorem certB3a_ok : certB3a.ok vars10 g10 3 rowsB3a = true := by decide +kernel
theorem certB3b_ok : certB3b.ok vars10 g10 3 rowsB3b = true := by decide +kernel

section Abstract

variable {ι : Type*} (R : Finset ι) (v : ι → ℕ)

/-- **The size-10 program without the S3C row.** -/
theorem ip10_bound' (hv : ∀ c ∈ R, v c ∈ vars10)
    (hcap : capR.Holds R v) (hitem1 : item1R.Holds R v)
    (hA : ∑ c ∈ R, pf10 (v c) ≤ 1 → p511R.Holds R v ∧ p512R.Holds R v)
    (hB : 2 ≤ ∑ c ∈ R, pf10 (v c) → mrowR.Holds R v)
    (hK2 : 2 ≤ ∑ c ∈ R, t310 (v c) → ∑ c ∈ R, s6010 (v c) = 0)
    (hK3 : 3 ≤ ∑ c ∈ R, t310 (v c) → ∑ c ∈ R, s610 (v c) = 0 ∧ ∑ c ∈ R, x3n (v c) = 0)
    (hK5 : 5 ≤ ∑ c ∈ R, t310 (v c) → ∑ c ∈ R, s3c10 (v c) = 0) :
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
    · refine Cert.sound R v vars10 g10 3 hv certA1' rowsA1' certA1'_ok ?_
      intro r hr
      simp only [rowsA1', List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hcap, hlo, h511, h512, hitem1, ht1 h1]
    · by_cases h2 : ∑ c ∈ R, t310 (v c) ≤ 2
      · refine Cert.sound R v vars10 g10 3 hv certA2' rowsA2' certA2'_ok ?_
        intro r hr
        simp only [rowsA2', List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [hcap, hlo, h511, h512, hitem1, ht2lo h2, ht2hi (by omega), hs0 (by omega)]
      · refine Cert.sound R v vars10 g10 3 hv certA3' rowsA3' certA3'_ok ?_
        intro r hr
        simp only [rowsA3', List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [hcap, hlo, h511, h512, hitem1, ht3hi (by omega), hs (by omega), hx3 (by omega)]
  · have hP2 : 2 ≤ ∑ c ∈ R, pf10 (v c) := by omega
    have hhi : cntHiR.Holds R v := holds_neg_of_nat_le R v pf10 2 hP2
    have hM := hB hP2
    by_cases h1 : ∑ c ∈ R, t310 (v c) ≤ 1
    · refine Cert.sound R v vars10 g10 3 hv certB1' rowsB1' certB1'_ok ?_
      intro r hr
      simp only [rowsB1', List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      exacts [hcap, hhi, hM, hitem1, ht1 h1]
    · by_cases h2 : ∑ c ∈ R, t310 (v c) ≤ 2
      · refine Cert.sound R v vars10 g10 3 hv certB2' rowsB2' certB2'_ok ?_
        intro r hr
        simp only [rowsB2', List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [hcap, hhi, hM, hitem1, ht2lo h2, ht2hi (by omega), hs0 (by omega)]
      · by_cases h4 : ∑ c ∈ R, t310 (v c) ≤ 4
        · refine Cert.sound R v vars10 g10 3 hv certB3a rowsB3a certB3a_ok ?_
          intro r hr
          simp only [rowsB3a, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          exacts [hcap, hhi, hM, hitem1, ht3hi (by omega), holds_of_nat_le R v t310 4 h4, hs (by omega),
            hx3 (by omega)]
        · refine Cert.sound R v vars10 g10 3 hv certB3b rowsB3b certB3b_ok ?_
          intro r hr
          simp only [rowsB3b, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          exacts [hcap, hhi, hM, hitem1, holds_neg_of_nat_le R v t310 5 (by omega), hs (by omega), hx3 (by omega),
            holds_of_nat_le R v s3c10 0 (le_of_eq (hK5 (by omega)))]

end Abstract

end Erdos64.Planar.Top.R10F

end

#print axioms Erdos64.Planar.Top.R10F.certB3b_ok
#print axioms Erdos64.Planar.Top.R10F.ip10_bound'
