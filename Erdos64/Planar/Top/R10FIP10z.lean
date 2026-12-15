/-
Erdős Problem 64 for cubic planar graphs: the size-10 program at the zero threshold (agent R10F, 2026-12-04). Pure
arithmetic; no graph.
-/
module

public import Erdos64.Planar.Top.R10FIP10b

/-!
# The size-10 program at the zero threshold

As `R10FIP10b.lean`, with one more row `x35R` (`x(S5) + x(S636) ≤ 1`; on a `10`-face an S5 and an S636 do not
both occur, `R10FKill35.lean`, and each occurs at most once) and the target `8/3` in place of `3`: a face of length
`10` then ends with `chStar ≤ 4 - 10 + 10/3 + 8/3 = 0`. Seven leaves (the leaves of `R10FIP10b.lean` with `x35R`
last); the leaves A2 and B3a are branch-and-bound trees (`Cert.split (vform j) k`). Certificates computed and
re-checked by `fullproof/lean/R10F/scripts/r10f_cert10z.py` (runs 44, 44b of the R10F log).

* `ip10z_bound`: the claim `∑ g ≤ 8/3` from the rows.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F

open Finset Erdos64.Planar.Top.Brg

/-- The indicator of the keys `3` (S5) and `5` (S636). -/
def x35n : ℕ → ℕ
  | 3 => 1 | 5 => 1
  | _ => 0

/-- At most one S5 or S636. -/
def x35R : Row := natRow x35n 1

/-- The integer form of a single variable (for branch-and-bound splits). -/
def vform (j : ℕ) (i : ℕ) : ℤ := if i = j then 1 else 0

def rowsZA1 : List Row := [capR, cntLoR, p511R, p512R, item1R, t1R, x35R]
def rowsZA2 : List Row := [capR, cntLoR, p511R, p512R, item1R, t2loR, t2hiR, s0R, x35R]
def rowsZA3 : List Row := [capR, cntLoR, p511R, p512R, item1R, t3hiR, sR, x3R, x35R]
def rowsZB1 : List Row := [capR, cntHiR, mrowR, item1R, t1R, x35R]
def rowsZB2 : List Row := [capR, cntHiR, mrowR, item1R, t2loR, t2hiR, s0R, x35R]
def rowsZB3a : List Row := [capR, cntHiR, mrowR, item1R, t3hiR, t4loR, sR, x3R, x35R]
def rowsZB3b : List Row := [capR, cntHiR, mrowR, item1R, t5hiR, sR, x3R, xs3cR, x35R]

def certZA1 : Cert := .dual [0, 0, 0, 0, 2 / 3, 1, 1]
def certZA2 : Cert := .split (vform 3) 0
  (.split (vform 5) 0 (.dual [0, 0, 0, 0, 2 / 3, 1, 0, 0, 0, 0, 1])
    (.dual [5 / 9, 52 / 9, 26 / 9, 26 / 9, 0, 0, 26 / 9, 0, 0, 0, 52 / 3]))
  (.dual [0, 0, 0, 0, 2 / 3, 1, 0, 0, 1, 4 / 3])
def certZA3 : Cert := .dual [5 / 9, 26 / 9, 0, 0, 26 / 9, 26 / 9, 26 / 9, 0, 0]
def certZB1 : Cert := .dual [5 / 9, 26 / 9, 0, 0, 26 / 9, 0]
def certZB2 : Cert := .dual [0, 1, 1 / 3, 0, 4 / 3, 0, 1 / 3, 1 / 3]
def certZB3a : Cert := .split (vform 1) 3
  (.split (vform 2) 0
    (.split (vform 21) 0 (.dual [0, 0, 0, 0, 0, 2 / 3, 1, 1 / 3, 0, 0, 2 / 3, 1])
      (.dual [5 / 9, 0, 26 / 9, 0, 26 / 9, 0, 26 / 9, 0, 0, 0, 0, 26 / 3]))
    (.dual [0, 0, 2 / 3, 0, 0, 0, 4 / 3, 1 / 3, 0, 0, 2 / 3]))
  (.dual [0, 0, 0, 0, 0, 5 / 3, 1 / 3, 1 / 3, 0, 1])
def certZB3b : Cert := .dual [0, 0, 8 / 15, 0, 0, 4 / 3, 1 / 3, 2 / 15, 0]

theorem certZA1_ok : certZA1.ok vars10 g10 (8 / 3) rowsZA1 = true := by decide +kernel
theorem certZA2_ok : certZA2.ok vars10 g10 (8 / 3) rowsZA2 = true := by decide +kernel
theorem certZA3_ok : certZA3.ok vars10 g10 (8 / 3) rowsZA3 = true := by decide +kernel
theorem certZB1_ok : certZB1.ok vars10 g10 (8 / 3) rowsZB1 = true := by decide +kernel
theorem certZB2_ok : certZB2.ok vars10 g10 (8 / 3) rowsZB2 = true := by decide +kernel
theorem certZB3a_ok : certZB3a.ok vars10 g10 (8 / 3) rowsZB3a = true := by decide +kernel
theorem certZB3b_ok : certZB3b.ok vars10 g10 (8 / 3) rowsZB3b = true := by decide +kernel

section Abstract

variable {ι : Type*} (R : Finset ι) (v : ι → ℕ)

/-- **The size-10 program at the zero threshold.** -/
theorem ip10z_bound (hv : ∀ c ∈ R, v c ∈ vars10)
    (hcap : capR.Holds R v) (hitem1 : item1R.Holds R v) (hx35 : x35R.Holds R v)
    (hA : ∑ c ∈ R, pf10 (v c) ≤ 1 → p511R.Holds R v ∧ p512R.Holds R v)
    (hB : 2 ≤ ∑ c ∈ R, pf10 (v c) → mrowR.Holds R v)
    (hK2 : 2 ≤ ∑ c ∈ R, t310 (v c) → ∑ c ∈ R, s6010 (v c) = 0)
    (hK3 : 3 ≤ ∑ c ∈ R, t310 (v c) → ∑ c ∈ R, s610 (v c) = 0 ∧ ∑ c ∈ R, x3n (v c) = 0)
    (hK5 : 5 ≤ ∑ c ∈ R, t310 (v c) → ∑ c ∈ R, s3c10 (v c) = 0) :
    ∑ c ∈ R, g10 (v c) ≤ 8 / 3 := by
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
    · refine Cert.sound R v vars10 g10 (8 / 3) hv certZA1 rowsZA1 certZA1_ok ?_
      intro r hr
      simp only [rowsZA1, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hcap, hlo, h511, h512, hitem1, ht1 h1, hx35]
    · by_cases h2 : ∑ c ∈ R, t310 (v c) ≤ 2
      · refine Cert.sound R v vars10 g10 (8 / 3) hv certZA2 rowsZA2 certZA2_ok ?_
        intro r hr
        simp only [rowsZA2, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [hcap, hlo, h511, h512, hitem1, ht2lo h2, ht2hi (by omega), hs0 (by omega), hx35]
      · refine Cert.sound R v vars10 g10 (8 / 3) hv certZA3 rowsZA3 certZA3_ok ?_
        intro r hr
        simp only [rowsZA3, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [hcap, hlo, h511, h512, hitem1, ht3hi (by omega), hs (by omega), hx3 (by omega), hx35]
  · have hP2 : 2 ≤ ∑ c ∈ R, pf10 (v c) := by omega
    have hhi : cntHiR.Holds R v := holds_neg_of_nat_le R v pf10 2 hP2
    have hM := hB hP2
    by_cases h1 : ∑ c ∈ R, t310 (v c) ≤ 1
    · refine Cert.sound R v vars10 g10 (8 / 3) hv certZB1 rowsZB1 certZB1_ok ?_
      intro r hr
      simp only [rowsZB1, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hcap, hhi, hM, hitem1, ht1 h1, hx35]
    · by_cases h2 : ∑ c ∈ R, t310 (v c) ≤ 2
      · refine Cert.sound R v vars10 g10 (8 / 3) hv certZB2 rowsZB2 certZB2_ok ?_
        intro r hr
        simp only [rowsZB2, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [hcap, hhi, hM, hitem1, ht2lo h2, ht2hi (by omega), hs0 (by omega), hx35]
      · by_cases h4 : ∑ c ∈ R, t310 (v c) ≤ 4
        · refine Cert.sound R v vars10 g10 (8 / 3) hv certZB3a rowsZB3a certZB3a_ok ?_
          intro r hr
          simp only [rowsZB3a, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          exacts [hcap, hhi, hM, hitem1, ht3hi (by omega), holds_of_nat_le R v t310 4 h4, hs (by omega),
            hx3 (by omega), hx35]
        · refine Cert.sound R v vars10 g10 (8 / 3) hv certZB3b rowsZB3b certZB3b_ok ?_
          intro r hr
          simp only [rowsZB3b, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          exacts [hcap, hhi, hM, hitem1, holds_neg_of_nat_le R v t310 5 (by omega), hs (by omega), hx3 (by omega),
            holds_of_nat_le R v s3c10 0 (le_of_eq (hK5 (by omega))), hx35]

end Abstract

end Erdos64.Planar.Top.R10F

end

#print axioms Erdos64.Planar.Top.R10F.certZA2_ok
#print axioms Erdos64.Planar.Top.R10F.certZB3a_ok
#print axioms Erdos64.Planar.Top.R10F.ip10z_bound
