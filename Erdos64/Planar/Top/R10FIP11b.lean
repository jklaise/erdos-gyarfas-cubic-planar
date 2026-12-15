/-
Erdős Problem 64 for cubic planar graphs: the size-11 program with the text `M` of `BrgSplit.keyMList` (agent R10F,
2026-12-04). Pure arithmetic; no graph.
-/
module

public import Erdos64.Planar.Top.R10FIP11

/-!
# The size-11 program, M-row with `keyM`

`R10FIP11.lean` has `M = 9` for key `33` (`S95C3`, from the `smalln_cf` data). The text `M` of
`BrgSplit.keyMList` is `8`, and `MRowAt` uses `keyM`. Here `m11b` agrees with `keyM` on the allowed keys, the M-row
is `mrowR11b`, and the five branch-B certificates (the same weights as in `R10FIP11.lean`) are checked again with it
(run 29 re-checked all eleven in Python). The branch-A certificates do not use the M-row (`cert11A*_ok`).

* `ip11_bound_b`: `ip11_bound` with `mrowR11b`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F

open Finset Erdos64.Planar.Top.Brg

/-- The text `M` value (`keyM` of the key; key `33` has `8`). -/
def m11b : ℕ → ℕ
  | 1 => 1 | 2 => 3 | 4 => 3 | 5 => 4 | 19 => 7 | 21 => 4 | 33 => 8
  | _ => 0

def mrowR11b : Row := natRow m11b 4

def rows11B0b : List Row := [capR11, cntHiR11, mrowR11b, tLoR11 0]
def rows11B1b : List Row := [capR11, cntHiR11, mrowR11b, tLoR11 1, tHiR11 1, s60R11]
def rows11B2b : List Row := [capR11, cntHiR11, mrowR11b, tLoR11 2, tHiR11 2, s6R11, f50R11]
def rows11B3b : List Row := [capR11, cntHiR11, mrowR11b, tLoR11 3, tHiR11 3, s6R11, f51R11]
def rows11B4b : List Row := [capR11, cntHiR11, mrowR11b, tLoR11 4, tHiR11 4, s6R11, f5R11]

theorem cert11B0b_ok : cert11B0.ok vars11 g11 (10 / 3) rows11B0b = true := by decide +kernel
theorem cert11B1b_ok : cert11B1.ok vars11 g11 (10 / 3) rows11B1b = true := by decide +kernel
theorem cert11B2b_ok : cert11B2.ok vars11 g11 (10 / 3) rows11B2b = true := by decide +kernel
theorem cert11B3b_ok : cert11B3.ok vars11 g11 (10 / 3) rows11B3b = true := by decide +kernel
theorem cert11B4b_ok : cert11B4.ok vars11 g11 (10 / 3) rows11B4b = true := by decide +kernel

section Abstract

variable {ι : Type*} (R : Finset ι) (v : ι → ℕ)

/-- **The size-11 program** with the M-row `mrowR11b` (text `M` of `keyM`). -/
theorem ip11_bound_b (hv : ∀ c ∈ R, v c ∈ vars11) (hcap : capR11.Holds R v)
    (hB : 2 ≤ ∑ c ∈ R, pf11 (v c) → mrowR11b.Holds R v)
    (hK5 : ∑ c ∈ R, t311 (v c) ≤ 4)
    (hK1 : 1 ≤ ∑ c ∈ R, t311 (v c) → ∑ c ∈ R, s6011 (v c) = 0)
    (hK2 : 2 ≤ ∑ c ∈ R, t311 (v c) → ∑ c ∈ R, s611 (v c) = 0 ∧ ∑ c ∈ R, f5011 (v c) = 0)
    (hK3 : 3 ≤ ∑ c ∈ R, t311 (v c) → ∑ c ∈ R, f5111 (v c) = 0)
    (hK4 : 4 ≤ ∑ c ∈ R, t311 (v c) → ∑ c ∈ R, f511 (v c) = 0) :
    ∑ c ∈ R, g11 (v c) ≤ 10 / 3 := by
  obtain ⟨t, ht⟩ : ∃ t, ∑ c ∈ R, t311 (v c) = t := ⟨_, rfl⟩
  have ht4 : t ≤ 4 := by rw [← ht]; exact hK5
  have hlo : (tLoR11 t).Holds R v := holds_of_nat_le R v t311 t ht.le
  have hhi : (tHiR11 t).Holds R v := holds_neg_of_nat_le R v t311 t ht.ge
  have z : ∀ a : ℕ → ℕ, ∑ c ∈ R, a (v c) = 0 → (natRow a 0).Holds R v :=
    fun a h => holds_of_nat_le R v a 0 h.le
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  by_cases hP : ∑ c ∈ R, pf11 (v c) ≤ 1
  · have hA : cntLoR11.Holds R v := holds_of_nat_le R v pf11 1 hP
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · refine Cert.sound R v vars11 g11 (10 / 3) hv cert11A0 rows11A0 cert11A0_ok ?_
      intro r hr
      simp only [rows11A0, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [hcap, hA, hlo]
    · refine Cert.sound R v vars11 g11 (10 / 3) hv cert11A1 rows11A1 cert11A1_ok ?_
      intro r hr
      simp only [rows11A1, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      exacts [hcap, hA, hlo, hhi, z s6011 (hK1 (by omega))]
    · refine Cert.sound R v vars11 g11 (10 / 3) hv cert11A2 rows11A2 cert11A2_ok ?_
      intro r hr
      simp only [rows11A2, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hcap, hA, hlo, hhi, z s611 (hK2 (by omega)).1, z f5011 (hK2 (by omega)).2]
    · refine Cert.sound R v vars11 g11 (10 / 3) hv cert11A3 rows11A3 cert11A3_ok ?_
      intro r hr
      simp only [rows11A3, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hcap, hA, hlo, hhi, z s611 (hK2 (by omega)).1, z f5111 (hK3 (by omega))]
    · refine Cert.sound R v vars11 g11 (10 / 3) hv cert11A4 rows11A4 cert11A4_ok ?_
      intro r hr
      simp only [rows11A4, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hcap, hA, hlo, hhi, z s611 (hK2 (by omega)).1, z f511 (hK4 (by omega))]
  · have hP2 : 2 ≤ ∑ c ∈ R, pf11 (v c) := by omega
    have hHi : cntHiR11.Holds R v := holds_neg_of_nat_le R v pf11 2 hP2
    have hM := hB hP2
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · refine Cert.sound R v vars11 g11 (10 / 3) hv cert11B0 rows11B0b cert11B0b_ok ?_
      intro r hr
      simp only [rows11B0b, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      exacts [hcap, hHi, hM, hlo]
    · refine Cert.sound R v vars11 g11 (10 / 3) hv cert11B1 rows11B1b cert11B1b_ok ?_
      intro r hr
      simp only [rows11B1b, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hcap, hHi, hM, hlo, hhi, z s6011 (hK1 (by omega))]
    · refine Cert.sound R v vars11 g11 (10 / 3) hv cert11B2 rows11B2b cert11B2b_ok ?_
      intro r hr
      simp only [rows11B2b, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hcap, hHi, hM, hlo, hhi, z s611 (hK2 (by omega)).1, z f5011 (hK2 (by omega)).2]
    · refine Cert.sound R v vars11 g11 (10 / 3) hv cert11B3 rows11B3b cert11B3b_ok ?_
      intro r hr
      simp only [rows11B3b, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hcap, hHi, hM, hlo, hhi, z s611 (hK2 (by omega)).1, z f5111 (hK3 (by omega))]
    · refine Cert.sound R v vars11 g11 (10 / 3) hv cert11B4 rows11B4b cert11B4b_ok ?_
      intro r hr
      simp only [rows11B4b, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hcap, hHi, hM, hlo, hhi, z s611 (hK2 (by omega)).1, z f511 (hK4 (by omega))]

end Abstract

end Erdos64.Planar.Top.R10F

end

#print axioms Erdos64.Planar.Top.R10F.cert11B4b_ok
#print axioms Erdos64.Planar.Top.R10F.ip11_bound_b
