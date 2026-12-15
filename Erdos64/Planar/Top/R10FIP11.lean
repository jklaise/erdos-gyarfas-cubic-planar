/-
Erdős Problem 64 for cubic planar graphs: the integer program of faces of length 11 (agent R10F, 2026-12-04).
Pure arithmetic; no graph.
-/
module

public import Erdos64.Planar.Top.R10FIP10

/-!
# The size-11 integer program

Variables: the keys `1, 2, 3, 4, 5, 11, 19, 21, 25, 33` that the T-list allows at length `11`. Per key `j`: path
length `pv11 j`, charge bound `u11 j` (the table `uW` of `t54m_table`), the numbers of `3`-rows `t311 j`, of
`6`-rows `s611 j`, of `6`-rows with no `3`-row next to them in the type `s6011 j`, of `5`-rows `f511 j`, of
`5`-rows with no `3`-row next to them `f5011 j` and with at most one `f5111 j`, the `=P` form `pf11 j` and the text
`M` value `m11 j` (as `pForm`/`keyM` of `BrgSplit.lean`).

The claim is `∑ (u - pv/3) ≤ 10/3`, i.e. a face of length `11` ends with `chStar ≤ 4 - 11 + 11/3 + 10/3 = 0`.

Rows: the capacity row; the `=P` split (branch A: count at most `1`; branch B: count at least `2` with the M-row
`∑ M ≤ 4`); the split on the number `t ≤ 4` of `3`-rows with the star rows (`t ≥ 1`: no `6`-row without a `3`-row
next to it; `t ≥ 2`: no `6`-row and no `5`-row without a `3`-row next to it; `t ≥ 3`: no `5`-row with at most one
`3`-row next to it; `t = 4`: no `5`-row). Ten LP leaves; leaf A `t = 0` is a split on the number of clusters of key
`25` (`≤ 3` / `≥ 4`). Certificates computed by `fullproof/lean/R10F/scripts/r10f_cert11.py` (run 27).

* `ip11_bound`: the claim from the rows, by the ten certificates.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F

open Finset Erdos64.Planar.Top.Brg

/-- The variables of the size-11 program. -/
def vars11 : List ℕ := [1, 2, 3, 4, 5, 11, 19, 21, 25, 33]

/-- Path length. -/
def pv11 : ℕ → ℕ
  | 1 => 2 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 4 | 11 => 3 | 19 => 4 | 21 => 3 | 25 => 3 | 33 => 4
  | _ => 0

/-- Charge bound (`uW` of `t54m_table`). -/
def u11 : ℕ → ℚ
  | 1 => 3 / 2 | 2 => 17 / 6 | 3 => 1 | 4 => 10 / 3 | 5 => 10 / 3 | 11 => 2 | 19 => 8 / 3 | 21 => 17 / 6
  | 25 => 2 | 33 => 19 / 6 | _ => 0

/-- Number of `3`-rows. -/
def t311 : ℕ → ℕ
  | 1 => 1 | 2 => 1 | 4 => 2 | 5 => 1 | 11 => 1 | 19 => 1 | 21 => 1 | 33 => 1
  | _ => 0

/-- Number of `6`-rows with no `3`-row next to them in the type. -/
def s6011 : ℕ → ℕ
  | 25 => 2
  | _ => 0

/-- Number of `6`-rows. -/
def s611 : ℕ → ℕ
  | 5 => 2 | 11 => 1 | 19 => 1 | 25 => 2
  | _ => 0

/-- Number of `5`-rows with no `3`-row next to them in the type. -/
def f5011 : ℕ → ℕ
  | 3 => 1
  | _ => 0

/-- Number of `5`-rows with at most one `3`-row next to them in the type. -/
def f5111 : ℕ → ℕ
  | 2 => 1 | 3 => 1 | 21 => 1 | 33 => 1
  | _ => 0

/-- Number of `5`-rows. -/
def f511 : ℕ → ℕ
  | 2 => 1 | 3 => 1 | 4 => 1 | 21 => 1 | 33 => 1
  | _ => 0

/-- The `=P` form (`pForm` of the key). -/
def pf11 : ℕ → ℕ
  | 1 => 1 | 2 => 1 | 4 => 1 | 5 => 1 | 19 => 1 | 21 => 1 | 33 => 1
  | _ => 0

/-- The text `M` value (`keyM` of the key). -/
def m11 : ℕ → ℕ
  | 1 => 1 | 2 => 3 | 4 => 3 | 5 => 4 | 19 => 7 | 21 => 4 | 33 => 9
  | _ => 0

/-- The objective `u - pv/3`. -/
def g11 (j : ℕ) : ℚ := u11 j - (pv11 j : ℚ) / 3

/-! ### Rows -/

def capR11 : Row := natRow pv11 11
def cntLoR11 : Row := natRow pf11 1
def cntHiR11 : Row := negRow pf11 2
def mrowR11 : Row := natRow m11 4
def tLoR11 (k : ℕ) : Row := natRow t311 k
def tHiR11 (k : ℕ) : Row := negRow t311 k
def s60R11 : Row := natRow s6011 0
def s6R11 : Row := natRow s611 0
def f50R11 : Row := natRow f5011 0
def f51R11 : Row := natRow f5111 0
def f5R11 : Row := natRow f511 0

/-- The integer form of the split on the number of clusters of key `25` (`T6656`). -/
def x25form (j : ℕ) : ℤ := if j = 25 then 1 else 0

/-! ### The ten certificates -/

def rows11A0 : List Row := [capR11, cntLoR11, tLoR11 0]
def rows11A1 : List Row := [capR11, cntLoR11, tLoR11 1, tHiR11 1, s60R11]
def rows11A2 : List Row := [capR11, cntLoR11, tLoR11 2, tHiR11 2, s6R11, f50R11]
def rows11A3 : List Row := [capR11, cntLoR11, tLoR11 3, tHiR11 3, s6R11, f51R11]
def rows11A4 : List Row := [capR11, cntLoR11, tLoR11 4, tHiR11 4, s6R11, f5R11]
def rows11B0 : List Row := [capR11, cntHiR11, mrowR11, tLoR11 0]
def rows11B1 : List Row := [capR11, cntHiR11, mrowR11, tLoR11 1, tHiR11 1, s60R11]
def rows11B2 : List Row := [capR11, cntHiR11, mrowR11, tLoR11 2, tHiR11 2, s6R11, f50R11]
def rows11B3 : List Row := [capR11, cntHiR11, mrowR11, tLoR11 3, tHiR11 3, s6R11, f51R11]
def rows11B4 : List Row := [capR11, cntHiR11, mrowR11, tLoR11 4, tHiR11 4, s6R11, f5R11]

def cert11A0 : Cert := .split x25form 3 (.dual [1 / 6, 0, 4 / 3, 1 / 2]) (.dual [4, 0, 0, 61 / 6])
def cert11A1 : Cert := .dual [1 / 6, 5 / 6, 1 / 2, 0, 1 / 4]
def cert11A2 : Cert := .dual [0, 2, 0, 0, 1, 1 / 3]
def cert11A3 : Cert := .dual [11 / 18, 61 / 9, 0, 61 / 18, 61 / 18, 0]
def cert11A4 : Cert := .dual [11 / 18, 61 / 54, 0, 61 / 54, 61 / 54, 61 / 54]
def cert11B0 : Cert := .dual [11 / 18, 61 / 36, 0, 61 / 36]
def cert11B1 : Cert := .dual [11 / 18, 61 / 18, 0, 61 / 18, 0, 0]
def cert11B2 : Cert := .dual [0, 0, 1 / 2, 1 / 3, 0, 2 / 3, 1 / 3]
def cert11B3 : Cert := .dual [0, 0, 1 / 3, 1 / 2, 0, 1 / 2, 1 / 3]
def cert11B4 : Cert := .dual [0, 0, 5 / 6, 0, 0, 1, 1 / 3]

theorem cert11A0_ok : cert11A0.ok vars11 g11 (10 / 3) rows11A0 = true := by decide +kernel
theorem cert11A1_ok : cert11A1.ok vars11 g11 (10 / 3) rows11A1 = true := by decide +kernel
theorem cert11A2_ok : cert11A2.ok vars11 g11 (10 / 3) rows11A2 = true := by decide +kernel
theorem cert11A3_ok : cert11A3.ok vars11 g11 (10 / 3) rows11A3 = true := by decide +kernel
theorem cert11A4_ok : cert11A4.ok vars11 g11 (10 / 3) rows11A4 = true := by decide +kernel
theorem cert11B0_ok : cert11B0.ok vars11 g11 (10 / 3) rows11B0 = true := by decide +kernel
theorem cert11B1_ok : cert11B1.ok vars11 g11 (10 / 3) rows11B1 = true := by decide +kernel
theorem cert11B2_ok : cert11B2.ok vars11 g11 (10 / 3) rows11B2 = true := by decide +kernel
theorem cert11B3_ok : cert11B3.ok vars11 g11 (10 / 3) rows11B3 = true := by decide +kernel
theorem cert11B4_ok : cert11B4.ok vars11 g11 (10 / 3) rows11B4 = true := by decide +kernel

/-! ### The program -/

section Abstract

variable {ι : Type*} (R : Finset ι) (v : ι → ℕ)

/-- **The size-11 program.** Given the capacity row, the M-row in branch B, and the star rows on the number `t` of
`3`-rows, the objective is at most `10/3`. -/
theorem ip11_bound (hv : ∀ c ∈ R, v c ∈ vars11) (hcap : capR11.Holds R v)
    (hB : 2 ≤ ∑ c ∈ R, pf11 (v c) → mrowR11.Holds R v)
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
    · refine Cert.sound R v vars11 g11 (10 / 3) hv cert11B0 rows11B0 cert11B0_ok ?_
      intro r hr
      simp only [rows11B0, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      exacts [hcap, hHi, hM, hlo]
    · refine Cert.sound R v vars11 g11 (10 / 3) hv cert11B1 rows11B1 cert11B1_ok ?_
      intro r hr
      simp only [rows11B1, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hcap, hHi, hM, hlo, hhi, z s6011 (hK1 (by omega))]
    · refine Cert.sound R v vars11 g11 (10 / 3) hv cert11B2 rows11B2 cert11B2_ok ?_
      intro r hr
      simp only [rows11B2, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hcap, hHi, hM, hlo, hhi, z s611 (hK2 (by omega)).1, z f5011 (hK2 (by omega)).2]
    · refine Cert.sound R v vars11 g11 (10 / 3) hv cert11B3 rows11B3 cert11B3_ok ?_
      intro r hr
      simp only [rows11B3, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hcap, hHi, hM, hlo, hhi, z s611 (hK2 (by omega)).1, z f5111 (hK3 (by omega))]
    · refine Cert.sound R v vars11 g11 (10 / 3) hv cert11B4 rows11B4 cert11B4_ok ?_
      intro r hr
      simp only [rows11B4, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hcap, hHi, hM, hlo, hhi, z s611 (hK2 (by omega)).1, z f511 (hK4 (by omega))]

end Abstract

end Erdos64.Planar.Top.R10F

end

#print axioms Erdos64.Planar.Top.R10F.cert11A0_ok
#print axioms Erdos64.Planar.Top.R10F.ip11_bound
