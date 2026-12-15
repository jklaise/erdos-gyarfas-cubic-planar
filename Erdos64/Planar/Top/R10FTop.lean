/-
Erdős Problem 64 for cubic planar graphs: the top-level statement with every PROVED piece filled in (agent R10F,
2026-12-04).
-/
module

public import Erdos64.Planar.Top.R10FTen
public import Erdos64.Planar.Top.T54M10Table
public import Erdos64.Planar.Top.T54MLgi
public import Erdos64.Planar.Top.T54MTop2
public import Erdos64.Planar.Top.BR10Final
public import Erdos64.Planar.Top.S12Face12
public import Erdos64.Planar.Top.S1315Face13Top
public import Erdos64.Planar.Top.S14Face14Final
public import Erdos64.Planar.Top.S1315Face15Top

/-!
# The cubic planar statement from the remaining named inputs

`cubic_planar_top`: the statement of `lgi_cubic_planar_B10` (`Controls.PlanarStatement`) from `TopInputs H` for every
`H`. The fields of `LgiFaceInputsB10` are filled in as follows.

* `rcv`, `exc10` (faces of length 10): `TenLeZero H` from `tenLeZero_ns` with `T54M.chfTable10_proved` and the R3
  pairs at 10; then `rcv10_of_zero`, `exc10_of_zero`.
* `low` (`BoundMidLow`, lengths 9..24 except 10): 11 `boundMidLowAt11_ns`; 12 `S12.s12_face12`; 13
  `S1315.s1315_face13`; 14 `S14.s14_face14`; 15 `S1315.s1315_face15`; 16 `boundMidLowAt16` (no face of length 16:
  `16 ∈ U7`); 20..24 `T54M.t54m_face20to24_r3`; 9, 17, 18, 19 named inputs.
* `mid` (`BoundMidR10`, lengths 25..71): `BR10.br10_boundMidR10_final` with the 14 R10 end tables from
  `r10EndAt_of_zero` (R10 never sends).
* `large` (lengths `≥ 72`): `T54M.t54m_lgiLargeB_exc10`.

The named inputs that remain (`TopInputs`) are listed with their owners in the R10F memo, section 14.
-/

@[expose] public section

universe u

namespace Erdos64.Planar.Top.R10F

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The remaining named inputs.** -/
structure TopInputs (H : HK.HKData G) : Prop where
  /-- R3 (R3P production `r3S_k1_k2_pair`): the sorted `=P` pairs other than the four survivor pairs, at the lengths
  used below. -/
  ns : ∀ n, n = 10 ∨ n = 11 ∨ (20 ≤ n ∧ n ≤ 31) ∨ (33 ≤ n ∧ n ≤ 63) ∨ (65 ≤ n ∧ n ≤ 71) → BR10.R3PairsNSAt H n
  /-- R3: the four survivor pairs `(2,5)`, `(2,8)`, `(5,5)`, `(28,30)` at the lengths 20..31 and 57..63. -/
  surv : ∀ n, (20 ≤ n ∧ n ≤ 31) ∨ (57 ≤ n ∧ n ≤ 63) → ∀ k1 k2, BR10.survS k1 k2 = true → R3PairAt H n k1 k2
  /-- BR10 (Form B): the class route tables of the survivor pairs. -/
  cls : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → BR10.ClsRoutesAt H n
  /-- BR10 (Form B): the triple exclusion. -/
  tri : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → BR10.TripleExclAt H n
  /-- Faces of length 9 (open). -/
  low9 : BoundMidLowAt H 9
  /-- Faces of length 17 (open). -/
  low17 : BoundMidLowAt H 17
  /-- Faces of length 18 (open). -/
  low18 : BoundMidLowAt H 18
  /-- Faces of length 19 (T54M). -/
  low19 : BoundMidLowAt H 19

/-- All sorted `=P` pairs from the non-survivor pairs and the survivor pairs. -/
theorem r3PairsAt_of (H : HK.HKData G) (n : ℕ) (hNS : BR10.R3PairsNSAt H n)
    (hS : ∀ k1 k2, BR10.survS k1 k2 = true → R3PairAt H n k1 k2) : BR10.R3PairsAt H n := by
  intro k1 k2 hP1 hP2 hle
  cases hs : BR10.survS k1 k2
  · exact hNS k1 k2 hP1 hP2 hle hs
  · exact hS k1 k2 hs

/-- No face has length `16` (`16 ∈ U7`). -/
theorem boundMidLowAt16 (H : HK.HKData G) : BoundMidLowAt H 16 := by
  intro d₀ hd
  have hU := H.faceLen_notMem_U7 (H.ρ.face d₀)
  simp only [HK.U7, Finset.mem_insert, Finset.mem_singleton, not_or] at hU
  exact absurd hd hU.2.2.1

/-- **`BoundMidLow`** from the remaining inputs. -/
theorem boundMidLow_top (H : HK.HKData G) (I : TopInputs H) : BoundMidLow H := by
  apply boundMidLow_of_at H
  intro n h9 h24 h10
  have hcases : n = 9 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨
      (20 ≤ n ∧ n ≤ 24) := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact I.low9
  · exact boundMidLowAt11_ns H (I.ns 11 (by norm_num))
  · exact S12.s12_face12 H
  · exact S1315.s1315_face13 H
  · exact S14.s14_face14 H
  · exact S1315.s1315_face15 H
  · exact boundMidLowAt16 H
  · exact I.low17
  · exact I.low18
  · exact I.low19
  · exact T54M.t54m_face20to24_r3 H
      (fun m hm1 hm2 => r3PairsAt_of H m (I.ns m (by omega)) (I.surv m (by omega))) n h.1 h.2

/-- **The inputs of `LgiFaceInputsB10`** from the remaining inputs. -/
theorem lgiFaceInputsB10_top (H : HK.HKData G) (I : TopInputs H) : LgiFaceInputsB10 H := by
  have hZ : TenLeZero H := tenLeZero_ns H (T54M.chfTable10_proved H) (I.ns 10 (by norm_num))
  have hE : L72.Exc10 H := exc10_of_zero H hZ
  refine ⟨boundMidLow_top H I, rcv10_of_zero H hZ, ?_, hE, T54M.t54m_lgiLargeB_exc10 H hE⟩
  exact BR10.br10_boundMidR10_final H hE
    (fun n hn => r3PairsAt_of H n (I.ns n (by omega)) (I.surv n (by omega)))
    (fun n hn => I.ns n (by omega)) I.cls I.tri
    (r10EndAt_of_zero H hZ _ _) (r10EndAt_of_zero H hZ _ _) (r10EndAt_of_zero H hZ _ _)
    (r10EndAt_of_zero H hZ _ _) (r10EndAt_of_zero H hZ _ _) (r10EndAt_of_zero H hZ _ _)
    (r10EndAt_of_zero H hZ _ _) (r10EndAt_of_zero H hZ _ _) (r10EndAt_of_zero H hZ _ _)
    (r10EndAt_of_zero H hZ _ _) (r10EndAt_of_zero H hZ _ _) (r10EndAt_of_zero H hZ _ _)
    (r10EndAt_of_zero H hZ _ _) (r10EndAt_of_zero H hZ _ _)

/-- **The Erdős–Gyárfás conjecture for cubic planar graphs** from the remaining named inputs `TopInputs`. -/
theorem cubic_planar_top
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : HK.HKData G), TopInputs H) : Controls.PlanarStatement.{u} :=
  lgi_cubic_planar_B10 fun V _ _ G _ H => lgiFaceInputsB10_top H (h V G H)

end Erdos64.Planar.Top.R10F

end

#print axioms Erdos64.Planar.Top.R10F.boundMidLow_top
#print axioms Erdos64.Planar.Top.R10F.lgiFaceInputsB10_top
#print axioms Erdos64.Planar.Top.R10F.cubic_planar_top
