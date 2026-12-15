/-
Erdős Problem 64 for cubic planar graphs: glue of RP27's results with the T54M key inputs (agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.RP27BndP
public import Erdos64.Planar.Top.RP27Top
public import Erdos64.Planar.Top.T54MBR10
public import Erdos64.Planar.Top.T54MI72All

/-!
# Glue

* `t54m_boundMidR10`: `BoundMidR10 H` from `Exc10`, `R3PairsAt` (25..31, 57..63), `MRowAtW` (33..56, 65..71) and the
  14 tables `R10EndAt` only: RP27's `p27_boundMidR10` with `t54m_h16`, `t54m_h21`.
* `t54m_lgiLargeB`: `LgiLargeB H` from `Exc10` and the I-72 inputs of the keys 4, 13, 14 only: RP27's `p27_lgiLargeB`
  with `l72_i72_k2X`, `l72_i72_k10X`, `l72_i72_k16X`, `l72_i72_k21X`, `l72_i72_k31X`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **`BoundMidR10 H`** from `Exc10`, `R3PairsAt`, `MRowAtW` and the 14 `R10EndAt` tables. -/
theorem t54m_boundMidR10 (H : HK.HKData G) (hE : Exc10 H)
    (hR3 : ∀ n, (25 ≤ n ∧ n ≤ 31) ∨ (57 ≤ n ∧ n ≤ 63) → BR10.R3PairsAt H n)
    (hMW : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → BR10.MRowAtW H n)
    (hEnd33 : BR10.R10EndAt H 33 BR10.br10vm33) (hEnd34 : BR10.R10EndAt H 34 BR10.br10vm34)
    (hEnd35 : BR10.R10EndAt H 35 BR10.br10vm35) (hEnd36 : BR10.R10EndAt H 36 BR10.br10vm36)
    (hEnd37 : BR10.R10EndAt H 37 BR10.br10vm37) (hEnd38 : BR10.R10EndAt H 38 BR10.br10vm38)
    (hEnd39 : BR10.R10EndAt H 39 BR10.br10vm39) (hEnd65 : BR10.R10EndAt H 65 BR10.br10vm65)
    (hEnd66 : BR10.R10EndAt H 66 BR10.br10vm66) (hEnd67 : BR10.R10EndAt H 67 BR10.br10vm67)
    (hEnd68 : BR10.R10EndAt H 68 BR10.br10vm68) (hEnd69 : BR10.R10EndAt H 69 BR10.br10vm69)
    (hEnd70 : BR10.R10EndAt H 70 BR10.br10vm70) (hEnd71 : BR10.R10EndAt H 71 BR10.br10vm71) :
    BoundMidR10 H :=
  RP27.p27_boundMidR10 H hE hR3 hMW hEnd33 hEnd34 hEnd35 hEnd36 hEnd37 hEnd38 hEnd39 hEnd65 hEnd66 hEnd67
    hEnd68 hEnd69 hEnd70 hEnd71 (t54m_h16 H) (t54m_h21 H)

/-- **`LgiLargeB H`** from `Exc10` and the I-72 inputs of the keys 4, 13, 14. -/
theorem t54m_lgiLargeB (H : HK.HKData G) (hE : Exc10 H) (h4 : CnsI72Key H 4) (h13 : CnsI72Key H 13)
    (h14 : CnsI72Key H 14) : LgiLargeB H :=
  RP27.p27_lgiLargeB H hE (l72_i72_k2X H hE) h4 (l72_i72_k10X H hE) h13 h14 (l72_i72_k16X H hE)
    (l72_i72_k21X H hE) (l72_i72_k31X H hE)

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.t54m_boundMidR10
#print axioms Erdos64.Planar.Top.T54M.t54m_lgiLargeB
