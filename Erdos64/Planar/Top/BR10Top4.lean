/-
Erdős Problem 64 for cubic planar graphs: the sizes 25..71 of `BoundMidR10` with the Form B inputs in place of
`MRowAtW` and the non-local R10 end tables (agent BR10, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.BR10EndLoc
public import Erdos64.Planar.Top.BR10FormB

/-!
# `BoundMidR10` from the Form B inputs

`br10_mid3` (`BR10EndLoc.lean`) with its input `MRowAtW` at 33..56 and 65..71 replaced by the Form B inputs
(`mrowAtW_formB_mid`, `BR10FormB.lean`): the R3 pairs of the 402 non-survivor pairs, the class route tables of the
four survivor pairs and the triple exclusion.
-/

@[expose] public section

namespace Erdos64.Planar.Top.BR10

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72 T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The sizes 25..71 of `BoundMidR10` under R10** (`br10_mid3` with the Form B inputs for `MRowAtW`). -/
theorem br10_mid4 (H : HK.HKData G) (hE : Exc10 H)
    (h27 : ∀ n, (25 ≤ n ∧ n ≤ 31) ∨ (50 ≤ n ∧ n ≤ 63) → TdxPairAt H n 27 27)
    (hR3 : ∀ n, (25 ≤ n ∧ n ≤ 31) ∨ (57 ≤ n ∧ n ≤ 63) → R3PairsAt H n)
    (hNS : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → R3PairsNSAt H n)
    (hCls : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → ClsRoutesAt H n)
    (hTri : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → TripleExclAt H n)
    (hF : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27Fam H n)
    (hBA : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27BndA H n 2)
    (hBP : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27BndP H n (13 / 3))
    (hEnd33 : R10EndAt H 33 br10vmNL33) (hEnd34 : R10EndAt H 34 br10vmNL34)
    (hEnd35 : R10EndAt H 35 br10vmNL35) (hEnd36 : R10EndAt H 36 br10vmNL36)
    (hEnd37 : R10EndAt H 37 br10vm37) (hEnd38 : R10EndAt H 38 br10vm38) (hEnd39 : R10EndAt H 39 br10vm39)
    (hEnd65 : R10EndAt H 65 br10vm65) (hEnd66 : R10EndAt H 66 br10vm66) (hEnd67 : R10EndAt H 67 br10vm67)
    (hEnd68 : R10EndAt H 68 br10vm68) (hEnd69 : R10EndAt H 69 br10vmNL69) (hEnd70 : R10EndAt H 70 br10vm70)
    (hEnd71 : R10EndAt H 71 br10vm71)
    (h16 : ChfTableAt H 33 [16] (fun _ => 16 / 3)) (h21 : ChfTableAt H 33 [21] (fun _ => 8 / 3)) :
    ∀ n, 25 ≤ n → n ≤ 71 → BoundMidR10At H n :=
  br10_mid3 H hE h27 hR3 (mrowAtW_formB_mid H hNS hCls hTri) hF hBA hBP hEnd33 hEnd34 hEnd35 hEnd36 hEnd37
    hEnd38 hEnd39 hEnd65 hEnd66 hEnd67 hEnd68 hEnd69 hEnd70 hEnd71 h16 h21

/-- **`BoundMidR10 H`** from the named inputs of `br10_mid4`. -/
theorem br10_boundMidR10_4 (H : HK.HKData G) (hE : Exc10 H)
    (h27 : ∀ n, (25 ≤ n ∧ n ≤ 31) ∨ (50 ≤ n ∧ n ≤ 63) → TdxPairAt H n 27 27)
    (hR3 : ∀ n, (25 ≤ n ∧ n ≤ 31) ∨ (57 ≤ n ∧ n ≤ 63) → R3PairsAt H n)
    (hNS : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → R3PairsNSAt H n)
    (hCls : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → ClsRoutesAt H n)
    (hTri : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → TripleExclAt H n)
    (hF : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27Fam H n)
    (hBA : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27BndA H n 2)
    (hBP : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27BndP H n (13 / 3))
    (hEnd33 : R10EndAt H 33 br10vmNL33) (hEnd34 : R10EndAt H 34 br10vmNL34)
    (hEnd35 : R10EndAt H 35 br10vmNL35) (hEnd36 : R10EndAt H 36 br10vmNL36)
    (hEnd37 : R10EndAt H 37 br10vm37) (hEnd38 : R10EndAt H 38 br10vm38) (hEnd39 : R10EndAt H 39 br10vm39)
    (hEnd65 : R10EndAt H 65 br10vm65) (hEnd66 : R10EndAt H 66 br10vm66) (hEnd67 : R10EndAt H 67 br10vm67)
    (hEnd68 : R10EndAt H 68 br10vm68) (hEnd69 : R10EndAt H 69 br10vmNL69) (hEnd70 : R10EndAt H 70 br10vm70)
    (hEnd71 : R10EndAt H 71 br10vm71)
    (h16 : ChfTableAt H 33 [16] (fun _ => 16 / 3)) (h21 : ChfTableAt H 33 [21] (fun _ => 8 / 3)) :
    BoundMidR10 H :=
  boundMidR10_of_at H (br10_mid4 H hE h27 hR3 hNS hCls hTri hF hBA hBP hEnd33 hEnd34 hEnd35 hEnd36 hEnd37
    hEnd38 hEnd39 hEnd65 hEnd66 hEnd67 hEnd68 hEnd69 hEnd70 hEnd71 h16 h21)

end Erdos64.Planar.Top.BR10

end

#print axioms Erdos64.Planar.Top.BR10.br10_mid4
#print axioms Erdos64.Planar.Top.BR10.br10_boundMidR10_4
