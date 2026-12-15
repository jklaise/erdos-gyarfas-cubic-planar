/-
Erdős Problem 64 for cubic planar graphs: the sizes 25..71 of `BoundMidR10` without the input `Key1R10At`
(agent BR10, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.BR10Top2
public import Erdos64.Planar.Top.BR10K1

/-!
# `BoundMidR10` with `Key1R10At` PROVED

`br10_key1R10` (`BR10K1.lean`) proves `Key1R10At H n` for every `n ≥ 11`, so the input `hK1` of `br10_mid` is
discharged: `br10_mid2`, `br10_boundMidR10_2`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.BR10

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72 T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The sizes 25..71 of `BoundMidR10` under R10** (`br10_mid` with `Key1R10At` PROVED). -/
theorem br10_mid2 (H : HK.HKData G) (hE : Exc10 H)
    (h27 : ∀ n, (25 ≤ n ∧ n ≤ 31) ∨ (50 ≤ n ∧ n ≤ 63) → TdxPairAt H n 27 27)
    (hR3 : ∀ n, (25 ≤ n ∧ n ≤ 31) ∨ (57 ≤ n ∧ n ≤ 63) → R3PairsAt H n)
    (hMW : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → MRowAtW H n)
    (hF : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27Fam H n)
    (hBA : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27BndA H n 2)
    (hBP : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27BndP H n (13 / 3))
    (hEnd33 : R10EndAt H 33 br10vm33) (hEnd34 : R10EndAt H 34 br10vm34) (hEnd35 : R10EndAt H 35 br10vm35) (hEnd36 : R10EndAt H 36 br10vm36) (hEnd37 : R10EndAt H 37 br10vm37) (hEnd38 : R10EndAt H 38 br10vm38) (hEnd39 : R10EndAt H 39 br10vm39) (hEnd65 : R10EndAt H 65 br10vm65) (hEnd66 : R10EndAt H 66 br10vm66) (hEnd67 : R10EndAt H 67 br10vm67) (hEnd68 : R10EndAt H 68 br10vm68) (hEnd69 : R10EndAt H 69 br10vm69) (hEnd70 : R10EndAt H 70 br10vm70) (hEnd71 : R10EndAt H 71 br10vm71)
    (h16 : ChfTableAt H 33 [16] (fun _ => 16 / 3)) (h21 : ChfTableAt H 33 [21] (fun _ => 8 / 3)) :
    ∀ n, 25 ≤ n → n ≤ 71 → BoundMidR10At H n :=
  br10_mid H hE h27 hR3 hMW hF hBA hBP (fun n hn => br10_key1R10 H n (by omega)) hEnd33 hEnd34 hEnd35 hEnd36 hEnd37 hEnd38 hEnd39 hEnd65 hEnd66 hEnd67 hEnd68 hEnd69 hEnd70 hEnd71 h16 h21

/-- **`BoundMidR10 H`** from the named inputs of `br10_mid2`. -/
theorem br10_boundMidR10_2 (H : HK.HKData G) (hE : Exc10 H)
    (h27 : ∀ n, (25 ≤ n ∧ n ≤ 31) ∨ (50 ≤ n ∧ n ≤ 63) → TdxPairAt H n 27 27)
    (hR3 : ∀ n, (25 ≤ n ∧ n ≤ 31) ∨ (57 ≤ n ∧ n ≤ 63) → R3PairsAt H n)
    (hMW : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → MRowAtW H n)
    (hF : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27Fam H n)
    (hBA : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27BndA H n 2)
    (hBP : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27BndP H n (13 / 3))
    (hEnd33 : R10EndAt H 33 br10vm33) (hEnd34 : R10EndAt H 34 br10vm34) (hEnd35 : R10EndAt H 35 br10vm35) (hEnd36 : R10EndAt H 36 br10vm36) (hEnd37 : R10EndAt H 37 br10vm37) (hEnd38 : R10EndAt H 38 br10vm38) (hEnd39 : R10EndAt H 39 br10vm39) (hEnd65 : R10EndAt H 65 br10vm65) (hEnd66 : R10EndAt H 66 br10vm66) (hEnd67 : R10EndAt H 67 br10vm67) (hEnd68 : R10EndAt H 68 br10vm68) (hEnd69 : R10EndAt H 69 br10vm69) (hEnd70 : R10EndAt H 70 br10vm70) (hEnd71 : R10EndAt H 71 br10vm71)
    (h16 : ChfTableAt H 33 [16] (fun _ => 16 / 3)) (h21 : ChfTableAt H 33 [21] (fun _ => 8 / 3)) :
    BoundMidR10 H :=
  boundMidR10_of_at H (br10_mid2 H hE h27 hR3 hMW hF hBA hBP hEnd33 hEnd34 hEnd35 hEnd36 hEnd37 hEnd38 hEnd39 hEnd65 hEnd66 hEnd67 hEnd68 hEnd69 hEnd70 hEnd71 h16 h21)

end Erdos64.Planar.Top.BR10

end

#print axioms Erdos64.Planar.Top.BR10.br10_mid2
#print axioms Erdos64.Planar.Top.BR10.br10_boundMidR10_2
