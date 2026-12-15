/-
Erdős Problem 64 for cubic planar graphs: the top-level statement with the faces of length 18 filled in from agent
R3P's `n1Rest_18` (`Top/R3N1Rest18.lean`) and agent RP27's `boundMidLowAt18_n1rest` (`Top/N2S/N2S18Top.lean`,
with `n2S_18`) (coordinator, 2026-12-08).
-/
module

public import Erdos64.Planar.Top.CoordTop2
public import Erdos64.Planar.Top.R3N1Rest18
public import Erdos64.Planar.Top.N2S.N2S18Top

/-!
# The cubic planar statement from one named input: the faces of length 17

* `boundMidLowAt18_proved : BoundMidLowAt H 18` (= `RP27.boundMidLowAt18_n1rest H (T54M.n1Rest_18 H)`);
* `topInputs2_of1 : BoundMidLowAt H 17 → TopInputs2 H`;
* `cubic_planar_top1`: `Controls.PlanarStatement` from `BoundMidLowAt H 17` for every `H`.
-/

@[expose] public section

universe u

namespace Erdos64.Planar.Top.Coord

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg Top.R10F

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Faces of length 18** (no input left). -/
theorem boundMidLowAt18_proved (H : HK.HKData G) : BoundMidLowAt H 18 :=
  RP27.boundMidLowAt18_n1rest H (T54M.n1Rest_18 H)

/-- `TopInputs2` from the faces of length 17 alone. -/
theorem topInputs2_of1 (H : HK.HKData G) (h17 : BoundMidLowAt H 17) : TopInputs2 H :=
  ⟨h17, boundMidLowAt18_proved H⟩

/-- **The Erdős–Gyárfás conjecture for cubic planar graphs** from the faces of length 17 alone. -/
theorem cubic_planar_top1
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : HK.HKData G), BoundMidLowAt H 17) : Controls.PlanarStatement.{u} :=
  cubic_planar_top2 fun V _ _ G _ H => topInputs2_of1 H (h V G H)

end Erdos64.Planar.Top.Coord

end

#print axioms Erdos64.Planar.Top.Coord.boundMidLowAt18_proved
#print axioms Erdos64.Planar.Top.Coord.topInputs2_of1
#print axioms Erdos64.Planar.Top.Coord.cubic_planar_top1
