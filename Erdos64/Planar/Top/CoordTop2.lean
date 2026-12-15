/-
Erdős Problem 64 for cubic planar graphs: the top-level statement with the triple exclusion (`tri`) filled in from
agent BR10's `tri_all` (`Top/BR10TriTop.lean`) (coordinator, 2026-12-08).
-/
module

public import Erdos64.Planar.Top.CoordTop3
public import Erdos64.Planar.Top.BR10TriTop

/-!
# The cubic planar statement from two named inputs

`TopInputs2 H` is `TopInputs3 H` (`Top/CoordTop3.lean`) without the field `tri`, which is `BR10.tri_all`.
The two remaining inputs are the faces of length 17 and 18.

Results:
* `topInputs3_of2 : TopInputs2 H → TopInputs3 H`;
* `cubic_planar_top2`: `Controls.PlanarStatement` from `TopInputs2 H` for every `H`.
-/

@[expose] public section

universe u

namespace Erdos64.Planar.Top.Coord

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg Top.R10F

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The remaining named inputs** (two fields). -/
structure TopInputs2 (H : HK.HKData G) : Prop where
  /-- Faces of length 17 (open). -/
  low17 : BoundMidLowAt H 17
  /-- Faces of length 18 (open). -/
  low18 : BoundMidLowAt H 18

/-- `TopInputs3` from `TopInputs2` (`BR10.tri_all`). -/
theorem topInputs3_of2 (H : HK.HKData G) (I : TopInputs2 H) : TopInputs3 H :=
  ⟨BR10.tri_all H, I.low17, I.low18⟩

/-- **The Erdős–Gyárfás conjecture for cubic planar graphs** from `TopInputs2`. -/
theorem cubic_planar_top2
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : HK.HKData G), TopInputs2 H) : Controls.PlanarStatement.{u} :=
  cubic_planar_top3 fun V _ _ G _ H => topInputs3_of2 H (h V G H)

end Erdos64.Planar.Top.Coord

end

#print axioms Erdos64.Planar.Top.Coord.topInputs3_of2
#print axioms Erdos64.Planar.Top.Coord.cubic_planar_top2
