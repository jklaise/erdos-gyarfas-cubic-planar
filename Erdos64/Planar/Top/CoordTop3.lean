/-
Erdős Problem 64 for cubic planar graphs: the top-level statement with the class route tables of the survivor pairs
(`cls`) filled in from agent RP27's `p27_clsRoutesAt_all` (`Top/RP27ClsAll.lean`) (coordinator, 2026-12-08).
-/
module

public import Erdos64.Planar.Top.CoordTop4
public import Erdos64.Planar.Top.RP27ClsAll

/-!
# The cubic planar statement from three named inputs

`TopInputs3 H` is `TopInputs4 H` (`Top/CoordTop4.lean`) without the field `cls`, which is `RP27.p27_clsRoutesAt_all`.

Results:
* `topInputs4_of3 : TopInputs3 H → TopInputs4 H`;
* `cubic_planar_top3`: `Controls.PlanarStatement` from `TopInputs3 H` for every `H`.
-/

@[expose] public section

universe u

namespace Erdos64.Planar.Top.Coord

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg Top.R10F

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The remaining named inputs** (three fields). -/
structure TopInputs3 (H : HK.HKData G) : Prop where
  /-- BR10 (Form B): the triple exclusion. -/
  tri : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → BR10.TripleExclAt H n
  /-- Faces of length 17 (open). -/
  low17 : BoundMidLowAt H 17
  /-- Faces of length 18 (open). -/
  low18 : BoundMidLowAt H 18

/-- `TopInputs4` from `TopInputs3` (`RP27.p27_clsRoutesAt_all`). -/
theorem topInputs4_of3 (H : HK.HKData G) (I : TopInputs3 H) : TopInputs4 H :=
  ⟨RP27.p27_clsRoutesAt_all H, I.tri, I.low17, I.low18⟩

/-- **The Erdős–Gyárfás conjecture for cubic planar graphs** from `TopInputs3`. -/
theorem cubic_planar_top3
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : HK.HKData G), TopInputs3 H) : Controls.PlanarStatement.{u} :=
  cubic_planar_top4 fun V _ _ G _ H => topInputs4_of3 H (h V G H)

end Erdos64.Planar.Top.Coord

end

#print axioms Erdos64.Planar.Top.Coord.topInputs4_of3
#print axioms Erdos64.Planar.Top.Coord.cubic_planar_top3
