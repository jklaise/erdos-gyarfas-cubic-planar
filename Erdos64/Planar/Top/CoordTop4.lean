/-
Erdős Problem 64 for cubic planar graphs: the top-level statement with Table 5.4 at length 9 filled in from agent
R10F's `chfTable9_proved` (`Top/R10FT9Table.lean`) (coordinator, 2026-12-08).
-/
module

public import Erdos64.Planar.Top.CoordTop5
public import Erdos64.Planar.Top.R10FT9Table

/-!
# The cubic planar statement from four named inputs

`TopInputs4 H` is `TopInputs5 H` (`Top/CoordTop5.lean`) without the field `chf9`, which is `R10F.chfTable9_proved`.

Results:
* `topInputs5_of4 : TopInputs4 H → TopInputs5 H`;
* `cubic_planar_top4`: `Controls.PlanarStatement` from `TopInputs4 H` for every `H`.
-/

@[expose] public section

universe u

namespace Erdos64.Planar.Top.Coord

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg Top.R10F

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The remaining named inputs** (four fields). -/
structure TopInputs4 (H : HK.HKData G) : Prop where
  /-- RP27 (Form B): the class route tables of the survivor pairs. -/
  cls : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → BR10.ClsRoutesAt H n
  /-- BR10 (Form B): the triple exclusion. -/
  tri : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → BR10.TripleExclAt H n
  /-- Faces of length 17 (open). -/
  low17 : BoundMidLowAt H 17
  /-- Faces of length 18 (open). -/
  low18 : BoundMidLowAt H 18

/-- `TopInputs5` from `TopInputs4` (`R10F.chfTable9_proved`). -/
theorem topInputs5_of4 (H : HK.HKData G) (I : TopInputs4 H) : TopInputs5 H :=
  ⟨I.cls, I.tri, R10F.chfTable9_proved H, I.low17, I.low18⟩

/-- **The Erdős–Gyárfás conjecture for cubic planar graphs** from `TopInputs4`. -/
theorem cubic_planar_top4
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : HK.HKData G), TopInputs4 H) : Controls.PlanarStatement.{u} :=
  cubic_planar_top5 fun V _ _ G _ H => topInputs5_of4 H (h V G H)

end Erdos64.Planar.Top.Coord

end

#print axioms Erdos64.Planar.Top.Coord.topInputs5_of4
#print axioms Erdos64.Planar.Top.Coord.cubic_planar_top4
