/-
Erdős Problem 64 for cubic planar graphs: the top-level statement from ONE input, the engine at face length 17,
through agent RP27's `boundMidLowAt17_eng` (`Top/RP27Eng17.lean`; the pair (2,11) at 17 is PROVED there by the
gap-walk leaf) (coordinator, 2026-12-11).
-/
module

public import Erdos64.Planar.Top.CoordTop1
public import Erdos64.Planar.Top.RP27Eng17

/-!
# The cubic planar statement from the engine at face length 17

* `cubic_planar_top_eng`: `Controls.PlanarStatement` from `R10FGlue.Arr17ClosedR H` for every `H`.
-/

@[expose] public section

universe u

namespace Erdos64.Planar.Top.Coord

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg Top.R10F

/-- **The Erdős–Gyárfás conjecture for cubic planar graphs** from the engine at face length 17 (families with
FamOK, FamRest17, REPS and GapCover at the 120 points give False). -/
theorem cubic_planar_top_eng
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : HK.HKData G), R10FGlue.Arr17ClosedR H) : Controls.PlanarStatement.{u} :=
  cubic_planar_top1 fun V _ _ G _ H => RP27.boundMidLowAt17_eng H (h V G H)

end Erdos64.Planar.Top.Coord

end

#print axioms Erdos64.Planar.Top.Coord.cubic_planar_top_eng
