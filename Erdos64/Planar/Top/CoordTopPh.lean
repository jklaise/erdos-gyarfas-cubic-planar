/-
Erdős Problem 64 for cubic planar graphs: the top-level statement from ONE input, the placeholder obligation
`PhObl17 H` of the size-17 certificates (agent R10F's `arr17ClosedR_proved`, `Top/R10FFinal17.lean`)
(coordinator, 2026-12-11).
-/
module

public import Erdos64.Planar.Top.CoordTopEng
public import Erdos64.Planar.Top.R10FFinal17

/-!
# The cubic planar statement from the size-17 placeholder obligation

* `cubic_planar_top_ph`: `Controls.PlanarStatement` from `R10F.Arr17C.PhObl17 H` for every `H`.

`PhObl17 H` (`Top/R10FObl17.lean`) is the conjunction, over the 437 certificate data modules with `23` leaves, of the
placeholder obligations of their 3,433 code lists. Owners: R3P (local-model soundness `L9.LcSoundT` and the model
production) and RP27 (the per-leaf bridges and the generator).
-/

@[expose] public section

universe u

namespace Erdos64.Planar.Top.Coord

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg Top.R10F

/-- **The Erdős–Gyárfás conjecture for cubic planar graphs** from the size-17 placeholder obligation. -/
theorem cubic_planar_top_ph
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : HK.HKData G), R10F.Arr17C.PhObl17 H) : Controls.PlanarStatement.{u} :=
  cubic_planar_top_eng fun V _ _ G _ H => R10F.Arr17C.arr17ClosedR_proved H (h V G H)

end Erdos64.Planar.Top.Coord

end

#print axioms Erdos64.Planar.Top.Coord.cubic_planar_top_ph
