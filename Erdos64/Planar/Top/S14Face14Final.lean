/-
Erdős Problem 64 for cubic planar graphs: faces of length 14 with no conditions (agent S14, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.S14Face14Top3
public import Erdos64.Planar.Top.S14Key1112

/-!
# Faces of length 14 (`BoundMidLowAt H 14`), with no conditions

`s14_face14_of2` with the table of the keys `11, 12` (`s14_chf1112`, PROVED with the windows W1 and W2).
-/

@[expose] public section

namespace Erdos64.Planar.Top.S14

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Faces of length 14** (the size-14 part of `BoundMidLow`), with no conditions. -/
theorem s14_face14 (H : HK.HKData G) : BoundMidLowAt H 14 :=
  s14_face14_of2 H (s14_chf1112 H (s14_pairs14 H))

end Erdos64.Planar.Top.S14

end

#print axioms Erdos64.Planar.Top.S14.s14_face14
