/-
Erdős Problem 64 for cubic planar graphs: faces of length 14 from the chf table of two keys (agent S14, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.S14Face14Top2
public import Erdos64.Planar.Top.S14Key27

/-!
# Faces of length 14 from the chf table of the keys 11 and 12

`s14_face14_of4` with the table of the keys `1, 27` (`s14_chf127`, PROVED with the window W1). The only named input
left for `BoundMidLowAt H 14` is `ChfTableAt H 14 [11, 12] u14` (`u14 = 2, 8/3`); it needs the window W2 (no 9-face
next to the 3-end of the end 3-row) besides W1.
-/

@[expose] public section

namespace Erdos64.Planar.Top.S14

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem keys4_split : ∀ k ∈ keys4, k ∈ [1, 27] ∨ k ∈ [11, 12] := by
  decide

/-- **Faces of length 14** from the chf table of the keys `11, 12` alone. -/
theorem s14_face14_of2 (H : HK.HKData G) (hT2 : ChfTableAt H 14 [11, 12] u14) : BoundMidLowAt H 14 :=
  s14_face14_of4 H (chfTable_union H 14 [1, 27] [11, 12] keys4 u14 (s14_chf127 H (s14_pairs14 H)) hT2 keys4_split)

end Erdos64.Planar.Top.S14

end

#print axioms Erdos64.Planar.Top.S14.s14_face14_of2
