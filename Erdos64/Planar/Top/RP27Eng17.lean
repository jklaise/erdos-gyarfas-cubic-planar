/-
Erdős Problem 64 for cubic planar graphs: faces of length 17 from the engine input alone (agent RP27, 2026-12-10).
-/
module

public import Erdos64.Planar.Top.RP27Size17N
public import Erdos64.Planar.HK.S4.N1R17.RW17_2_11

/-!
# Faces of length 17 from the engine input alone

`r3PairAtM_17_2_11`: the pair (2, 11) at face length 17, from the gap-walk runs `HK.S3.Tree.RP27.r3Gw17_2_11`
(`HK/S4/RP27Gw.lean`: at each state that R3P's leaves do not refute, the faces across a walk of union edges are one
face, which has two f-vertices that are not consecutive on `f`, against Lemma 1.3).
`boundMidLowAt17_eng`: `BoundMidLowAt H 17` from R10F's engine input `Arr17ClosedR H` alone.
-/

@[expose] public section

namespace Erdos64.Planar.Top.RP27

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.BR10 Erdos64.Planar.Top.T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The pair (2, 11) at face length 17.** -/
theorem r3PairAtM_17_2_11 (H : HK.HKData G) : R3PairAtM H 17 2 11 :=
  r3PairAtM_of (Erdos64.Planar.HK.S3.Tree.RP27.r3Gw17_2_11 H)

/-- **Faces of length 17 from R10F's engine input alone.** -/
theorem boundMidLowAt17_eng (H : HK.HKData G) (hA : R10FGlue.Arr17ClosedR H) : BoundMidLowAt H 17 :=
  boundMidLowAt17_R1n H (r3PairAtM_17_2_11 H) hA

/-- **Faces of length 17 from T54M's engine input alone.** -/
theorem boundMidLowAt17_eng' (H : HK.HKData G) (hA : T54M.Arr17Closed H) : BoundMidLowAt H 17 :=
  boundMidLowAt17_R1n' H (r3PairAtM_17_2_11 H) hA

end Erdos64.Planar.Top.RP27

end

#print axioms Erdos64.Planar.Top.RP27.r3PairAtM_17_2_11
#print axioms Erdos64.Planar.Top.RP27.boundMidLowAt17_eng
#print axioms Erdos64.Planar.Top.RP27.boundMidLowAt17_eng'
