/-
Erdős Problem 64 for cubic planar graphs: faces of length 17 from the engine input and the pair (2,11) (agent RP27,
2026-12-10).
-/
module

public import Erdos64.Planar.Top.RP27N1Rest17
public import Erdos64.Planar.Top.RP27Size17

/-!
# Faces of length 17 from the engine input and the pair (2, 11)

`boundMidLowAt17_R1n`: `BoundMidLowAt H 17` from R10F's engine input `Arr17ClosedR H` and the pair (2, 11) at 17
(`R3PairAtM H 17 2 11`, the one pair of `N1RestAt` that keeps OPEN states at 17); `boundMidLowAt17_R1n'` with T54M's
`Arr17Closed H`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.RP27

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.BR10 Erdos64.Planar.Top.T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Faces of length 17 from R10F's engine input and the pair (2, 11) at 17.** -/
theorem boundMidLowAt17_R1n (H : HK.HKData G) (h211 : R3PairAtM H 17 2 11) (hA : R10FGlue.Arr17ClosedR H) :
    BoundMidLowAt H 17 :=
  boundMidLowAt17_R1 H (n1Rest_17_of H h211) hA

/-- **Faces of length 17 from T54M's engine input and the pair (2, 11) at 17.** -/
theorem boundMidLowAt17_R1n' (H : HK.HKData G) (h211 : R3PairAtM H 17 2 11) (hA : T54M.Arr17Closed H) :
    BoundMidLowAt H 17 :=
  boundMidLowAt17_R1' H (n1Rest_17_of H h211) hA

end Erdos64.Planar.Top.RP27

end

#print axioms Erdos64.Planar.Top.RP27.boundMidLowAt17_R1n
#print axioms Erdos64.Planar.Top.RP27.boundMidLowAt17_R1n'
