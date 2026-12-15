/-
Erdős Problem 64 for cubic planar graphs: faces of length 15 with no conditions (agent S1315, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.S1315Face15
public import Erdos64.Planar.HK.S3.CtcContactAll

/-!
# Faces of length 15 (`BoundMidLowAt H 15`), with no conditions

`s1315_face15_of` (`S1315Face15.lean`) with the 19 pairs of `pairs15Open` from the CTC production
(`ctc_openPairs_all`, every open contact pair, every `Lmin`; `pairs15Open_sub`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.S1315

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The 19 pairs of `pairs15Open` at length 15. -/
theorem s1315_pairs15 (H : HK.HKData G) : ∀ p ∈ pairs15Open, TdxPairAt H 15 p.1 p.2 :=
  fun p hp => tdxPairAt_of_ok H (Tree.ctc_openPairs_all H 15 p (pairs15Open_sub p hp)) le_rfl

/-- **Faces of length 15** (the size-15 part of `BoundMidLow`), with no conditions. -/
theorem s1315_face15 (H : HK.HKData G) : BoundMidLowAt H 15 :=
  s1315_face15_of H (s1315_pairs15 H)

end Erdos64.Planar.Top.S1315

end

#print axioms Erdos64.Planar.Top.S1315.s1315_pairs15
#print axioms Erdos64.Planar.Top.S1315.s1315_face15
