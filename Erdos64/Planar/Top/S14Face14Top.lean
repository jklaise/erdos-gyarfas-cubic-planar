/-
Erdős Problem 64 for cubic planar graphs: faces of length 14 from the chf table at 14 alone (agent S14, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.S14Face14
public import Erdos64.Planar.Top.S14Pair27At14
public import Erdos64.Planar.HK.S3.CtcContactAll

/-!
# Faces of length 14 from the chf table alone

`s14_face14_of` (`S14Face14.lean`) with the 91 pairs of `pairs14`: row-only pairs (`lgi_family_proved`), proved
contact pairs (`ctc_family_proved`), the open contact pairs of the CTC production (`ctc_openPairs_all`), and the pair
`(27,27)` at length 14 (`s14_pair27_14`). The only named input left is the chf table `ChfTableAt H 14 allowed14 u14`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.S14

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem pairs14_fam : ∀ p ∈ pairs14, p ∈ Tree.lgiFamPairs ∨ p ∈ Tree.ctcFamPairs ∨ p ∈ Tree.ctcOpenPairs ∨
    p = (27, 27) := by
  decide +kernel

/-- The 91 pairs of `pairs14` at length 14. -/
theorem s14_pairs14 (H : HK.HKData G) : ∀ p ∈ pairs14, TdxPairAt H 14 p.1 p.2 := by
  intro p hp
  rcases pairs14_fam p hp with h | h | h | h
  · exact tdxPairAt_of_ok H (Tree.lgi_family_proved H 14 p h) le_rfl
  · exact tdxPairAt_of_ok H (Tree.ctc_family_proved H 14 p h) le_rfl
  · exact tdxPairAt_of_ok H (Tree.ctc_openPairs_all H 14 p h) le_rfl
  · subst h
    exact s14_pair27_14 H

/-- **Faces of length 14** (the size-14 part of `BoundMidLow`) from the chf table at 14 alone. -/
theorem s14_face14_of_chf (H : HK.HKData G) (hT : ChfTableAt H 14 allowed14 u14) : BoundMidLowAt H 14 :=
  s14_face14_of H (s14_pairs14 H) hT

end Erdos64.Planar.Top.S14

end

#print axioms Erdos64.Planar.Top.S14.pairs14_fam
#print axioms Erdos64.Planar.Top.S14.s14_pairs14
#print axioms Erdos64.Planar.Top.S14.s14_face14_of_chf
