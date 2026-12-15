/-
Erdős Problem 64 for cubic planar graphs: faces of length 13 with no conditions (agent S1315, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.S1315Face13
public import Erdos64.Planar.HK.S3.CtcContactAll

/-!
# Faces of length 13 (`BoundMidLowAt H 13`), with no conditions

`s1315_face13_of` (`S1315Face13.lean`) with the 10 pairs of `pairs13`: row-only pairs (`lgi_family_proved`), proved
contact pairs (`ctc_family_proved`) and the open contact pairs of the CTC production (`ctc_openPairs_all`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.S1315

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem pairs13_fam : ∀ p ∈ pairs13, p ∈ Tree.lgiFamPairs ∨ p ∈ Tree.ctcFamPairs ∨ p ∈ Tree.ctcOpenPairs := by
  decide +kernel

/-- The 10 pairs of `pairs13` at length 13. -/
theorem s1315_pairs13 (H : HK.HKData G) : ∀ p ∈ pairs13, TdxPairAt H 13 p.1 p.2 := by
  intro p hp
  rcases pairs13_fam p hp with h | h | h
  · exact tdxPairAt_of_ok H (Tree.lgi_family_proved H 13 p h) le_rfl
  · exact tdxPairAt_of_ok H (Tree.ctc_family_proved H 13 p h) le_rfl
  · exact tdxPairAt_of_ok H (Tree.ctc_openPairs_all H 13 p h) le_rfl

/-- **Faces of length 13** (the size-13 part of `BoundMidLow`), with no conditions. -/
theorem s1315_face13 (H : HK.HKData G) : BoundMidLowAt H 13 :=
  s1315_face13_of H (s1315_pairs13 H)

end Erdos64.Planar.Top.S1315

end

#print axioms Erdos64.Planar.Top.S1315.pairs13_fam
#print axioms Erdos64.Planar.Top.S1315.s1315_pairs13
#print axioms Erdos64.Planar.Top.S1315.s1315_face13
