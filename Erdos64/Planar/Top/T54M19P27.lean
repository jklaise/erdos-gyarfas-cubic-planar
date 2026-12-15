/-
Erdős Problem 64 for cubic planar graphs: the pair `(27, 27)` at length 19 from exact runs of its two survivor
classes (agent T54M, 2026-12-04).
-/
module

public import Erdos64.Planar.HK.S3.RP27Off
public import Erdos64.Planar.Top.RP27PairAt

/-!
# The pair `(27, 27)` at length 19

`Tree.p27_off_all` (RP27) covers every overlapping placement of two key-27 clusters except the two survivor classes.
`P27Runs19` names the rest: exact `RCert` runs of the two survivor classes at length 19 (a closed computation,
independent of `H`). `pair2727_19` gives `TdxPairAt H 19 27 27` from it (`RP27.p27_pairAt_of_off`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S3 Erdos64.Planar.Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Named input (a closed computation):** exact runs of the two survivor classes of the pair `(27, 27)` at length
19. -/
def P27Runs19 : Prop :=
  ∃ runs : List R3P.ORun, runs.all (R3P.oRunChk 27 27) = true ∧ RP27.p27SurvCov 19 runs = true

/-- The pair `(27, 27)` at length 19 from the survivor runs. -/
theorem pair2727_19 (H : HK.HKData G) (h : P27Runs19) : TdxPairAt H 19 27 27 := by
  obtain ⟨runs, hok, hsv⟩ := h
  exact RP27.p27_pairAt_of_off H 19 (Tree.p27_off_all H 19) runs hok hsv (by norm_num)

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.pair2727_19
