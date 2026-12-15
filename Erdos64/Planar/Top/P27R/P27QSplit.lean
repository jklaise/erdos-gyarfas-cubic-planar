/-
Erdős Problem 64 for cubic planar graphs: the static class route check in pieces (agent RP27).
-/
module

public import Erdos64.Planar.Top.RP27ClsRoute

/-!
# `clsTabChk` from pieces

The route check `clsTabChk k1 k2 n cl pats` is one Boolean. Large class lists make its single `decide +kernel` heavy
in memory. `clsTabChk_split` proves it from separate checks of the patterns and of pieces of the class list
(`List.take` / `List.drop`), each a small `decide +kernel`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.RP27

open HK.S3 HK.S3.Tree Top.BR10

/-- The class test of `clsTabChk`: a pattern of the class's orientation whose identification list covers it. -/
def clsF (n : ℕ) (pats : List RPat) (e : ℕ × ℕ × State) : Bool :=
  pats.any fun q => (q.1 == e.1) && idsChk n e.2.2 q.2.1

/-- `List.all` from a prefix and the rest. -/
theorem all_split {α : Type*} (l : List α) (f : α → Bool) (k : ℕ) (h1 : (l.take k).all f = true)
    (h2 : (l.drop k).all f = true) : l.all f = true := by
  rw [← List.take_append_drop k l, List.all_append, h1, h2]
  rfl

/-- **The static class route check from pieces.** -/
theorem clsTabChk_split (k1 k2 n : ℕ) (cl : List (ℕ × ℕ × State)) (pats : List RPat)
    (hp : pats.all (patOK k1 k2 (keyMW k1 + keyMW k2)) = true) (hc : cl.all (clsF n pats) = true) :
    clsTabChk k1 k2 n cl pats = true := by
  unfold clsTabChk
  rw [hp, Bool.true_and]
  exact hc

end Erdos64.Planar.Top.RP27

end

#print axioms Erdos64.Planar.Top.RP27.all_split
#print axioms Erdos64.Planar.Top.RP27.clsTabChk_split
