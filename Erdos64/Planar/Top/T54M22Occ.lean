/-
Erdős Problem 64 for cubic planar graphs: the light form of `famOccurs` (agent T54M, 2026-12-10).
-/
module

public import Erdos64.Planar.Top.R10FCert17b

/-!
# `famOccursL`

The same definition as `famOccurs` (Top/T54M22FamN.lean), in a module with the checker imports only, for the
evaluation on each record. `famOccurs_eq_L` (Top/T54M22FamCore.lean) is the `rfl` bridge.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

/-- The cluster objects of the record have an occurring (class, value) pair (light form). -/
def famOccursL (sl : List R10F.Arr17C.Slot) (obs : List ℕ) : Bool :=
  (R10F.Arr17C.chunks4 obs).all fun o => o.1 == 0 || o.1 == 1 ||
    ([(3, 3), (6, 3), (6, 4)] : List (ℕ × ℕ)).contains ((R10F.Arr17C.slotGet sl o.2.1).c, o.2.2.2)

end Erdos64.Planar.Top.T54M

end
