/-
Erdős Problem 64 for cubic planar graphs: the theorem of Heckman and Krakovski in their form, for `3`-connected
cubic planar graphs (vertex connectivity) (coordinator, 2026-12-15).
-/
module

public import Erdos64.Planar.Top.FinalCore
public import Erdos64.Planar.ThreeConnected

/-!
# The theorem of Heckman and Krakovski for `3`-connected cubic planar graphs

`heckman_krakovski_vertex`: the statement of Heckman and Krakovski (Electron. J. Combin. 20(2) (2013) #P7), with
`3`-connectedness as vertex connectivity (`IsThreeConnected`, `Erdos64/Planar/ThreeConnected.lean`). It follows
from the edge form `heckman_krakovski` (`Top/FinalCore.lean`) by `isEdgeConnected_three_of_isThreeConnected`.
-/

public section

namespace Erdos64.Planar.Top.Final

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **The theorem of Heckman and Krakovski** (Electron. J. Combin. 20(2) (2013) #P7): a `3`-connected
`3`-regular planar graph has a cycle of length `2 ^ k` with `2 ≤ k ≤ 7`. -/
theorem heckman_krakovski_vertex [Fintype V] [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hplanar : IsConnectedPlanar G) (h3 : IsThreeConnected G) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ k ≤ 7 ∧ c.IsCycle ∧ c.length = 2 ^ k :=
  heckman_krakovski hreg hplanar (isEdgeConnected_three_of_isThreeConnected hreg h3)

end Erdos64.Planar.Top.Final

end

#print axioms Erdos64.Planar.Top.Final.heckman_krakovski_vertex
