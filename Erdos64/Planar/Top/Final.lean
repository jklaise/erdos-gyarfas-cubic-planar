/-
Erdős Problem 64 for cubic planar graphs: the reduction to the Heckman–Krakovski core.
-/
module

public import Erdos64.Planar.Controls
public import Erdos64.Planar.Necklace.Statement
public import Erdos64.Planar.Top.Main

/-!
# The reduction to the core

* `Erdos64.Planar.Top.cubic_planar_connected_of_core`: the statement of `cubic_planar_connected`
  (`ChallengePlanar.lean`) follows from `Top.HKCoreStatement` alone: Case A uses
  `HK.HKData.ofEdgeConnectedPlanar`, Case B uses the decomposition and the necklace
  (`Necklace.necklace_statement`).
* `Erdos64.Planar.Top.cubic_planar_of_core`: the statement of `cubic_planar` (all cubic planar
  graphs, not necessarily connected) follows from `Top.HKCoreStatement` alone, by
  `Controls.connected_implies_planar`.

So the whole proof of the Erdős–Gyárfás conjecture for cubic planar graphs reduces to one
proposition: no graph satisfies the interface `HK.HKData` (Heckman–Krakovski, Electron. J. Combin.
20(2) (2013) #P7, applied to the interface).
-/

@[expose] public section

universe u

namespace Erdos64.Planar.Top

open SimpleGraph

/-- The Erdős–Gyárfás conjecture for connected cubic planar graphs, from the core. -/
theorem cubic_planar_connected_of_core (hcore : HKCoreStatement.{u}) {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hplanar : IsConnectedPlanar G) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k :=
  cubic_planar_connected_of hcore Necklace.necklace_statement hreg hplanar

/-- The Erdős–Gyárfás conjecture for cubic planar graphs, from the core. -/
theorem cubic_planar_of_core (hcore : HKCoreStatement.{u}) : Controls.PlanarStatement.{u} :=
  Controls.connected_implies_planar fun _ _ _ _ hreg hplanar =>
    cubic_planar_connected_of_core hcore hreg hplanar

end Erdos64.Planar.Top
