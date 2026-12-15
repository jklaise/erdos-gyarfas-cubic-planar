/-
Erdős Problem 64 for cubic planar graphs: the solutions for `lake comparator` (the statements of
`ChallengePlanar.lean`, with the same names) (coordinator, 2026-12-15).
-/
module

public import Erdos64.Planar.Top.FinalTop
public import Erdos64.Planar.Top.FinalCore

/-!
# Solution file for `lake comparator`: cubic planar graphs

The statements and names are those of `ChallengePlanar.lean`. The proofs come from
`Erdos64.Planar.Top.Final.cubic_planar` (`Erdos64/Planar/Top/FinalTop.lean`) and from the core of
Heckman–Krakovski, `Erdos64.Planar.Top.Final.hkCore` (`Erdos64/Planar/Top/FinalCore.lean`).
-/

@[expose] public section

namespace Erdos64.Planar

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The Erdős–Gyárfás conjecture for connected cubic planar graphs: a connected `3`-regular
planar graph has a cycle of length `2 ^ k` with `k ≥ 2`. -/
theorem cubic_planar_connected [Fintype V] [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hplanar : IsConnectedPlanar G) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k :=
  Top.cubic_planar_connected_of_core Top.Final.hkCore hreg hplanar

/-- The Erdős–Gyárfás conjecture for cubic planar graphs: a nonempty `3`-regular planar graph
has a cycle of length `2 ^ k` with `k ≥ 2`. -/
theorem cubic_planar [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hplanar : IsPlanar G) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k :=
  Top.Final.cubic_planar hreg hplanar

end Erdos64.Planar

end

#print axioms Erdos64.Planar.cubic_planar_connected
#print axioms Erdos64.Planar.cubic_planar
