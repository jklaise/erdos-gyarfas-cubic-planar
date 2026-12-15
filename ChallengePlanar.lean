/-
Erdős Problem 64 for cubic planar graphs: the statements (`lake comparator`).
-/
module

public import Erdos64.Planar.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Challenge file for `lake comparator`: cubic planar graphs

This file contains statements only. Each proof in this file is `sorry`, by design. The proofs are
in `SolutionPlanar.lean`, which has the same statements with the same names.

The statements use the definition of a planar graph in `Erdos64/Planar/Defs.lean` (rotation
systems and Euler's formula) and definitions of Mathlib.
-/

@[expose] public section

namespace Erdos64.Planar

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The Erdős–Gyárfás conjecture for connected cubic planar graphs: a connected `3`-regular
planar graph has a cycle of length `2 ^ k` with `k ≥ 2`. -/
theorem cubic_planar_connected [Fintype V] [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hplanar : IsConnectedPlanar G) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  sorry

/-- The Erdős–Gyárfás conjecture for cubic planar graphs: a nonempty `3`-regular planar graph
has a cycle of length `2 ^ k` with `k ≥ 2`. -/
theorem cubic_planar [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hplanar : IsPlanar G) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  sorry

end Erdos64.Planar
