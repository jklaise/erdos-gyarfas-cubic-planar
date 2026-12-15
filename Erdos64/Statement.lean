/-
Erdős Problem 64 (the Erdős–Gyárfás conjecture): the statement.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Tactic.TypeStar

/-!
# Erdős Problem 64

*Reference:* [erdosproblems.com/64](https://www.erdosproblems.com/64)

Does every finite graph with minimum degree at least `3` contain a cycle of length `2 ^ k` for
some `k ≥ 2`?

The proposition `Erdos64.Statement` is the body of `Erdos64.erdos_64` in
`FormalConjectures/ErdosProblems/64.lean` of `google-deepmind/formal-conjectures`, without change.
The problem is open. This file contains no proof.
-/

@[expose] public section

namespace Erdos64

/-- The Erdős–Gyárfás conjecture: every finite simple graph with minimum degree at least `3`
has a cycle whose length is a power of `2` (at least `4`). -/
def Statement : Prop :=
  ∀ (V : Type*) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.minDegree ≥ 3 → ∃ (k : ℕ) (v : V) (c : G.Walk v v),
      k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k

end Erdos64
