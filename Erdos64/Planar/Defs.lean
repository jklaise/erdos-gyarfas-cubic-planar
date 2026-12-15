/-
Erdős Problem 64 for cubic planar graphs: the definition of a planar graph.
This file has definitions only. The statements of `ChallengePlanar.lean` use them.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Planar graphs, by rotation systems

A *rotation system* of a simple graph `G` is a permutation `rot` of the darts of `G` that keeps
the tail (`Dart.fst`) of each dart, and that permutes the darts with a given tail in one cycle.
The *face permutation* sends the dart `d` to `rot d.symm`: if `d` goes from `u` to `v`, then
the face permutation sends `d` to the dart from `v` to the neighbour of `v` that follows `u` in
the cyclic order at `v`. The *faces* are the orbits of the face permutation.

A connected finite graph `G` with at least one edge is planar if and only if `G` has a rotation
system with `#V - #E + #faces = 2`. This is the combinatorial form of an embedding in the sphere
(the Heffter–Edmonds–Ringel rotation principle together with Euler's formula; see B. Mohar and
C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press, 2001, Sections 3.2 and 3.3).
We use this property as the definition:

* `Erdos64.Planar.RotationSystem G`: a rotation system of `G`.
* `Erdos64.Planar.RotationSystem.facePerm`: the face permutation.
* `Erdos64.Planar.RotationSystem.numFaces`: the number of faces.
* `Erdos64.Planar.IsConnectedPlanar G`: `G` is connected, and `G` has no edge or has a rotation
  system with `#V + #faces = #E + 2`.
* `Erdos64.Planar.IsPlanar G`: each connected component of `G` (as an induced subgraph) satisfies
  `IsConnectedPlanar`.
-/

@[expose] public section

namespace Erdos64.Planar

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A rotation system of `G`: a permutation of the darts of `G` that keeps the tail of each dart
and that permutes the darts with a given tail in one cycle. -/
structure RotationSystem where
  /-- The rotation: the dart that follows a dart in the cyclic order at its tail. -/
  rot : Equiv.Perm G.Dart
  /-- The rotation keeps the tail of a dart. -/
  fst_rot (d : G.Dart) : (rot d).fst = d.fst
  /-- Two darts with the same tail are in the same cycle of the rotation. -/
  sameCycle_of_fst_eq (d d' : G.Dart) : d.fst = d'.fst → rot.SameCycle d d'

namespace RotationSystem

variable {G}

/-- The face permutation `d ↦ rot d.symm`. If `d` goes from `u` to `v`, then `facePerm d` goes
from `v` to the neighbour of `v` that follows `u` in the cyclic order at `v`. -/
def facePerm (ρ : RotationSystem G) : Equiv.Perm G.Dart :=
  (Function.Involutive.toPerm _ Dart.symm_involutive).trans ρ.rot

/-- The number of faces: the number of orbits of the face permutation. -/
noncomputable def numFaces (ρ : RotationSystem G) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid ρ.facePerm))

end RotationSystem

/-- `G` is a connected planar graph: `G` is connected, and `G` has no edge or has a rotation
system that satisfies Euler's formula `#V - #E + #faces = 2`. -/
def IsConnectedPlanar : Prop :=
  G.Connected ∧
    (G.edgeSet = ∅ ∨
      ∃ ρ : RotationSystem G, Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2)

/-- `G` is planar: each connected component of `G`, as an induced subgraph, is a connected planar
graph. -/
def IsPlanar : Prop :=
  ∀ C : G.ConnectedComponent, IsConnectedPlanar (G.induce C.supp)

end Erdos64.Planar
