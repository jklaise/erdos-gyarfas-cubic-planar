/-
Erdős Problem 64, chord-diagram core: definitions.
This file does not use Mathlib.
-/
module

public import Erdos64.Arith.Star
public import Erdos64.Arith.Admissible

/-!
# Chord diagrams on a cycle: definitions

Source: `CORE_2026-11-12.md`, §2 and §3.

A Hamiltonian cubic graph is a cycle `0, 1, …, V - 1` with one chord at each vertex. This file has
the model of such a diagram on the natural numbers, with no use of `%`:

* `Erdos64.IsDiagram V σ`: `σ` gives the other end of the chord at each position. `σ i = i` says
  that the position `i` has no chord.
* `Erdos64.DAdj V σ`: adjacency (edges of the cycle and chords).
* `Erdos64.IsCyc r l`: the list `l` is the vertex list of a cycle for the relation `r`.
* `Erdos64.HasUCycle V σ`: the diagram has a cycle with its length in `U`.
* `Erdos64.rot V σ c`: the diagram after a rotation by `c` positions.
* `Erdos64.Cons V σ`: the arithmetic conditions that a diagram with no `U`-cycle satisfies.
* `Erdos64.Setting V m t σ`: the assumptions of the proof of Theorem H.
-/

@[expose] public section

namespace Erdos64

universe u

/-- `(i + c) mod V` for `i < V` and `c ≤ V`, written with no `%`. -/
def addMod (V i c : Nat) : Nat := if i + c < V then i + c else i + c - V

/-- A chord diagram on the cycle `0, 1, …, V - 1`. The value `σ i` is the other end of the chord at
`i`. The equation `σ i = i` says that `i` has no chord. A chord is not an edge of the cycle. -/
structure IsDiagram (V : Nat) (σ : Nat → Nat) : Prop where
  /-- `σ` maps positions to positions. -/
  lt : ∀ i, i < V → σ i < V
  /-- `σ` is an involution. -/
  invol : ∀ i, i < V → σ (σ i) = i
  /-- No chord joins `i` and `i + 1`. -/
  simple : ∀ i, i < V → σ i ≠ i + 1
  /-- No chord joins `0` and `V - 1`. -/
  wrap : σ 0 ≠ V - 1

/-- The diagram after a rotation: position `i` of the new diagram is position `i + c` of the old
diagram. -/
def rot (V : Nat) (σ : Nat → Nat) (c : Nat) (i : Nat) : Nat :=
  addMod V (σ (addMod V i c)) (V - c)

/-- Adjacency in the diagram: an edge of the cycle `0, 1, …, V - 1`, or a chord. -/
def DAdj (V : Nat) (σ : Nat → Nat) (i j : Nat) : Prop :=
  i < V ∧ j < V ∧
    (j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j + 1 = V) ∨ (j = 0 ∧ i + 1 = V) ∨ (σ i = j ∧ i ≠ j))

/-- Each two consecutive entries of the list are related by `r`. -/
def IsPath {α : Type u} (r : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => r a b ∧ IsPath r (b :: l)

/-- The list `l` is the vertex list of a cycle for the relation `r`: at least 3 entries, no entry
twice, consecutive entries related, and the last entry related to the first entry. -/
def IsCyc {α : Type u} (r : α → α → Prop) (l : List α) : Prop :=
  3 ≤ l.length ∧ l.Nodup ∧ IsPath r l ∧
    ∀ a b, l.head? = some a → l.getLast? = some b → r b a

/-- The diagram has a cycle with its length in `U`. -/
def HasUCycle (V : Nat) (σ : Nat → Nat) : Prop :=
  ∃ l, IsCyc (DAdj V σ) l ∧ InU l.length

/-- The total weight of the arcs with their left ends in `S`. The arc from `p` to `σ p` has the
weight `σ p - p - 1`. -/
def wsum (σ : Nat → Nat) (S : List Nat) : Nat := (S.map fun p => σ p - p - 1).sum

/-- The arithmetic conditions that a diagram with no `U`-cycle satisfies. Each field is one family
of cycles of the diagram. -/
structure Cons (V : Nat) (σ : Nat → Nat) : Prop where
  /-- One chord `x, y`: the cycles of lengths `y - x + 1` and `V - (y - x) + 1`. -/
  one : ∀ x y, x < y → y < V → σ x = y → ¬ InU (y - x + 1) ∧ ¬ InU (V - (y - x) + 1)
  /-- Two chords `w, y` and `x, z` that cross. -/
  cross : ∀ w x y z, w < x → x < y → y < z → z < V → σ w = y → σ x = z →
    ¬ InU (x - w + (z - y) + 2) ∧ ¬ InU (y - x + (V - (z - w)) + 2)
  /-- Two chords `w, z` and `x, y`, one inside the other. -/
  nest : ∀ w x y z, w < x → x < y → y < z → z < V → σ w = z → σ x = y →
    ¬ InU (x - w + (z - y) + 2)
  /-- Two chords `w, x` and `y, z`, side by side. -/
  side : ∀ w x y z, w < x → x < y → y < z → z < V → σ w = x → σ y = z →
    ¬ InU (y - x + (V - (z - w)) + 2)
  /-- Pairwise disjoint arcs with left ends in `S`: the cycle that uses each of these chords in the
  place of its arc. -/
  multi : ∀ S : List Nat, (∀ p, p ∈ S → p < σ p ∧ σ p < V) →
    S.Pairwise (fun p p' => σ p < p') → ¬ InU (V - wsum σ S)

/-- The position `x` is in a short arc. A short arc is the smaller side of a chord, with at most
`t` edges. The second case is a short arc that contains the edge from `V - 1` to `0`. -/
def shortCov (V : Nat) (σ : Nat → Nat) (t x : Nat) : Bool :=
  (List.range V).any fun p => decide (p < σ p ∧
    ((σ p - p ≤ t ∧ p ≤ x ∧ x ≤ σ p) ∨ (V - (σ p - p) ≤ t ∧ (x ≤ p ∨ σ p ≤ x))))

/-- A chord whose ends have the distance `d` is long (for the length `V = m + t`). -/
def IsLongLen (V m t d : Nat) : Prop :=
  m + t ≤ 2 * cZone m - 4 ∧ V ≤ 2 * d + twoW m t ∧ 2 * d ≤ V + twoW m t

instance (V m t d : Nat) : Decidable (IsLongLen V m t d) := by
  unfold IsLongLen
  exact inferInstance

/-- The position `x` is an end of a long chord. -/
def isLongEnd (V : Nat) (σ : Nat → Nat) (m t x : Nat) : Bool :=
  decide (σ x ≠ x ∧ IsLongLen V m t (σ x - x + (x - σ x)))

/-- The assumptions of the proof of Theorem H: the length `V = m + t` is in a gap (`m` is a power
of `2`, `m ≥ 8`, `1 ≤ t`, `3 t + 1 ≤ m`), and each rotation of the diagram satisfies `Cons`. -/
structure Setting (V m t : Nat) (σ : Nat → Nat) : Prop where
  /-- The length of the cycle. -/
  hV : V = m + t
  /-- `m` is a power of `2`, and `m ≥ 8`. -/
  hm : ∃ j, 3 ≤ j ∧ m = 2 ^ j
  /-- `V` is larger than `m`. -/
  ht : 1 ≤ t
  /-- `V` is in the gap. -/
  hmt : 3 * t + 1 ≤ m
  /-- The diagram. -/
  diag : IsDiagram V σ
  /-- Each rotation has no `U`-cycle (arithmetic form). -/
  cons : ∀ c, c < V → Cons V (rot V σ c)

end Erdos64
