/-
Erdős Problem 64 for cubic planar graphs: the certificate tables of [HK] items 2.14 and 2.15, checked
in Lean on the abstract graphs (track H2b3; blueprint `BLUEPRINT_HK_S2_2026-11-29.md`, items 2.14, 2.15).
-/
module

@[expose] public section

namespace Erdos64.Planar.HK.S2.Tables

/-!
# The abstract tables of 2.14 and 2.15

Labels are natural numbers: `x i ↦ i - 1`, `y i ↦ 4 + i`, `p^j_k ↦ 10 + 2 (j - 1) + (k - 1)`
(blueprint indices `i, j ∈ {1..5}`, `k ∈ {1, 2}`). The graph `S′` (2.14) has the `22` edges of
S2.2C with `J = {2,3,4,5}`; the graph `S` (2.15) has the `25` edges with `J = {1,…,5}`.

Each table row `(v, l, A)` says: `A` is a path of the graph from `v` to the base label, of `λ = |A| - 1`
edges, and `l + λ ∈ {4, 8, 16}`. A row is a cycle certificate: the path `P` of length `l` of the
face `g` (or `f_1`) and `A` close to a cycle of length `l + λ`, which contradicts `noU7`. Here we check
only the abstract part (adjacency, distinctness, endpoints, lengths), which is the step the tables carry.
-/

/-- The edges of `S′` (2.14): `x i x i+1`, `x i y i`, and for `j = 2..5` the path `y j, p^j_1, p^j_2, y j+1`. -/
def edgesSp : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (6, 12), (12, 13), (13, 7), (7, 14), (14, 15), (15, 8), (8, 16), (16, 17), (17, 9), (9, 18), (18, 19), (19, 5)]

/-- The edges of `S` (2.15): as `S′` with `j = 1..5`. -/
def edgesS : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (5, 10), (10, 11), (11, 6), (6, 12), (12, 13), (13, 7), (7, 14), (14, 15), (15, 8), (8, 16), (16, 17), (17, 9), (9, 18), (18, 19), (19, 5)]

/-- Adjacency in a graph given by its edge list. -/
def adjE (E : List (Nat × Nat)) (a b : Nat) : Bool :=
  E.any fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a)

/-- A list of labels is a walk of the graph (consecutive labels adjacent). -/
def walkE (E : List (Nat × Nat)) : List Nat → Bool
  | a :: b :: l => adjE E a b && walkE E (b :: l)
  | _ => true

/-- The row check: `A` starts at `v`, ends at the base `base`, is a walk without repeated labels, has
at least two edges, and `l + (|A| - 1) ∈ {4, 8, 16}`. -/
def rowOK (E : List (Nat × Nat)) (base : Nat) (r : Nat × Nat × List Nat) : Bool :=
  r.2.2.head? == some r.1 && r.2.2.getLast? == some base && walkE E r.2.2 &&
    decide r.2.2.Nodup && decide (2 ≤ r.2.2.length) &&
    [4, 8, 16].contains (r.2.1 + (r.2.2.length - 1))

/-- The key `(v, l)` is covered by a row of the table. -/
def covered (T : List (Nat × Nat × List Nat)) (k : Nat × Nat) : Bool :=
  T.any fun r => r.1 == k.1 && r.2.1 == k.2

/-- The table of 2.14 (28 rows), labels of `S′`, base `y 1 ↦ 5`. -/
def table214 : List (Nat × Nat × List Nat) :=
  [(14, 1, [14, 15, 8, 3, 2, 1, 0, 5]),
    (14, 2, [14, 15, 8, 3, 4, 0, 5]),
    (14, 3, [14, 7, 2, 1, 0, 5]),
    (14, 4, [14, 7, 13, 12, 6, 1, 2, 3, 4, 9, 18, 19, 5]),
    (14, 5, [14, 15, 8, 16, 17, 9, 4, 3, 2, 1, 0, 5]),
    (15, 1, [15, 14, 7, 2, 3, 4, 0, 5]),
    (15, 2, [15, 14, 7, 2, 1, 0, 5]),
    (15, 3, [15, 8, 3, 4, 0, 5]),
    (15, 4, [15, 14, 7, 13, 12, 6, 1, 0, 4, 9, 18, 19, 5]),
    (15, 5, [15, 14, 7, 13, 12, 6, 1, 2, 3, 4, 0, 5]),
    (16, 1, [16, 8, 3, 4, 9, 18, 19, 5]),
    (16, 2, [16, 8, 3, 2, 1, 0, 5]),
    (16, 3, [16, 17, 9, 18, 19, 5]),
    (16, 4, [16, 17, 9, 4, 3, 2, 7, 13, 12, 6, 1, 0, 5]),
    (16, 5, [16, 8, 15, 14, 7, 2, 3, 4, 9, 18, 19, 5]),
    (17, 1, [17, 16, 8, 3, 2, 1, 0, 5]),
    (17, 2, [17, 16, 8, 3, 4, 0, 5]),
    (17, 3, [17, 16, 8, 15, 14, 7, 2, 1, 0, 4, 9, 18, 19, 5]),
    (17, 4, [17, 9, 18, 19, 5]),
    (17, 5, [17, 16, 8, 15, 14, 7, 13, 12, 6, 1, 0, 5]),
    (6, 4, [6, 12, 13, 7, 14, 15, 8, 16, 17, 9, 18, 19, 5]),
    (6, 5, [6, 1, 0, 5]),
    (6, 6, [6, 12, 13, 7, 14, 15, 8, 3, 4, 0, 5]),
    (8, 1, [8, 15, 14, 7, 2, 1, 0, 5]),
    (8, 2, [8, 16, 17, 9, 18, 19, 5]),
    (8, 3, [8, 3, 2, 1, 0, 5]),
    (8, 4, [8, 3, 4, 0, 5]),
    (8, 5, [8, 15, 14, 7, 2, 1, 0, 4, 9, 18, 19, 5])]

def keys214 : List (Nat × Nat) := [(14, 1), (14, 2), (14, 3), (14, 4), (14, 5), (15, 1), (15, 2), (15, 3), (15, 4), (15, 5), (16, 1), (16, 2), (16, 3), (16, 4), (16, 5), (17, 1), (17, 2), (17, 3), (17, 4), (17, 5), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5), (6, 4), (6, 5), (6, 6)]

theorem table214_rows : table214.all (rowOK edgesSp 5) = true := by decide

theorem table214_cover : keys214.all (covered table214) = true := by decide

end Erdos64.Planar.HK.S2.Tables
