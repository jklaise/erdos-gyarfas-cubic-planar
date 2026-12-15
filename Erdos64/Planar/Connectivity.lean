/-
Erdős Problem 64 for cubic planar graphs: vertex cuts of 3-regular 3-edge-connected graphs.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Data.Set.Card

/-!
# Vertex cuts of `3`-regular `3`-edge-connected graphs

In a `3`-regular graph that stays connected after the deletion of any two edges, the deletion of
any two vertices also keeps the other vertices connected. This file proves that fact in the form
that the proof of the Erdős–Gyárfás conjecture for cubic planar graphs uses:

* `Erdos64.Planar.not_reachable_deleteEdges_of_boundary`: if `s` contains each edge from `X` to
  the complement of `X`, then `G.deleteEdges s` has no walk from `X` to the complement.
* `Erdos64.Planar.exists_walk_avoiding_of_isEdgeConnected_three`: in a `3`-regular
  `3`-edge-connected graph, two vertices outside `{a, b}` are joined by a walk that avoids `a`
  and `b`.

Proof of the second statement: let `D` and `D'` be the sets of vertices that `y` and `y'` reach
without `a` and `b`. If they are different, each has at least `3` edges to `{a, b}`, so all six
edges at `a` and `b` go to `D ∪ D'`. With `k` the number of edges from `a` to `D`, the set
`D ∪ {b}` has `2k` outgoing edges and `D ∪ {a}` has `6 - 2k`; one of these numbers is at most `2`.
-/

@[expose] public section

namespace Erdos64.Planar

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- If `s` contains each edge of `G` from a vertex of `X` to a vertex outside `X`, then
`G.deleteEdges s` has no walk from a vertex of `X` to a vertex outside `X`. -/
theorem not_reachable_deleteEdges_of_boundary {X : Set V} {s : Set (Sym2 V)}
    (hs : ∀ u v, G.Adj u v → u ∈ X → v ∉ X → s(u, v) ∈ s) {y y' : V} (hy : y ∈ X)
    (hy' : y' ∉ X) : ¬ (G.deleteEdges s).Reachable y y' := by
  rintro ⟨p⟩
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart X hy hy'
  have hadj := d.adj
  rw [deleteEdges_adj] at hadj
  exact hadj.2 (hs _ _ hadj.1 hd1 hd2)

/-- A walk that avoids `a` and `b`, extended by one edge to a vertex other than `a` and `b`, still
avoids `a` and `b`. -/
theorem avoid_concat {a b y z w : V} {p : G.Walk y z} (hp : ∀ x ∈ p.support, x ≠ a ∧ x ≠ b)
    (h : G.Adj z w) (hwa : w ≠ a) (hwb : w ≠ b) :
    ∀ x ∈ (p.concat h).support, x ≠ a ∧ x ≠ b := by
  intro x hx
  simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hp x hx
  · exact ⟨hwa, hwb⟩

/-- Two walks that avoid `a` and `b` and end at the same vertex give a walk between their starts
that avoids `a` and `b`. -/
theorem avoid_append_reverse {a b y y' z : V} {p : G.Walk y z} {q : G.Walk y' z}
    (hp : ∀ x ∈ p.support, x ≠ a ∧ x ≠ b) (hq : ∀ x ∈ q.support, x ≠ a ∧ x ≠ b) :
    ∀ x ∈ (p.append q.reverse).support, x ≠ a ∧ x ≠ b := by
  intro x hx
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hx
  rcases hx with hx | hx
  · exact hp x hx
  · exact hq x hx

/-- A `3`-edge-connected graph has no set `X` with a vertex inside, a vertex outside, and at most
two edges from `X` to its complement. -/
theorem false_of_boundary_card_le_two (h3 : G.IsEdgeConnected 3) {X : Set V} {S : Finset (Sym2 V)}
    (hS : S.card ≤ 2) (hs : ∀ u v, G.Adj u v → u ∈ X → v ∉ X → s(u, v) ∈ S) {y y' : V}
    (hy : y ∈ X) (hy' : y' ∉ X) : False := by
  have hlt : (S : Set (Sym2 V)).encard < 3 := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast Nat.lt_of_le_of_lt hS (by omega)
  exact not_reachable_deleteEdges_of_boundary (s := (S : Set (Sym2 V))) (by exact_mod_cast hs)
    hy hy' (h3 y y' hlt)

variable [Fintype V] [DecidableRel G.Adj]

/-- In a `3`-regular `3`-edge-connected graph, two vertices outside `{a, b}` are joined by a walk
that avoids `a` and `b`. -/
theorem exists_walk_avoiding_of_isEdgeConnected_three (hreg : G.IsRegularOfDegree 3)
    (h3 : G.IsEdgeConnected 3) {a b y y' : V} (hya : y ≠ a) (hyb : y ≠ b) (hy'a : y' ≠ a)
    (hy'b : y' ≠ b) : ∃ p : G.Walk y y', ∀ z ∈ p.support, z ≠ a ∧ z ≠ b := by
  classical
  by_contra hcon
  -- the vertices that `y` and `y'` reach without `a` and `b`
  let D : Finset V :=
    Finset.univ.filter fun z => ∃ p : G.Walk y z, ∀ w ∈ p.support, w ≠ a ∧ w ≠ b
  let D' : Finset V :=
    Finset.univ.filter fun z => ∃ p : G.Walk y' z, ∀ w ∈ p.support, w ≠ a ∧ w ≠ b
  have memD : ∀ z, z ∈ D ↔ ∃ p : G.Walk y z, ∀ w ∈ p.support, w ≠ a ∧ w ≠ b := by
    intro z; simp [D]
  have memD' : ∀ z, z ∈ D' ↔ ∃ p : G.Walk y' z, ∀ w ∈ p.support, w ≠ a ∧ w ≠ b := by
    intro z; simp [D']
  have hyD : y ∈ D := (memD y).2 ⟨Walk.nil, by simp [hya, hyb]⟩
  have hy'D' : y' ∈ D' := (memD' y').2 ⟨Walk.nil, by simp [hy'a, hy'b]⟩
  have neD : ∀ z ∈ D, z ≠ a ∧ z ≠ b := by
    intro z hz
    obtain ⟨p, hp⟩ := (memD z).1 hz
    exact hp z p.end_mem_support
  have neD' : ∀ z ∈ D', z ≠ a ∧ z ≠ b := by
    intro z hz
    obtain ⟨p, hp⟩ := (memD' z).1 hz
    exact hp z p.end_mem_support
  have disj : ∀ z ∈ D, z ∉ D' := by
    intro z hz hz'
    obtain ⟨p, hp⟩ := (memD z).1 hz
    obtain ⟨q, hq⟩ := (memD' z).1 hz'
    exact hcon ⟨p.append q.reverse, avoid_append_reverse hp hq⟩
  -- an edge out of `D` (or `D'`) ends at `a` or `b`
  have outD : ∀ u v, G.Adj u v → u ∈ D → v ∉ D → v = a ∨ v = b := by
    intro u v huv hu hv
    by_contra hab
    rw [not_or] at hab
    obtain ⟨p, hp⟩ := (memD u).1 hu
    exact hv ((memD v).2 ⟨p.concat huv, avoid_concat hp huv hab.1 hab.2⟩)
  have outD' : ∀ u v, G.Adj u v → u ∈ D' → v ∉ D' → v = a ∨ v = b := by
    intro u v huv hu hv
    by_contra hab
    rw [not_or] at hab
    obtain ⟨p, hp⟩ := (memD' u).1 hu
    exact hv ((memD' v).2 ⟨p.concat huv, avoid_concat hp huv hab.1 hab.2⟩)
  -- the neighbours of `a` and `b` in `D` and `D'`
  let A1 := (G.neighborFinset a).filter (· ∈ D)
  let B1 := (G.neighborFinset b).filter (· ∈ D)
  let A2 := (G.neighborFinset a).filter (· ∈ D')
  let B2 := (G.neighborFinset b).filter (· ∈ D')
  have hNa : (G.neighborFinset a).card = 3 := by rw [card_neighborFinset_eq_degree, hreg a]
  have hNb : (G.neighborFinset b).card = 3 := by rw [card_neighborFinset_eq_degree, hreg b]
  have hA12 : A1.card + A2.card ≤ 3 := by
    rw [← Finset.card_union_of_disjoint]
    · rw [← hNa]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact disj z (Finset.mem_filter.1 hz1).2 (Finset.mem_filter.1 hz2).2
  have hB12 : B1.card + B2.card ≤ 3 := by
    rw [← Finset.card_union_of_disjoint]
    · rw [← hNb]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact disj z (Finset.mem_filter.1 hz1).2 (Finset.mem_filter.1 hz2).2
  -- membership in the neighbour sets
  have memA1 : ∀ z, z ∈ A1 ↔ G.Adj a z ∧ z ∈ D := by intro z; simp [A1]
  have memB1 : ∀ z, z ∈ B1 ↔ G.Adj b z ∧ z ∈ D := by intro z; simp [B1]
  have memA2 : ∀ z, z ∈ A2 ↔ G.Adj a z ∧ z ∈ D' := by intro z; simp [A2]
  have memB2 : ∀ z, z ∈ B2 ↔ G.Adj b z ∧ z ∈ D' := by intro z; simp [B2]
  have hy'D : y' ∉ D := fun h => disj y' h hy'D'
  have hyD' : y ∉ D' := disj y hyD
  -- at least three edges leave `D`, and at least three leave `D'`
  have hD3 : 3 ≤ A1.card + B1.card := by
    by_contra hlt
    rw [not_le] at hlt
    refine false_of_boundary_card_le_two h3 (X := (D : Set V))
      (S := A1.image (fun z => s(a, z)) ∪ B1.image (fun z => s(b, z))) ?_ ?_
      (Finset.mem_coe.2 hyD) (by simpa using hy'D)
    · exact (Finset.card_union_le _ _).trans
        (Nat.le_of_lt_succ (Nat.lt_of_le_of_lt (Nat.add_le_add Finset.card_image_le
          Finset.card_image_le) hlt))
    · intro u v huv hu hv
      rw [Finset.mem_coe] at hu hv
      rcases outD u v huv hu hv with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨u, (memA1 u).2 ⟨huv.symm, hu⟩,
          Sym2.eq_swap⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, (memB1 u).2 ⟨huv.symm, hu⟩,
          Sym2.eq_swap⟩)
  have hD'3 : 3 ≤ A2.card + B2.card := by
    by_contra hlt
    rw [not_le] at hlt
    refine false_of_boundary_card_le_two h3 (X := (D' : Set V))
      (S := A2.image (fun z => s(a, z)) ∪ B2.image (fun z => s(b, z))) ?_ ?_
      (Finset.mem_coe.2 hy'D') (by simpa using hyD')
    · exact (Finset.card_union_le _ _).trans
        (Nat.le_of_lt_succ (Nat.lt_of_le_of_lt (Nat.add_le_add Finset.card_image_le
          Finset.card_image_le) hlt))
    · intro u v huv hu hv
      rw [Finset.mem_coe] at hu hv
      rcases outD' u v huv hu hv with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨u, (memA2 u).2 ⟨huv.symm, hu⟩,
          Sym2.eq_swap⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, (memB2 u).2 ⟨huv.symm, hu⟩,
          Sym2.eq_swap⟩)
  -- the case `a = b`
  by_cases hab : a = b
  · subst hab
    have e1 : B1.card = A1.card := rfl
    have e2 : B2.card = A2.card := rfl
    omega
  -- all neighbours of `a` and of `b` lie in `D ∪ D'`
  have hcard : A1.card + A2.card = 3 ∧ B1.card + B2.card = 3 := by omega
  have nbA : ∀ z, G.Adj a z → z ∈ D ∨ z ∈ D' := by
    have hsub : A1 ∪ A2 = G.neighborFinset a := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      · rw [hNa, Finset.card_union_of_disjoint]
        · omega
        · rw [Finset.disjoint_left]
          intro z hz1 hz2
          exact disj z (Finset.mem_filter.1 hz1).2 (Finset.mem_filter.1 hz2).2
    intro z hz
    have hz' : z ∈ A1 ∪ A2 := by rw [hsub]; simpa using hz
    rcases Finset.mem_union.1 hz' with h | h
    · exact Or.inl ((memA1 z).1 h).2
    · exact Or.inr ((memA2 z).1 h).2
  have nbB : ∀ z, G.Adj b z → z ∈ D ∨ z ∈ D' := by
    have hsub : B1 ∪ B2 = G.neighborFinset b := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      · rw [hNb, Finset.card_union_of_disjoint]
        · omega
        · rw [Finset.disjoint_left]
          intro z hz1 hz2
          exact disj z (Finset.mem_filter.1 hz1).2 (Finset.mem_filter.1 hz2).2
    intro z hz
    have hz' : z ∈ B1 ∪ B2 := by rw [hsub]; simpa using hz
    rcases Finset.mem_union.1 hz' with h | h
    · exact Or.inl ((memB1 z).1 h).2
    · exact Or.inr ((memB2 z).1 h).2
  by_cases hk : A1.card ≤ 1
  · -- the set `D ∪ {b}` has at most `2 * A1.card ≤ 2` outgoing edges
    refine false_of_boundary_card_le_two h3 (y' := y') (X := (D : Set V) ∪ {b})
      (S := A1.image (fun z => s(a, z)) ∪ B2.image (fun z => s(b, z))) ?_ ?_
      (Or.inl (Finset.mem_coe.2 hyD)) ?_
    · have := Finset.card_union_le (A1.image (fun z => s(a, z))) (B2.image (fun z => s(b, z)))
      have h1 : (A1.image (fun z => s(a, z))).card ≤ A1.card := Finset.card_image_le
      have h2 : (B2.image (fun z => s(b, z))).card ≤ B2.card := Finset.card_image_le
      omega
    · intro u v huv hu hv
      simp only [Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff, not_or] at hu hv
      rcases hu with hu | rfl
      · rcases outD u v huv hu hv.1 with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨u, (memA1 u).2 ⟨huv.symm, hu⟩,
            Sym2.eq_swap⟩)
        · exact absurd rfl hv.2
      · rcases nbB v huv with h | h
        · exact absurd h hv.1
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨v, (memB2 v).2 ⟨huv, h⟩, rfl⟩)
    · simp only [Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff, not_or]
      exact ⟨hy'D, hy'b⟩
  · -- the set `D ∪ {a}` has at most `6 - 2 * A1.card ≤ 2` outgoing edges
    refine false_of_boundary_card_le_two h3 (y' := y') (X := (D : Set V) ∪ {a})
      (S := B1.image (fun z => s(b, z)) ∪ A2.image (fun z => s(a, z))) ?_ ?_
      (Or.inl (Finset.mem_coe.2 hyD)) ?_
    · have := Finset.card_union_le (B1.image (fun z => s(b, z))) (A2.image (fun z => s(a, z)))
      have h1 : (B1.image (fun z => s(b, z))).card ≤ B1.card := Finset.card_image_le
      have h2 : (A2.image (fun z => s(a, z))).card ≤ A2.card := Finset.card_image_le
      omega
    · intro u v huv hu hv
      simp only [Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff, not_or] at hu hv
      rcases hu with hu | rfl
      · rcases outD u v huv hu hv.1 with rfl | rfl
        · exact absurd rfl hv.2
        · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨u, (memB1 u).2 ⟨huv.symm, hu⟩,
            Sym2.eq_swap⟩)
      · rcases nbA v huv with h | h
        · exact absurd h hv.1
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨v, (memA2 v).2 ⟨huv, h⟩, rfl⟩)
    · simp only [Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff, not_or]
      exact ⟨hy'D, hy'a⟩

end Erdos64.Planar
