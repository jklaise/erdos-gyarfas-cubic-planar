/-
Erdős Problem 64 for cubic planar graphs: `3`-connected graphs (vertex connectivity), and a `3`-connected
`3`-regular graph is `3`-edge-connected (coordinator, 2026-12-15).
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Mathlib.Tactic.NormNum

/-!
# `3`-connected graphs

* `IsThreeConnected G`: `G` has at least `4` vertices, and `G` stays connected after the deletion of at most two
  vertices: for any vertices `a` and `b`, two vertices that are not `a` or `b` are joined by a walk that avoids
  `a` and `b`.
* `isEdgeConnected_three_of_isThreeConnected`: a `3`-connected `3`-regular graph is `3`-edge-connected.
-/

@[expose] public section

namespace Erdos64.Planar

open SimpleGraph

variable {V : Type*}

/-- `G` is `3`-connected: `G` has at least `4` vertices, and for any vertices `a` and `b`, two vertices that are
not `a` or `b` are joined by a walk that avoids `a` and `b`. So `G` stays connected after the deletion of at most
two vertices. -/
def IsThreeConnected [Fintype V] (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧ ∀ a b u v : V, u ≠ a → u ≠ b → v ≠ a → v ≠ b →
    ∃ p : G.Walk u v, ∀ z ∈ p.support, z ≠ a ∧ z ≠ b

namespace ThreeConnected

variable {G : SimpleGraph V}

/-- An edge of a walk that avoids `a` and `b` is not an element of `Sym2 V` that contains `a` or `b` or that is
not an edge of `G`. -/
theorem ne_of_mem_edges {u v a b : V} {p : G.Walk u v} (hp : ∀ z ∈ p.support, z ≠ a ∧ z ≠ b)
    {e' e : Sym2 V} (he' : e' ∈ p.edges) (he : a ∈ e ∨ b ∈ e ∨ e ∉ G.edgeSet) : e' ≠ e := by
  rintro rfl
  rcases he with h | h | h
  · have h1 : s(a, Sym2.Mem.other h) ∈ p.edges := by rwa [Sym2.other_spec h]
    exact (hp a (p.fst_mem_support_of_mem_edges h1)).1 rfl
  · have h1 : s(b, Sym2.Mem.other h) ∈ p.edges := by rwa [Sym2.other_spec h]
    exact (hp b (p.fst_mem_support_of_mem_edges h1)).2 rfl
  · exact h (p.edges_subset_edgeSet he')

/-- For vertices `u` and `v` and a vertex `c` that is not `u` or `v`: an element of `Sym2 V` has a vertex that is
not `u` or `v` and that is in it or blocks nothing (it is not an edge of `G`), or it is the edge `s(u, v)` of `G`. -/
theorem blocker (u v : V) (hc : ∃ c, c ≠ u ∧ c ≠ v) (e : Sym2 V) :
    (∃ x, x ≠ u ∧ x ≠ v ∧ (x ∈ e ∨ e ∉ G.edgeSet)) ∨ (e = s(u, v) ∧ G.Adj u v) := by
  induction e using Sym2.ind with
  | h x y =>
    by_cases hx : x ≠ u ∧ x ≠ v
    · exact Or.inl ⟨x, hx.1, hx.2, Or.inl (Sym2.mem_mk_left x y)⟩
    by_cases hy : y ≠ u ∧ y ≠ v
    · exact Or.inl ⟨y, hy.1, hy.2, Or.inl (Sym2.mem_mk_right x y)⟩
    by_cases hadj : G.Adj x y
    · right
      have hxy : x ≠ y := G.ne_of_adj hadj
      push Not at hx hy
      by_cases hxu : x = u
      · subst hxu
        have hyv : y = v := hy (fun h => hxy h.symm)
        subst hyv
        exact ⟨rfl, hadj⟩
      · have hxv : x = v := hx hxu
        subst hxv
        have hyu : y = u := by
          by_contra hyu
          exact hxy (hy hyu).symm
        subst hyu
        exact ⟨Sym2.eq_swap, hadj.symm⟩
    · obtain ⟨c, hcu, hcv⟩ := hc
      exact Or.inl ⟨c, hcu, hcv, Or.inr fun h => hadj ((G.mem_edgeSet).1 h)⟩

/-- The easy case: each of `e` and `f` contains a vertex that is not `u` or `v`, or is not an edge of `G`. -/
theorem easy [Fintype V] (h3 : IsThreeConnected G) {u v : V} {e f : Sym2 V}
    (ha : ∃ a, a ≠ u ∧ a ≠ v ∧ (a ∈ e ∨ e ∉ G.edgeSet))
    (hb : ∃ b, b ≠ u ∧ b ≠ v ∧ (b ∈ f ∨ f ∉ G.edgeSet)) :
    ∃ p : G.Walk u v, ∀ e' ∈ p.edges, e' ≠ e ∧ e' ≠ f := by
  obtain ⟨a, hau, hav, hae⟩ := ha
  obtain ⟨b, hbu, hbv, hbf⟩ := hb
  obtain ⟨p, hp⟩ := h3.2 a b u v hau.symm hbu.symm hav.symm hbv.symm
  refine ⟨p, fun e' he' => ⟨ne_of_mem_edges hp he' ?_, ne_of_mem_edges hp he' ?_⟩⟩
  · rcases hae with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rcases hbf with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- The hard case: `e` is the edge `s(u, v)` of `G`. The walk goes from `u` to a neighbour `w ≠ v` of `u` that `f`
does not spoil, and then from `w` to `v` around `u` and a vertex of `f`. -/
theorem hard [Fintype V] [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (h3 : IsThreeConnected G)
    {u v : V} (huv : G.Adj u v) (f : Sym2 V) :
    ∃ p : G.Walk u v, ∀ e' ∈ p.edges, e' ≠ s(u, v) ∧ e' ≠ f := by
  classical
  -- the two other neighbours of `u`
  have hcard : ((G.neighborFinset u).erase v).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).2 huv), G.card_neighborFinset_eq_degree,
      hreg u]
  obtain ⟨w₁, w₂, hw12, hN⟩ := Finset.card_eq_two.1 hcard
  have hw₁ : w₁ ∈ (G.neighborFinset u).erase v := by rw [hN]; simp
  have hw₂ : w₂ ∈ (G.neighborFinset u).erase v := by rw [hN]; simp
  simp only [Finset.mem_erase, mem_neighborFinset] at hw₁ hw₂
  -- `f` spoils at most one of them
  have spoil : ¬ (s(u, w₁) = f ∨ f = s(w₁, v)) ∨ ¬ (s(u, w₂) = f ∨ f = s(w₂, v)) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1 | h1, h2 | h2⟩ := hcon
    · rcases Sym2.eq_iff.1 (h1.trans h2.symm) with ⟨-, h⟩ | ⟨h, -⟩
      · exact hw12 h
      · exact (G.ne_of_adj hw₂.2) h
    · rcases Sym2.eq_iff.1 (h1.trans h2) with ⟨h, -⟩ | ⟨h, -⟩
      · exact (G.ne_of_adj hw₂.2) h
      · exact (G.ne_of_adj huv) h
    · rcases Sym2.eq_iff.1 (h2.trans h1) with ⟨h, -⟩ | ⟨h, -⟩
      · exact (G.ne_of_adj hw₁.2) h
      · exact (G.ne_of_adj huv) h
    · rcases Sym2.eq_iff.1 (h1.symm.trans h2) with ⟨h, -⟩ | ⟨h, -⟩
      · exact hw12 h
      · exact hw₁.1 h
  obtain ⟨w, hwv, huw, hf1, hf2⟩ : ∃ w, w ≠ v ∧ G.Adj u w ∧ s(u, w) ≠ f ∧ f ≠ s(w, v) := by
    rcases spoil with h | h
    · push Not at h
      exact ⟨w₁, hw₁.1, hw₁.2, h.1, h.2⟩
    · push Not at h
      exact ⟨w₂, hw₂.1, hw₂.2, h.1, h.2⟩
  -- a vertex of `f` (or a vertex that blocks nothing) that is not `w` or `v`
  obtain ⟨b, hbw, hbv, hbf⟩ : ∃ b, b ≠ w ∧ b ≠ v ∧ (b ∈ f ∨ f ∉ G.edgeSet) := by
    rcases blocker (G := G) w v ⟨u, G.ne_of_adj huw, G.ne_of_adj huv⟩ f with h | ⟨h, -⟩
    · exact h
    · exact absurd h hf2
  obtain ⟨q, hq⟩ := h3.2 u b w v (G.ne_of_adj huw).symm hbw.symm (G.ne_of_adj huv).symm hbv.symm
  refine ⟨Walk.cons huw q, fun e' he' => ?_⟩
  rw [Walk.edges_cons, List.mem_cons] at he'
  rcases he' with rfl | he'
  · refine ⟨fun h => ?_, hf1⟩
    rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩
    · exact hwv h
    · exact (G.ne_of_adj huv) h
  · refine ⟨ne_of_mem_edges hq he' (Or.inl (Sym2.mem_mk_left u v)), ne_of_mem_edges hq he' ?_⟩
    rcases hbf with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end ThreeConnected

open ThreeConnected in
/-- **A `3`-connected `3`-regular graph is `3`-edge-connected.** -/
theorem isEdgeConnected_three_of_isThreeConnected [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (h3 : IsThreeConnected G) : G.IsEdgeConnected 3 := by
  classical
  intro u v
  have h21 : (3 : ℕ∞) = 2 + 1 := by norm_num
  rw [h21, isEdgeReachable_add_one (by norm_num)]
  intro e
  rw [isEdgeReachable_two]
  intro f
  rw [deleteEdges_deleteEdges]
  by_cases huv : u = v
  · subst huv
    exact Reachable.refl _
  -- a vertex that is not `u` or `v`
  have hc : ∃ c, c ≠ u ∧ c ≠ v := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset V) ⊆ {u, v} := fun x _ => by
      by_cases hxu : x = u
      · simp [hxu]
      · simp [hcon x hxu]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    have h2 : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
    have h4 := h3.1
    omega
  suffices h : ∃ p : G.Walk u v, ∀ e' ∈ p.edges, e' ≠ e ∧ e' ≠ f by
    obtain ⟨p, hp⟩ := h
    exact ⟨p.toDeleteEdges _ fun e' he' => by
      simp only [Set.mem_union, Set.mem_singleton_iff, not_or]
      exact hp e' he'⟩
  rcases blocker (G := G) u v hc e with he | ⟨rfl, hadj⟩
  · rcases blocker (G := G) u v hc f with hf | ⟨rfl, hadj⟩
    · exact easy h3 he hf
    · obtain ⟨p, hp⟩ := hard hreg h3 hadj e
      exact ⟨p, fun e' he' => ⟨(hp e' he').2, (hp e' he').1⟩⟩
  · exact hard hreg h3 hadj f

end Erdos64.Planar

end

#print axioms Erdos64.Planar.isEdgeConnected_three_of_isThreeConnected
