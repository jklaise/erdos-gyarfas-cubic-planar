/-
Erdős Problem 64 for cubic planar graphs: track S3I, the planarity parity rule PAR.
-/
module

public import Erdos64.Planar.HK.Cycles

/-!
# PAR: the bond parity of three shared edges

Let `H : HKData G`. Let `F₁`, `F₂`, `F₃` be three distinct faces. Let `e₁₂` lie on `F₁` and `F₂`,
let `e₁₃` lie on `F₁` and `F₃`, and let `e₂₃` lie on `F₂` and `F₃`. Then each cycle of `G` contains
an even number of the edges `e₁₂`, `e₁₃`, `e₂₃`.

The proof uses the Jordan cut of a cycle (`RotationSystem.exists_faceSet_of_isCycle`). It gives a
set `S` of faces. An edge of the cycle has its two faces on different sides of `S`, and an edge off
the cycle has them on the same side. For three faces, the number of pairs on different sides is
`0` or `2`.

Main results:

* `par_even`: the walk form, as a parity.
* `par_false_of_exactly_one`: a cycle walk that contains exactly one of the three edges is absurd.
* `exists_walk_isCycle_edges`: a cycle list is a cycle walk with the same edges.
* `par_even_isCyc`, `par_false_of_isCyc_exactly_one`: the same two statements for cycle lists.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two distinct faces on the two sides of an edge give a dart with that edge. -/
theorem exists_dart_of_faceEdges (H : HK.HKData G) {F F' : H.ρ.Face} (hne : F ≠ F')
    {e : Sym2 V} (h₁ : e ∈ H.ρ.faceEdges F) (h₂ : e ∈ H.ρ.faceEdges F') :
    ∃ d : G.Dart, d.edge = e ∧ H.ρ.face d = F ∧ H.ρ.face d.symm = F' := by
  obtain ⟨d, hd, hde⟩ : ∃ d ∈ H.ρ.darts F, d.edge = e := Finset.mem_image.1 h₁
  rw [RotationSystem.mem_darts] at hd
  refine ⟨d, hde, hd, ?_⟩
  rw [← hde, H.ρ.mem_faceEdges_iff] at h₂
  rcases h₂ with h | h
  · exact absurd (hd.symm.trans h.symm) hne
  · exact h.symm

/-- **PAR, walk form.** Let `F₁`, `F₂`, `F₃` be distinct faces. Let `e₁₂`, `e₁₃`, `e₂₃` be edges,
with `e_ij` on the faces `F_i` and `F_j`. Each cycle walk of `G` contains an even number of these
three edges. -/
theorem par_even (H : HK.HKData G) {F₁ F₂ F₃ : H.ρ.Face} (h₁₂ : F₁ ≠ F₂) (h₁₃ : F₁ ≠ F₃)
    (h₂₃ : F₂ ≠ F₃) {e₁₂ e₁₃ e₂₃ : Sym2 V}
    (a₁₂ : e₁₂ ∈ H.ρ.faceEdges F₁) (b₁₂ : e₁₂ ∈ H.ρ.faceEdges F₂)
    (a₁₃ : e₁₃ ∈ H.ρ.faceEdges F₁) (b₁₃ : e₁₃ ∈ H.ρ.faceEdges F₃)
    (a₂₃ : e₂₃ ∈ H.ρ.faceEdges F₂) (b₂₃ : e₂₃ ∈ H.ρ.faceEdges F₃)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    ((if e₁₂ ∈ c.edges then 1 else 0) + (if e₁₃ ∈ c.edges then 1 else 0) +
      (if e₂₃ ∈ c.edges then 1 else 0) : ℕ) % 2 = 0 := by
  obtain ⟨S, hS⟩ := H.ρ.exists_faceSet_of_isCycle H.connected H.euler_natCard hc
  obtain ⟨d₁₂, he₁₂, hf₁₂, hg₁₂⟩ := exists_dart_of_faceEdges H h₁₂ a₁₂ b₁₂
  obtain ⟨d₁₃, he₁₃, hf₁₃, hg₁₃⟩ := exists_dart_of_faceEdges H h₁₃ a₁₃ b₁₃
  obtain ⟨d₂₃, he₂₃, hf₂₃, hg₂₃⟩ := exists_dart_of_faceEdges H h₂₃ a₂₃ b₂₃
  have k₁₂ := hS d₁₂
  have k₁₃ := hS d₁₃
  have k₂₃ := hS d₂₃
  rw [he₁₂, hf₁₂, hg₁₂] at k₁₂
  rw [he₁₃, hf₁₃, hg₁₃] at k₁₃
  rw [he₂₃, hf₂₃, hg₂₃] at k₂₃
  by_cases p₁ : F₁ ∈ S <;> by_cases p₂ : F₂ ∈ S <;> by_cases p₃ : F₃ ∈ S <;>
    simp [k₁₂, k₁₃, k₂₃, p₁, p₂, p₃]

/-- **PAR, exactly one.** A cycle walk of `G` cannot contain exactly one of the three edges. -/
theorem par_false_of_exactly_one (H : HK.HKData G) {F₁ F₂ F₃ : H.ρ.Face} (h₁₂ : F₁ ≠ F₂)
    (h₁₃ : F₁ ≠ F₃) (h₂₃ : F₂ ≠ F₃) {e₁₂ e₁₃ e₂₃ : Sym2 V}
    (a₁₂ : e₁₂ ∈ H.ρ.faceEdges F₁) (b₁₂ : e₁₂ ∈ H.ρ.faceEdges F₂)
    (a₁₃ : e₁₃ ∈ H.ρ.faceEdges F₁) (b₁₃ : e₁₃ ∈ H.ρ.faceEdges F₃)
    (a₂₃ : e₂₃ ∈ H.ρ.faceEdges F₂) (b₂₃ : e₂₃ ∈ H.ρ.faceEdges F₃)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (h : (e₁₂ ∈ c.edges ∧ e₁₃ ∉ c.edges ∧ e₂₃ ∉ c.edges) ∨
      (e₁₂ ∉ c.edges ∧ e₁₃ ∈ c.edges ∧ e₂₃ ∉ c.edges) ∨
      (e₁₂ ∉ c.edges ∧ e₁₃ ∉ c.edges ∧ e₂₃ ∈ c.edges)) : False := by
  have hp := par_even H h₁₂ h₁₃ h₂₃ a₁₂ b₁₂ a₁₃ b₁₃ a₂₃ b₂₃ hc
  rcases h with ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩ <;> simp [p, q, r] at hp

/-! ### Cycle lists

A cycle list `l` with `Erdos64.IsCyc G.Adj l` is a cycle walk. Its edges are
`CycleList.cycEdges l`. The lemmas below build the walk and compare the edges. -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The walk of `Walk.ofSupport` on a list has the path edges of the list. -/
theorem edges_ofSupport_eq : ∀ (l : List V) (hne : l ≠ []) (hchain : l.IsChain G.Adj),
    (Walk.ofSupport l hne hchain).edges = CycleList.pathEdges l
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => rfl
  | a :: v :: l, _, hchain => by
    have ih := edges_ofSupport_eq (v :: l) (List.cons_ne_nil v l) hchain.of_cons
    change s(a, v) :: (Walk.ofSupport (v :: l) (List.cons_ne_nil v l) hchain.of_cons).edges = _
    rw [ih, CycleList.pathEdges_cons_cons]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Adding a last vertex to a path adds the pair of the old last vertex and the new one. -/
theorem pathEdges_append_singleton : ∀ (W : List V) (z : V) (hW : W ≠ []),
    CycleList.pathEdges (W ++ [z]) = CycleList.pathEdges W ++ [s(W.getLast hW, z)]
  | [], _, hW => absurd rfl hW
  | [_], _, _ => rfl
  | a :: b :: W, z, _ => by
    have ih := pathEdges_append_singleton (b :: W) z (List.cons_ne_nil b W)
    exact congrArg (fun L => s(a, b) :: L) ih

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A cycle list is a cycle walk. Its edges are the edges of the list, as a membership statement. -/
theorem exists_walk_isCycle_edges {l : List V} (hl : Erdos64.IsCyc G.Adj l) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧
      ∀ e : Sym2 V, e ∈ c.edges ↔ e ∈ CycleList.cycEdges l := by
  obtain ⟨h3, hnd, hpath, hclose⟩ := hl
  have hne : l ≠ [] := by
    rintro rfl
    simp at h3
  have hadj : G.Adj (l.getLast hne) (l.head hne) :=
    hclose _ _ (List.head?_eq_some_head hne) (List.getLast?_eq_some_getLast hne)
  have hchain : l.IsChain G.Adj := Erdos64.isChain_of_isPath hpath
  have hlen : (Walk.ofSupport l hne hchain).length + 1 = l.length := by
    rw [Walk.length_ofSupport]
    omega
  refine ⟨l.getLast hne, Walk.cons hadj (Walk.ofSupport l hne hchain), ?_, ?_⟩
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, ?_⟩
    · rw [Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).mpr
        (Walk.IsPath.mk' (by rw [Walk.support_ofSupport]; exact hnd))
    · rw [Walk.length_cons, hlen]
      exact h3
  · have htake : l.take 1 = [l.head hne] := by
      obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
      rfl
    have hcyc : CycleList.cycEdges l =
        CycleList.pathEdges l ++ [s(l.getLast hne, l.head hne)] := by
      unfold CycleList.cycEdges
      rw [htake, pathEdges_append_singleton l _ hne]
    intro e
    rw [Walk.edges_cons, List.mem_cons, edges_ofSupport_eq, hcyc, List.mem_append,
      List.mem_singleton]
    exact or_comm

/-- **PAR, cycle lists.** A cycle list of `G` contains an even number of the three edges. -/
theorem par_even_isCyc (H : HK.HKData G) {F₁ F₂ F₃ : H.ρ.Face} (h₁₂ : F₁ ≠ F₂)
    (h₁₃ : F₁ ≠ F₃) (h₂₃ : F₂ ≠ F₃) {e₁₂ e₁₃ e₂₃ : Sym2 V}
    (a₁₂ : e₁₂ ∈ H.ρ.faceEdges F₁) (b₁₂ : e₁₂ ∈ H.ρ.faceEdges F₂)
    (a₁₃ : e₁₃ ∈ H.ρ.faceEdges F₁) (b₁₃ : e₁₃ ∈ H.ρ.faceEdges F₃)
    (a₂₃ : e₂₃ ∈ H.ρ.faceEdges F₂) (b₂₃ : e₂₃ ∈ H.ρ.faceEdges F₃)
    {l : List V} (hl : Erdos64.IsCyc G.Adj l) :
    ((if e₁₂ ∈ CycleList.cycEdges l then 1 else 0) + (if e₁₃ ∈ CycleList.cycEdges l then 1 else 0) +
      (if e₂₃ ∈ CycleList.cycEdges l then 1 else 0) : ℕ) % 2 = 0 := by
  obtain ⟨u, c, hc, hmem⟩ := exists_walk_isCycle_edges hl
  simp only [← hmem]
  exact par_even H h₁₂ h₁₃ h₂₃ a₁₂ b₁₂ a₁₃ b₁₃ a₂₃ b₂₃ hc

/-- **PAR, cycle lists, exactly one.** A cycle list of `G` cannot contain exactly one of the three
edges. -/
theorem par_false_of_isCyc_exactly_one (H : HK.HKData G) {F₁ F₂ F₃ : H.ρ.Face} (h₁₂ : F₁ ≠ F₂)
    (h₁₃ : F₁ ≠ F₃) (h₂₃ : F₂ ≠ F₃) {e₁₂ e₁₃ e₂₃ : Sym2 V}
    (a₁₂ : e₁₂ ∈ H.ρ.faceEdges F₁) (b₁₂ : e₁₂ ∈ H.ρ.faceEdges F₂)
    (a₁₃ : e₁₃ ∈ H.ρ.faceEdges F₁) (b₁₃ : e₁₃ ∈ H.ρ.faceEdges F₃)
    (a₂₃ : e₂₃ ∈ H.ρ.faceEdges F₂) (b₂₃ : e₂₃ ∈ H.ρ.faceEdges F₃)
    {l : List V} (hl : Erdos64.IsCyc G.Adj l)
    (h : (e₁₂ ∈ CycleList.cycEdges l ∧ e₁₃ ∉ CycleList.cycEdges l ∧ e₂₃ ∉ CycleList.cycEdges l) ∨
      (e₁₂ ∉ CycleList.cycEdges l ∧ e₁₃ ∈ CycleList.cycEdges l ∧ e₂₃ ∉ CycleList.cycEdges l) ∨
      (e₁₂ ∉ CycleList.cycEdges l ∧ e₁₃ ∉ CycleList.cycEdges l ∧ e₂₃ ∈ CycleList.cycEdges l)) :
    False := by
  obtain ⟨u, c, hc, hmem⟩ := exists_walk_isCycle_edges hl
  simp only [← hmem] at h
  exact par_false_of_exactly_one H h₁₂ h₁₃ h₂₃ a₁₂ b₁₂ a₁₃ b₁₃ a₂₃ b₂₃ hc h

end Erdos64.Planar.HK.S3
