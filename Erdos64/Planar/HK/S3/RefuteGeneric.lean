/-
Erdős Problem 64 for cubic planar graphs: track S3I, generic refutations.
-/
module

public import Erdos64.Planar.HK.Cycles

/-!
# Generic refutations

Each lemma here is a leaf that a decision tree of track S3 can use. The lemmas take the
configuration as data. They do not depend on a cluster type.

* `nbrs_length_le_three`, `four_nbrs_list_false`: a vertex of a cubic graph has at most three
  distinct neighbours. The list form takes the neighbours as a list.
* `edge_not_three_faces`: an edge lies on at most two faces.
* `mem_faceVerts_of_mem_faceEdges`: the two ends of an edge of a face lie on the face.
* `adj_of_mem_faceEdges`: the two ends of an edge of a face are adjacent in `G`.
* `lemma13_false_of_nonedge`: Lemma 1.3 of Heckman and Krakovski, for two common vertices that are
  not joined by an edge on both faces.
* `lemma13_false_of_adjacent_shared`: Lemma 1.3 form. Two faces that share two edges at one vertex
  must share the third edge of the triangle.
* `two_shared_edges_false`: two distinct faces cannot share two edges at one vertex. This form needs
  no Lemma 1.3 and no extra hypothesis.
* `cycle_length_not_U7`: a cycle of `G` whose length is in `U7` is absurd.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- A list of distinct neighbours of a vertex of a cubic graph has at most three entries. -/
theorem nbrs_length_le_three (hreg : G.IsRegularOfDegree 3) (v : V) (L : List V)
    (hL : L.Nodup) (hadj : ∀ x ∈ L, G.Adj v x) : L.length ≤ 3 := by
  classical
  have hsub : L.toFinset ⊆ G.neighborFinset v := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact (G.mem_neighborFinset v x).2 (hadj x hx)
  have h := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hL, SimpleGraph.card_neighborFinset_eq_degree, hreg v] at h
  exact h

omit [DecidableEq V] in
/-- Four distinct neighbours of one vertex of a cubic graph give `False`. -/
theorem four_nbrs_list_false (hreg : G.IsRegularOfDegree 3) (v : V) (L : List V)
    (hL : L.Nodup) (hadj : ∀ x ∈ L, G.Adj v x) (h4 : 4 ≤ L.length) : False := by
  have h := nbrs_length_le_three hreg v L hL hadj
  omega

/-- An edge lies on at most two faces: three distinct faces cannot all contain one edge. -/
theorem edge_not_three_faces (H : HK.HKData G) {F₁ F₂ F₃ : H.ρ.Face} (h₁₂ : F₁ ≠ F₂)
    (h₁₃ : F₁ ≠ F₃) (h₂₃ : F₂ ≠ F₃) {e : Sym2 V} (a : e ∈ H.ρ.faceEdges F₁)
    (b : e ∈ H.ρ.faceEdges F₂) (c : e ∈ H.ρ.faceEdges F₃) : False := by
  obtain ⟨d, hd, hde⟩ : ∃ d ∈ H.ρ.darts F₁, d.edge = e := Finset.mem_image.1 a
  rw [RotationSystem.mem_darts] at hd
  rw [← hde, H.ρ.mem_faceEdges_iff] at b c
  rcases b with b | b <;> rcases c with c | c
  · exact h₁₂ (hd.symm.trans b.symm)
  · exact h₁₂ (hd.symm.trans b.symm)
  · exact h₁₃ (hd.symm.trans c.symm)
  · exact h₂₃ (b.trans c.symm)

/-- The two ends of an edge of a face lie on the face. -/
theorem mem_faceVerts_of_mem_faceEdges (H : HK.HKData G) {f : H.ρ.Face} {x y : V}
    (h : s(x, y) ∈ H.ρ.faceEdges f) : x ∈ H.ρ.faceVerts f ∧ y ∈ H.ρ.faceVerts f := by
  obtain ⟨d, hd, hde⟩ : ∃ d ∈ H.ρ.darts f, d.edge = s(x, y) := Finset.mem_image.1 h
  rw [RotationSystem.mem_darts] at hd
  have hfst := H.ρ.fst_mem_faceVerts d
  have hsnd := H.ρ.snd_mem_faceVerts d
  rw [hd] at hfst hsnd
  have hsym : s(d.fst, d.snd) = s(x, y) := hde
  rcases Sym2.eq_iff.1 hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1] at hfst
    rw [h2] at hsnd
    exact ⟨hfst, hsnd⟩
  · rw [h1] at hfst
    rw [h2] at hsnd
    exact ⟨hsnd, hfst⟩

/-- An edge of a face is an edge of `G`: its two ends are adjacent. -/
theorem adj_of_mem_faceEdges (H : HK.HKData G) {f : H.ρ.Face} {x y : V}
    (h : s(x, y) ∈ H.ρ.faceEdges f) : G.Adj x y := by
  obtain ⟨d, -, hde⟩ : ∃ d ∈ H.ρ.darts f, d.edge = s(x, y) := Finset.mem_image.1 h
  have hadj : G.Adj d.fst d.snd := d.adj
  have hsym : s(d.fst, d.snd) = s(x, y) := hde
  rcases Sym2.eq_iff.1 hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]
    exact hadj
  · rw [← h1, ← h2]
    exact hadj.symm

/-- **Lemma 1.3 of Heckman and Krakovski, two common vertices.** Let `f ≠ g` be faces, not both
exceptional. Let `x ≠ y` lie on both faces. Then `s(x, y)` lies on both faces. So a pair of
common vertices with no shared edge between them gives `False`. -/
theorem lemma13_false_of_nonedge (H : HK.HKData G) {f g : H.ρ.Face} (hfg : f ≠ g)
    (hn : f ∉ H.exc ∨ g ∉ H.exc) {x y : V} (hxy : x ≠ y)
    (hxf : x ∈ H.ρ.faceVerts f) (hyf : y ∈ H.ρ.faceVerts f)
    (hxg : x ∈ H.ρ.faceVerts g) (hyg : y ∈ H.ρ.faceVerts g)
    (hno : ¬ (s(x, y) ∈ H.ρ.faceEdges f ∧ s(x, y) ∈ H.ρ.faceEdges g)) : False :=
  hno (H.lemma13 f g hfg hn x y hxy hxf hyf hxg hyg).2

/-- **Lemma 1.3, two shared edges at one vertex.** Let `f ≠ g` be faces, not both exceptional.
Let the edges `s(x, y)` and `s(x, z)` lie on both faces, with `y ≠ z`. Then the edge `s(y, z)` lies
on both faces. So a configuration where it does not gives `False`. -/
theorem lemma13_false_of_adjacent_shared (H : HK.HKData G) {f g : H.ρ.Face} (hfg : f ≠ g)
    (hn : f ∉ H.exc ∨ g ∉ H.exc) {x y z : V} (hyz : y ≠ z)
    (h₁ : s(x, y) ∈ H.ρ.faceEdges f) (h₂ : s(x, y) ∈ H.ρ.faceEdges g)
    (h₃ : s(x, z) ∈ H.ρ.faceEdges f) (h₄ : s(x, z) ∈ H.ρ.faceEdges g)
    (hno : ¬ (s(y, z) ∈ H.ρ.faceEdges f ∧ s(y, z) ∈ H.ρ.faceEdges g)) : False :=
  lemma13_false_of_nonedge H hfg hn hyz (mem_faceVerts_of_mem_faceEdges H h₁).2
    (mem_faceVerts_of_mem_faceEdges H h₃).2 (mem_faceVerts_of_mem_faceEdges H h₂).2
    (mem_faceVerts_of_mem_faceEdges H h₄).2 hno

/-- Propositional helper: two distinct faces cannot both lie in `{A, B}` and in `{B, C}`. -/
theorem contra_of_pairs_BC {α : Type*} {f g A B C : α} (hfg : f ≠ g) (hAB : A ≠ B)
    (hAC : A ≠ C) (hf : f = A ∨ f = B) (hg : g = A ∨ g = B) (hf' : f = B ∨ f = C)
    (hg' : g = B ∨ g = C) : False := by
  rcases hf with h1 | h1 <;> rcases hg with h2 | h2 <;> rcases hf' with h3 | h3 <;>
    rcases hg' with h4 | h4 <;> simp_all

/-- Propositional helper: two distinct faces cannot both lie in `{A, B}` and in `{A, C}`. -/
theorem contra_of_pairs_A {α : Type*} {f g A B C : α} (hfg : f ≠ g) (hBC : B ≠ C)
    (hf : f = A ∨ f = B) (hg : g = A ∨ g = B) (hf' : f = A ∨ f = C) (hg' : g = A ∨ g = C) :
    False := by
  rcases hf with h1 | h1 <;> rcases hg with h2 | h2 <;> rcases hf' with h3 | h3 <;>
    rcases hg' with h4 | h4 <;> simp_all

/-- **Two faces cannot share two edges at one vertex (no Lemma 1.3 needed).** Let `f ≠ g`. Let
`y ≠ z`. The edges `s(x, y)` and `s(x, z)` cannot both lie on `f` and on `g`. The proof uses the
three corner faces at `x`: the faces of `a = (x, y)`, `rot a` and `rot (rot a)`. Each edge at `x`
lies on two of them. The cubic rotation and the tails-distinct property of the faces make the
three corners distinct. -/
theorem two_shared_edges_false (H : HK.HKData G) {f g : H.ρ.Face} (hfg : f ≠ g) {x y z : V}
    (hyz : y ≠ z) (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hfy : s(x, y) ∈ H.ρ.faceEdges f) (hgy : s(x, y) ∈ H.ρ.faceEdges g)
    (hfz : s(x, z) ∈ H.ρ.faceEdges f) (hgz : s(x, z) ∈ H.ρ.faceEdges g) : False := by
  have hreg := H.cubic
  obtain ⟨a, ha⟩ : ∃ a : G.Dart, a = ⟨(x, y), hxy⟩ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : G.Dart, b = ⟨(x, z), hxz⟩ := ⟨_, rfl⟩
  have ha_fst : a.fst = x := by subst ha; rfl
  have hb_fst : b.fst = x := by subst hb; rfl
  have ha_snd : a.snd = y := by subst ha; rfl
  have hb_snd : b.snd = z := by subst hb; rfl
  have ha_edge : a.edge = s(x, y) := by subst ha; rfl
  have hb_edge : b.edge = s(x, z) := by subst hb; rfl
  have hfa := (H.ρ.mem_faceEdges_iff a f).1 (by rw [ha_edge]; exact hfy)
  have hga := (H.ρ.mem_faceEdges_iff a g).1 (by rw [ha_edge]; exact hgy)
  have hfb := (H.ρ.mem_faceEdges_iff b f).1 (by rw [hb_edge]; exact hfz)
  have hgb := (H.ρ.mem_faceEdges_iff b g).1 (by rw [hb_edge]; exact hgz)
  rw [← H.ρ.face_rot a] at hfa hga
  have hC01 : H.ρ.face (H.ρ.rot a) ≠ H.ρ.face a := H.ρ.face_rot_ne hreg a (H.faceCycle _)
  have hC02 : H.ρ.face (H.ρ.rot (H.ρ.rot a)) ≠ H.ρ.face a :=
    H.ρ.face_rot_rot_ne hreg a (H.faceCycle _)
  have hC12 : H.ρ.face (H.ρ.rot (H.ρ.rot a)) ≠ H.ρ.face (H.ρ.rot a) :=
    H.ρ.face_rot_rot_ne_face_rot hreg a (H.faceCycle _)
  rcases H.ρ.eq_or_eq_rot_or_eq_rot_rot hreg a b (hb_fst.trans ha_fst.symm) with hba | hba | hba
  · exact hyz (by rw [← ha_snd, ← hba, hb_snd])
  · rw [hba, ← H.ρ.face_rot (H.ρ.rot a)] at hfb hgb
    exact contra_of_pairs_BC hfg hC01.symm hC02.symm hfa hga hfb hgb
  · rw [hba, ← H.ρ.face_rot (H.ρ.rot (H.ρ.rot a)), H.ρ.rot_rot_rot hreg] at hfb hgb
    exact contra_of_pairs_A hfg hC12.symm hfa hga hfb.symm hgb.symm

/-- A cycle of `G` whose length lies in `U7` is absurd (the `noU7` field of the interface). -/
theorem cycle_length_not_U7 (H : HK.HKData G) {l : List V} (hl : Erdos64.IsCyc G.Adj l)
    (hU : l.length ∈ HK.U7) : False :=
  H.noU7 l hl hU

end Erdos64.Planar.HK.S3
