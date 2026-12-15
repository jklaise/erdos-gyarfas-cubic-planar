/-
Erdős Problem 64 for cubic planar graphs: basic facts about the faces of the Heckman–Krakovski
interface `HKData` (Section 2 of Heckman–Krakovski, facts F2.1–F2.2 of the blueprint).
-/
module

public import Erdos64.Planar.HK.Cycles

/-!
# Basic facts about faces

Two faces are *adjacent* if they share an edge (`HK.HKData.FaceAdj`). This file proves the local
facts of the blueprint `BLUEPRINT_HK_S2_2026-11-29.md` that the items of Section 2 use:

* `RotationSystem.exists_common_edge`: two distinct faces that share a vertex `x` share an edge
  through `x` (the cubic local structure, fact M1).
* `RotationSystem.exists_dart_of_common_edge`: the two faces of a common edge are `face d` and
  `face d.symm` for a dart `d` of that edge.
* `HK.HKData.common_vertex_mem_edge`: for two distinct faces that are not both exceptional, every
  common vertex lies on every common edge (the pair lemma F2.2, from Lemma 1.3).
* `HK.HKData.disjoint_faceVerts_of_not_faceAdj`: faces that are not adjacent are vertex-disjoint.
* `HK.HKData.eq_of_faces_at_vertex`: at a vertex there are three faces; given two of them, the
  third is unique.
* `HK.HKData.exists_touch`, `HK.HKData.item22_three`: [HK] 2.2 (3).
-/

@[expose] public section

namespace Erdos64.Planar

open SimpleGraph Finset

namespace RotationSystem

/-- The two ends of the edge of a dart. -/
theorem mem_edge_iff {V : Type*} {G : SimpleGraph V} (d : G.Dart) (x : V) :
    x ∈ d.edge ↔ x = d.fst ∨ x = d.snd :=
  Sym2.mem_iff

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (ρ : RotationSystem G)

/-- Two distinct faces that contain a vertex `x` share an edge through `x`: the three faces at a
vertex of a cubic graph pairwise share an edge at that vertex (fact M1). -/
theorem exists_common_edge (hreg : G.IsRegularOfDegree 3) {f g : ρ.Face} (hfg : f ≠ g) {x : V}
    (hf : x ∈ ρ.faceVerts f) (hg : x ∈ ρ.faceVerts g) :
    ∃ e : Sym2 V, e ∈ ρ.faceEdges f ∧ e ∈ ρ.faceEdges g ∧ x ∈ e := by
  obtain ⟨d, -, hdx⟩ := Finset.mem_image.1 hf
  have hx : x = d.fst := hdx.symm
  subst hx
  have h1 : ∀ h : ρ.Face, d.edge ∈ ρ.faceEdges h ↔ h = ρ.face d ∨ h = ρ.face (ρ.rot d) := by
    intro h
    rw [ρ.mem_faceEdges_iff, ρ.face_rot]
  have h2 : ∀ h : ρ.Face, (ρ.rot d).edge ∈ ρ.faceEdges h ↔
      h = ρ.face (ρ.rot d) ∨ h = ρ.face (ρ.rot (ρ.rot d)) := by
    intro h
    rw [ρ.mem_faceEdges_iff, ρ.face_rot (ρ.rot d)]
  have h3 : ∀ h : ρ.Face, (ρ.rot (ρ.rot d)).edge ∈ ρ.faceEdges h ↔
      h = ρ.face (ρ.rot (ρ.rot d)) ∨ h = ρ.face d := by
    intro h
    rw [ρ.mem_faceEdges_iff, ρ.face_rot_rot_symm hreg d]
  have hxe1 : d.fst ∈ d.edge := (mem_edge_iff d d.fst).2 (Or.inl rfl)
  have hxe2 : d.fst ∈ (ρ.rot d).edge := (mem_edge_iff _ _).2 (Or.inl (ρ.fst_rot d).symm)
  have hxe3 : d.fst ∈ (ρ.rot (ρ.rot d)).edge :=
    (mem_edge_iff _ _).2 (Or.inl (by rw [ρ.fst_rot, ρ.fst_rot]))
  rcases ρ.face_eq_of_mem_faceVerts hreg d hf with rfl | rfl | rfl <;>
    rcases ρ.face_eq_of_mem_faceVerts hreg d hg with rfl | rfl | rfl
  · exact absurd rfl hfg
  · exact ⟨d.edge, (h1 _).2 (Or.inl rfl), (h1 _).2 (Or.inr rfl), hxe1⟩
  · exact ⟨(ρ.rot (ρ.rot d)).edge, (h3 _).2 (Or.inr rfl), (h3 _).2 (Or.inl rfl), hxe3⟩
  · exact ⟨d.edge, (h1 _).2 (Or.inr rfl), (h1 _).2 (Or.inl rfl), hxe1⟩
  · exact absurd rfl hfg
  · exact ⟨(ρ.rot d).edge, (h2 _).2 (Or.inl rfl), (h2 _).2 (Or.inr rfl), hxe2⟩
  · exact ⟨(ρ.rot (ρ.rot d)).edge, (h3 _).2 (Or.inl rfl), (h3 _).2 (Or.inr rfl), hxe3⟩
  · exact ⟨(ρ.rot d).edge, (h2 _).2 (Or.inr rfl), (h2 _).2 (Or.inl rfl), hxe2⟩
  · exact absurd rfl hfg

/-- The two faces of a common edge `e` of distinct faces `f` and `g` are the faces of a dart `d`
with `d.edge = e`: `f = face d` and `g = face d.symm`. -/
theorem exists_dart_of_common_edge {f g : ρ.Face} (hfg : f ≠ g) {e : Sym2 V}
    (hf : e ∈ ρ.faceEdges f) (hg : e ∈ ρ.faceEdges g) :
    ∃ d : G.Dart, d.edge = e ∧ f = ρ.face d ∧ g = ρ.face d.symm := by
  obtain ⟨d, hdf, hde⟩ := Finset.mem_image.1 hf
  have hfd : f = ρ.face d := (ρ.mem_darts.1 hdf).symm
  obtain ⟨d', hdg, hde'⟩ := Finset.mem_image.1 hg
  have hgd : ρ.face d' = g := ρ.mem_darts.1 hdg
  rcases (dart_edge_eq_iff d' d).1 (hde'.trans hde.symm) with h | h
  · exact (hfg (by rw [← hgd, h, hfd])).elim
  · refine ⟨d, hde, hfd, ?_⟩
    rw [← hgd, h]

/-- Two distinct edges of a face of length `3` have a common vertex. -/
theorem exists_mem_inter_of_faceLen_three {f : ρ.Face} (hf : ρ.faceLen f = 3) {e₁ e₂ : Sym2 V}
    (h₁ : e₁ ∈ ρ.faceEdges f) (h₂ : e₂ ∈ ρ.faceEdges f) (hne : e₁ ≠ e₂) :
    ∃ a : V, a ∈ e₁ ∧ a ∈ e₂ := by
  obtain ⟨d₀, hd₀⟩ := Quotient.exists_rep f
  have hf' : ρ.face d₀ = f := hd₀
  subst hf'
  obtain ⟨i, hi, rfl⟩ := (ρ.mem_faceEdges_iff_exists d₀ e₁).1 h₁
  obtain ⟨j, hj, rfl⟩ := (ρ.mem_faceEdges_iff_exists d₀ e₂).1 h₂
  rw [hf] at hi hj
  have hper : ρ.fvert d₀ 3 = ρ.fvert d₀ 0 := by
    have := ρ.fvert_faceLen d₀
    rwa [hf] at this
  simp only [ρ.edge_fdart] at hne ⊢
  interval_cases i <;> interval_cases j
  · exact absurd rfl hne
  · exact ⟨ρ.fvert d₀ 1, by simp, by simp⟩
  · exact ⟨ρ.fvert d₀ 0, by simp, by simp [hper]⟩
  · exact ⟨ρ.fvert d₀ 1, by simp, by simp⟩
  · exact absurd rfl hne
  · exact ⟨ρ.fvert d₀ 2, by simp, by simp [hper]⟩
  · exact ⟨ρ.fvert d₀ 0, by simp [hper], by simp⟩
  · exact ⟨ρ.fvert d₀ 2, by simp, by simp⟩
  · exact absurd rfl hne

end RotationSystem

namespace HK.HKData

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (H : HKData G)

/-- Two faces are *adjacent* if they share an edge. -/
def FaceAdj (f g : H.ρ.Face) : Prop :=
  ∃ e : Sym2 V, e ∈ H.ρ.faceEdges f ∧ e ∈ H.ρ.faceEdges g

theorem faceAdj_comm {f g : H.ρ.Face} (h : H.FaceAdj f g) : H.FaceAdj g f := by
  obtain ⟨e, h1, h2⟩ := h
  exact ⟨e, h2, h1⟩

/-- Faces that are not adjacent are vertex-disjoint (fact M1). -/
theorem disjoint_faceVerts_of_not_faceAdj {f g : H.ρ.Face} (hfg : f ≠ g)
    (hna : ¬ H.FaceAdj f g) : Disjoint (H.ρ.faceVerts f) (H.ρ.faceVerts g) := by
  rw [Finset.disjoint_left]
  intro x hxf hxg
  obtain ⟨e, he1, he2, -⟩ := H.ρ.exists_common_edge H.cubic hfg hxf hxg
  exact hna ⟨e, he1, he2⟩

/-- The pair lemma (F2.2, from Lemma 1.3): if two distinct faces are not both exceptional, every
common vertex lies on every common edge. -/
theorem common_vertex_mem_edge {f g : H.ρ.Face} (hfg : f ≠ g) (hn : f ∉ H.exc ∨ g ∉ H.exc)
    {e : Sym2 V} (hf : e ∈ H.ρ.faceEdges f) (hg : e ∈ H.ρ.faceEdges g) {x : V}
    (hxf : x ∈ H.ρ.faceVerts f) (hxg : x ∈ H.ρ.faceVerts g) : x ∈ e := by
  obtain ⟨d, rfl, rfl, rfl⟩ := H.ρ.exists_dart_of_common_edge hfg hf hg
  rcases H.common_vertex_two_faces d hn hxf hxg with rfl | rfl
  · exact (RotationSystem.mem_edge_iff d _).2 (Or.inl rfl)
  · exact (RotationSystem.mem_edge_iff d _).2 (Or.inr rfl)

/-- The ends of an edge of a face are vertices of the face. -/
theorem mem_faceVerts_of_mem_faceEdges {f : H.ρ.Face} {e : Sym2 V} (he : e ∈ H.ρ.faceEdges f)
    {x : V} (hx : x ∈ e) : x ∈ H.ρ.faceVerts f := by
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he
  have hf : H.ρ.face d = f := H.ρ.mem_darts.1 hd
  subst hf
  rcases (RotationSystem.mem_edge_iff d x).1 hx with rfl | rfl
  · exact H.ρ.fst_mem_faceVerts d
  · exact H.ρ.snd_mem_faceVerts d

/-- Vertex-disjoint faces are not adjacent. -/
theorem not_faceAdj_of_disjoint {f g : H.ρ.Face}
    (hd : Disjoint (H.ρ.faceVerts f) (H.ρ.faceVerts g)) : ¬ H.FaceAdj f g := by
  rintro ⟨e, he1, he2⟩
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 he1
  have hx : d.fst ∈ d.edge := (RotationSystem.mem_edge_iff d _).2 (Or.inl rfl)
  exact Finset.disjoint_left.1 hd (H.mem_faceVerts_of_mem_faceEdges he1 hx)
    (H.mem_faceVerts_of_mem_faceEdges he2 hx)

/-- Three distinct faces do not share an edge: an edge lies on two faces only. -/
theorem not_three_faces_on_edge {e : Sym2 V} {f g h : H.ρ.Face} (hfg : f ≠ g) (hfh : f ≠ h)
    (hgh : g ≠ h) (hf : e ∈ H.ρ.faceEdges f) (hg : e ∈ H.ρ.faceEdges g)
    (hh : e ∈ H.ρ.faceEdges h) : False := by
  obtain ⟨d, rfl, rfl, rfl⟩ := H.ρ.exists_dart_of_common_edge hfg hf hg
  rcases (H.ρ.mem_faceEdges_iff d h).1 hh with h1 | h1
  · exact hfh h1.symm
  · exact hgh h1.symm

/-- At a vertex `x` there are three faces. If `f₁ ≠ f₂` contain `x`, then two faces `g₁`, `g₂`
containing `x`, each different from `f₁` and `f₂`, are equal. -/
theorem eq_of_faces_at_vertex {x : V} {f₁ f₂ g₁ g₂ : H.ρ.Face} (h₁ : x ∈ H.ρ.faceVerts f₁)
    (h₂ : x ∈ H.ρ.faceVerts f₂) (h12 : f₁ ≠ f₂) (hg₁ : x ∈ H.ρ.faceVerts g₁)
    (hg₂ : x ∈ H.ρ.faceVerts g₂) (hg₁₁ : g₁ ≠ f₁) (hg₁₂ : g₁ ≠ f₂) (hg₂₁ : g₂ ≠ f₁)
    (hg₂₂ : g₂ ≠ f₂) : g₁ = g₂ := by
  obtain ⟨d, -, hdx⟩ := Finset.mem_image.1 h₁
  have hx : x = d.fst := hdx.symm
  subst hx
  rcases H.ρ.face_eq_of_mem_faceVerts H.cubic d h₁ with rfl | rfl | rfl <;>
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic d h₂ with rfl | rfl | rfl <;>
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic d hg₁ with rfl | rfl | rfl <;>
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic d hg₂ with rfl | rfl | rfl <;>
    first
    | rfl
    | exact absurd rfl h12
    | exact absurd rfl hg₁₁
    | exact absurd rfl hg₁₂
    | exact absurd rfl hg₂₁
    | exact absurd rfl hg₂₂

/-- A `3`-face adjacent to two distinct faces `f₁`, `f₂` (not both exceptional, with a common edge
`e₀`) contains a vertex of `e₀`. -/
theorem exists_touch {f₁ f₂ g : H.ρ.Face} {e₀ : Sym2 V} (he₀₁ : e₀ ∈ H.ρ.faceEdges f₁)
    (he₀₂ : e₀ ∈ H.ρ.faceEdges f₂) (h12 : f₁ ≠ f₂) (hn : f₁ ∉ H.exc ∨ f₂ ∉ H.exc)
    (hg3 : H.ρ.faceLen g = 3) (hg1 : g ≠ f₁) (hg2 : g ≠ f₂) (ha : H.FaceAdj g f₁)
    (hb : H.FaceAdj g f₂) : ∃ w : V, w ∈ e₀ ∧ w ∈ H.ρ.faceVerts g := by
  obtain ⟨e₁, he₁g, he₁f⟩ := ha
  obtain ⟨e₂, he₂g, he₂f⟩ := hb
  have hne : e₁ ≠ e₂ := by
    rintro rfl
    exact H.not_three_faces_on_edge h12 hg1.symm hg2.symm he₁f he₂f he₁g
  obtain ⟨a, ha₁, ha₂⟩ := H.ρ.exists_mem_inter_of_faceLen_three hg3 he₁g he₂g hne
  have haf₁ : a ∈ H.ρ.faceVerts f₁ := H.mem_faceVerts_of_mem_faceEdges he₁f ha₁
  have haf₂ : a ∈ H.ρ.faceVerts f₂ := H.mem_faceVerts_of_mem_faceEdges he₂f ha₂
  exact ⟨a, H.common_vertex_mem_edge h12 hn he₀₁ he₀₂ haf₁ haf₂,
    H.mem_faceVerts_of_mem_faceEdges he₁g ha₁⟩

/-- [HK] 2.2 (3), in vertex form. Let `f₁`, `f₂` be adjacent, not both exceptional. Let `g₁`, `g₂`,
`g₃` be distinct `3`-faces other than `f₁`, `f₂`, with `g₁` and `g₂` adjacent to both `f₁` and
`f₂`. Then `g₃` is vertex-disjoint from `f₁` or from `f₂`. -/
theorem item22_three {f₁ f₂ g₁ g₂ g₃ : H.ρ.Face} (hadj : H.FaceAdj f₁ f₂)
    (hn : f₁ ∉ H.exc ∨ f₂ ∉ H.exc) (h12 : f₁ ≠ f₂)
    (hl₁ : H.ρ.faceLen g₁ = 3) (hl₂ : H.ρ.faceLen g₂ = 3) (hl₃ : H.ρ.faceLen g₃ = 3)
    (h₁₂ : g₁ ≠ g₂) (h₁₃ : g₁ ≠ g₃) (h₂₃ : g₂ ≠ g₃)
    (hg₁f₁ : g₁ ≠ f₁) (hg₁f₂ : g₁ ≠ f₂) (hg₂f₁ : g₂ ≠ f₁) (hg₂f₂ : g₂ ≠ f₂)
    (hg₃f₁ : g₃ ≠ f₁) (hg₃f₂ : g₃ ≠ f₂)
    (hA₁ : H.FaceAdj g₁ f₁) (hB₁ : H.FaceAdj g₁ f₂)
    (hA₂ : H.FaceAdj g₂ f₁) (hB₂ : H.FaceAdj g₂ f₂) :
    Disjoint (H.ρ.faceVerts g₃) (H.ρ.faceVerts f₁) ∨
      Disjoint (H.ρ.faceVerts g₃) (H.ρ.faceVerts f₂) := by
  obtain ⟨e₀, he₀₁, he₀₂⟩ := hadj
  obtain ⟨d, rfl, -, -⟩ := H.ρ.exists_dart_of_common_edge h12 he₀₁ he₀₂
  by_contra hcon
  rw [not_or, Finset.not_disjoint_iff, Finset.not_disjoint_iff] at hcon
  obtain ⟨⟨x₁, hx₁g, hx₁f⟩, ⟨x₂, hx₂g, hx₂f⟩⟩ := hcon
  obtain ⟨e₃, he₃g, he₃f, -⟩ := H.ρ.exists_common_edge H.cubic hg₃f₁ hx₁g hx₁f
  obtain ⟨e₄, he₄g, he₄f, -⟩ := H.ρ.exists_common_edge H.cubic hg₃f₂ hx₂g hx₂f
  obtain ⟨w₁, hw₁, hw₁g⟩ := H.exists_touch he₀₁ he₀₂ h12 hn hl₁ hg₁f₁ hg₁f₂ hA₁ hB₁
  obtain ⟨w₂, hw₂, hw₂g⟩ := H.exists_touch he₀₁ he₀₂ h12 hn hl₂ hg₂f₁ hg₂f₂ hA₂ hB₂
  obtain ⟨w₃, hw₃, hw₃g⟩ := H.exists_touch he₀₁ he₀₂ h12 hn hl₃ hg₃f₁ hg₃f₂
    ⟨e₃, he₃g, he₃f⟩ ⟨e₄, he₄g, he₄f⟩
  have hw₁f₁ : w₁ ∈ H.ρ.faceVerts f₁ := H.mem_faceVerts_of_mem_faceEdges he₀₁ hw₁
  have hw₁f₂ : w₁ ∈ H.ρ.faceVerts f₂ := H.mem_faceVerts_of_mem_faceEdges he₀₂ hw₁
  have hw₂f₁ : w₂ ∈ H.ρ.faceVerts f₁ := H.mem_faceVerts_of_mem_faceEdges he₀₁ hw₂
  have hw₂f₂ : w₂ ∈ H.ρ.faceVerts f₂ := H.mem_faceVerts_of_mem_faceEdges he₀₂ hw₂
  have E12 : w₁ = w₂ → g₁ = g₂ := fun h => H.eq_of_faces_at_vertex hw₁f₁ hw₁f₂ h12 hw₁g
    (by rw [h]; exact hw₂g) hg₁f₁ hg₁f₂ hg₂f₁ hg₂f₂
  have E13 : w₁ = w₃ → g₁ = g₃ := fun h => H.eq_of_faces_at_vertex hw₁f₁ hw₁f₂ h12 hw₁g
    (by rw [h]; exact hw₃g) hg₁f₁ hg₁f₂ hg₃f₁ hg₃f₂
  have E23 : w₂ = w₃ → g₂ = g₃ := fun h => H.eq_of_faces_at_vertex hw₂f₁ hw₂f₂ h12 hw₂g
    (by rw [h]; exact hw₃g) hg₂f₁ hg₂f₂ hg₃f₁ hg₃f₂
  rcases (RotationSystem.mem_edge_iff d w₁).1 hw₁ with h1 | h1 <;>
    rcases (RotationSystem.mem_edge_iff d w₂).1 hw₂ with h2 | h2 <;>
    rcases (RotationSystem.mem_edge_iff d w₃).1 hw₃ with h3 | h3
  all_goals first
    | exact h₁₂ (E12 (h1.trans h2.symm))
    | exact h₁₃ (E13 (h1.trans h3.symm))
    | exact h₂₃ (E23 (h2.trans h3.symm))

end HK.HKData

end Erdos64.Planar
