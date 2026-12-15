/-
Erdős Problem 64 for cubic planar graphs: the faces at a vertex and at an edge.
-/
module

public import Erdos64.Planar.HK.Local

/-!
# Faces at a vertex and at an edge

Let `ρ` be a rotation system of a `3`-regular graph and `d` a dart with tail `v`. The three faces
at `v` are `ρ.face d`, `ρ.face (ρ.rot d)` and `ρ.face (ρ.rot (ρ.rot d))`.

* `RotationSystem.face_rot_rot_symm`: the reverse of `ρ.rot (ρ.rot d)` lies on `ρ.face d`. So the
  faces at `v` pairwise share the three edges at `v`: the edge of `d` lies on `ρ.face d` and
  `ρ.face (ρ.rot d)`, the edge of `ρ.rot d` on `ρ.face (ρ.rot d)` and `ρ.face (ρ.rot (ρ.rot d))`,
  and the edge of `ρ.rot (ρ.rot d)` on `ρ.face (ρ.rot (ρ.rot d))` and `ρ.face d`.
* `RotationSystem.face_eq_of_mem_faceVerts`: each face that contains `v` is one of the three.
* `RotationSystem.face_rot_ne`, …: if each face visits each vertex at most once, the three faces at
  `v` are distinct.
* `RotationSystem.mem_faceEdges_iff`: an edge lies exactly on the faces of its two darts.
-/

@[expose] public section

namespace Erdos64.Planar

open SimpleGraph Finset Function

namespace RotationSystem

variable {V : Type*} {G : SimpleGraph V} (ρ : RotationSystem G)

section Cubic

variable [Fintype V] [DecidableRel G.Adj]

/-- For a cubic graph, the reverse of `ρ.rot (ρ.rot d)` lies on the face of `d`. -/
theorem face_rot_rot_symm (hreg : G.IsRegularOfDegree 3) (d : G.Dart) :
    ρ.face (ρ.rot (ρ.rot d)).symm = ρ.face d := by
  rw [← face_rot, ρ.rot_rot_rot hreg]

/-- If the face of `d` visits each vertex at most once, `ρ.rot d` is not on the face of `d`. -/
theorem face_rot_ne (hreg : G.IsRegularOfDegree 3) (d : G.Dart)
    (htd : ρ.TailsDistinct (ρ.face d)) : ρ.face (ρ.rot d) ≠ ρ.face d := by
  intro h
  exact ρ.rot_ne_self hreg d (htd _ (ρ.mem_darts.2 h) _ (ρ.mem_darts.2 rfl) (ρ.fst_rot d))

/-- If the face of `d` visits each vertex at most once, `ρ.rot (ρ.rot d)` is not on the face of
`d`. -/
theorem face_rot_rot_ne (hreg : G.IsRegularOfDegree 3) (d : G.Dart)
    (htd : ρ.TailsDistinct (ρ.face d)) : ρ.face (ρ.rot (ρ.rot d)) ≠ ρ.face d := by
  intro h
  refine ρ.rot_rot_ne_self hreg d (htd _ (ρ.mem_darts.2 h) _ (ρ.mem_darts.2 rfl) ?_)
  rw [ρ.fst_rot, ρ.fst_rot]

/-- If the face of `ρ.rot d` visits each vertex at most once, `ρ.rot (ρ.rot d)` is not on it. -/
theorem face_rot_rot_ne_face_rot (hreg : G.IsRegularOfDegree 3) (d : G.Dart)
    (htd : ρ.TailsDistinct (ρ.face (ρ.rot d))) :
    ρ.face (ρ.rot (ρ.rot d)) ≠ ρ.face (ρ.rot d) :=
  ρ.face_rot_ne hreg (ρ.rot d) htd

variable [DecidableEq V]

/-- Each face that contains the tail of `d` is one of the three faces at that vertex. -/
theorem face_eq_of_mem_faceVerts (hreg : G.IsRegularOfDegree 3) (d : G.Dart) {f : ρ.Face}
    (hf : d.fst ∈ ρ.faceVerts f) :
    f = ρ.face d ∨ f = ρ.face (ρ.rot d) ∨ f = ρ.face (ρ.rot (ρ.rot d)) := by
  obtain ⟨e, he, hed⟩ := Finset.mem_image.1 hf
  rw [mem_darts] at he
  subst he
  rcases ρ.eq_or_eq_rot_or_eq_rot_rot hreg d e hed with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

end Cubic

section Edges

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The tail of a dart lies on its face. -/
theorem fst_mem_faceVerts (d : G.Dart) : d.fst ∈ ρ.faceVerts (ρ.face d) :=
  Finset.mem_image.2 ⟨d, ρ.mem_darts.2 rfl, rfl⟩

/-- The head of a dart lies on its face. -/
theorem snd_mem_faceVerts (d : G.Dart) : d.snd ∈ ρ.faceVerts (ρ.face d) := by
  rw [← fst_facePerm, ← face_facePerm ρ d]
  exact ρ.fst_mem_faceVerts _

/-- The edge of a dart lies on its face. -/
theorem edge_mem_faceEdges (d : G.Dart) : d.edge ∈ ρ.faceEdges (ρ.face d) :=
  Finset.mem_image.2 ⟨d, ρ.mem_darts.2 rfl, rfl⟩

/-- The edge of a dart lies on the face of the reversed dart. -/
theorem edge_mem_faceEdges_symm (d : G.Dart) : d.edge ∈ ρ.faceEdges (ρ.face d.symm) := by
  rw [← Dart.edge_symm]
  exact ρ.edge_mem_faceEdges d.symm

/-- The edge of a dart lies exactly on the face of the dart and on the face of its reverse. -/
theorem mem_faceEdges_iff (d : G.Dart) (f : ρ.Face) :
    d.edge ∈ ρ.faceEdges f ↔ f = ρ.face d ∨ f = ρ.face d.symm := by
  constructor
  · intro h
    obtain ⟨e, he, hed⟩ := Finset.mem_image.1 h
    rw [mem_darts] at he
    subst he
    rcases (dart_edge_eq_iff e d).1 hed with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ρ.edge_mem_faceEdges d
    · exact ρ.edge_mem_faceEdges_symm d

end Edges

end RotationSystem

end Erdos64.Planar
