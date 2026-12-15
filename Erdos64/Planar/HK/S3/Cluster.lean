/-
Erdős Problem 64 for cubic planar graphs: clusters of a face (Heckman–Krakovski §3, definitions).
-/
module

public import Erdos64.Planar.HK.Cycles
public import Erdos64.Planar.HK.S3.TypeData

/-!
# Clusters of a face

Let `H : HKData G` (the interface of the Heckman–Krakovski core) and let `f` be a face. A
*cluster of `f`* is an embedding into `G` of one of the oriented types `orientedTypes` (a type of
[HK] §3 or its mirror image) such that the path of the type runs forward along `f`, and every
internal face of the type is a face of `G` different from `f`. The definition is the one of the
decision of Track C4: there is no contact condition (a cluster is (C1) a plane map isomorphic to a
type or its mirror image, (C2) a union of faces other than `f`, (C3) with `P` on `f`).

The data of a cluster are explicit: a dart `d₀` of `f` at the first vertex of the path, the
embedding `φ` of the vertices of the type, and for every internal face `m` a dart `dart m` of `G`
whose face is the image of `m`, with the vertices of the face in the order of the type.

* `Cluster H f`: the clusters of `f`.
* `Cluster.faceSet c` (`F(c)`): the faces of `G` that carry the internal faces of `c`.
* `Cluster.chainSet c` (`Chain(c)`): the faces of `F(c)` that carry the row faces.
* `Cluster.pathVerts c` (`P(c)`): the vertices of the path, on `f`.
* `PiF H f` (`Π_f`): the clusters whose face set is inclusion-maximal.

Proved here: every face of a cluster is normal; distinct internal faces of a cluster are distinct
faces of `G`; the vertices of `P(c)` are on `f`; the vertices of a cluster are determined by its
face set (`Cluster.mem_vertexSet_iff`); the face sets of the clusters of `f` are finitely many; and
every cluster `c` lies under a cluster of `Π_f` (`exists_mem_piF`).
OPEN: that the face set determines the cluster up to the symmetry of its type (only the vertex
set is proved).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A cluster of the face `f` of the interface `H`: an oriented type `T` of [HK] §3 embedded into
`G` so that its path runs forward along `f` from the dart `d₀`, and each internal face of `T` is
the face of a dart `dart m` of `G`, different from `f`, with the vertices of the type in order. -/
structure Cluster (H : HKData G) (f : H.ρ.Face) where
  /-- The oriented type: one of the 36 types of [HK] §3 or its mirror image. -/
  T : ClusterType
  /-- The type is one of the oriented types. -/
  mem : T ∈ orientedTypes
  /-- A dart of `f` at the first vertex of the path. -/
  d₀ : G.Dart
  /-- The dart `d₀` lies on `f`. -/
  face_d₀ : H.ρ.face d₀ = f
  /-- The embedding of the vertices of the type. -/
  φ : Fin T.n → V
  /-- The embedding is injective. -/
  inj : Function.Injective φ
  /-- The path runs forward along `f` from `d₀`: the `i`-th vertex of the path is `fvert d₀ i`. -/
  path_eq : ∀ i : Fin T.path.length, φ (T.path.get i) = H.ρ.fvert d₀ i
  /-- The dart of each internal face: its face is the image of the internal face. -/
  dart : Fin T.faces.length → G.Dart
  /-- No internal face is mapped to `f`. -/
  dart_face_ne : ∀ m : Fin T.faces.length, H.ρ.face (dart m) ≠ f
  /-- The face of `dart m` has the length of the internal face. -/
  dart_len : ∀ m : Fin T.faces.length,
    H.ρ.faceLen (H.ρ.face (dart m)) = (T.faces.get m).length
  /-- The vertices of the face of `dart m`, in order, are the images of the vertices of the
  internal face. -/
  dart_vert : ∀ (m : Fin T.faces.length) (i : Fin (T.faces.get m).length),
    H.ρ.fvert (dart m) i = φ ((T.faces.get m).get i)

namespace Cluster

variable {H : HKData G} {f : H.ρ.Face}

/-- The face set `F(c)`: the faces of `G` that carry the internal faces of the cluster. -/
noncomputable def faceSet (c : Cluster H f) : Finset H.ρ.Face :=
  Finset.univ.image fun m => H.ρ.face (c.dart m)

/-- The chain `Chain(c)`: the faces that carry the row faces, that is the internal faces with an
edge of the path. -/
noncomputable def chainSet (c : Cluster H f) : Finset H.ρ.Face :=
  (Finset.univ.filter fun m : Fin c.T.faces.length => (m : Nat) ∈ c.T.rows).image fun m =>
    H.ρ.face (c.dart m)

/-- The path `P(c)`: the images of the vertices of the path, in order. -/
def pathVerts (c : Cluster H f) : List V := c.T.path.map c.φ

theorem mem_faceSet_iff (c : Cluster H f) (g : H.ρ.Face) :
    g ∈ c.faceSet ↔ ∃ m, H.ρ.face (c.dart m) = g := by
  simp [faceSet]

theorem face_dart_mem_faceSet (c : Cluster H f) (m : Fin c.T.faces.length) :
    H.ρ.face (c.dart m) ∈ c.faceSet :=
  (c.mem_faceSet_iff _).2 ⟨m, rfl⟩

/-- The vertex `v` of the type lies on the internal face `m` if and only if its image lies on the
face of `dart m`. -/
theorem mem_face_iff (c : Cluster H f) (m : Fin c.T.faces.length) (v : Fin c.T.n) :
    v ∈ c.T.faces.get m ↔ c.φ v ∈ H.ρ.faceVerts (H.ρ.face (c.dart m)) := by
  rw [RotationSystem.mem_faceVerts_iff_exists]
  constructor
  · intro hv
    obtain ⟨n, hn⟩ := List.mem_iff_get.1 hv
    refine ⟨(n : Nat), ?_, ?_⟩
    · rw [c.dart_len m]
      exact n.2
    · rw [c.dart_vert m n, hn]
  · rintro ⟨j, hj, hjv⟩
    rw [c.dart_len m] at hj
    have hvn : c.φ ((c.T.faces.get m).get ⟨j, hj⟩) = c.φ v := by
      rw [← c.dart_vert m ⟨j, hj⟩]
      exact hjv
    have hv : (c.T.faces.get m).get ⟨j, hj⟩ = v := c.inj hvn
    rw [← hv]
    exact List.mem_iff_get.2 ⟨⟨j, hj⟩, rfl⟩

/-- Every face of a cluster is normal: its length is at most `9 < 129`. -/
theorem normal_of_mem_faceSet (c : Cluster H f) {g : H.ρ.Face} (hg : g ∈ c.faceSet) :
    H.Normal g := by
  obtain ⟨m, rfl⟩ := (c.mem_faceSet_iff g).1 hg
  apply H.normal_of_faceLen_le
  rw [c.dart_len m]
  have h9 : (c.T.faces.get m).length ≤ 9 :=
    orientedTypes_faces_le c.T c.mem _ (List.mem_iff_get.2 ⟨m, rfl⟩)
  omega

/-- Distinct internal faces of a cluster are carried by distinct faces of `G`. -/
theorem dart_face_injective (c : Cluster H f) :
    Function.Injective fun m : Fin c.T.faces.length => H.ρ.face (c.dart m) := by
  intro m m' h
  change H.ρ.face (c.dart m) = H.ρ.face (c.dart m') at h
  have key : ∀ v : Fin c.T.n, v ∈ c.T.faces.get m ↔ v ∈ c.T.faces.get m' := by
    intro v
    rw [c.mem_face_iff m v, c.mem_face_iff m' v, h]
  by_contra hne
  obtain ⟨v, hv⟩ := orientedTypes_faces_distinct c.T c.mem m m' hne
  have := key v
  tauto

/-- The vertices of the path lie on `f`. -/
theorem pathVerts_mem (c : Cluster H f) (i : Fin c.T.path.length) :
    c.φ (c.T.path.get i) ∈ H.ρ.faceVerts f := by
  have h := H.ρ.fst_mem_faceVerts (H.ρ.fdart c.d₀ i)
  rw [RotationSystem.face_fdart, c.face_d₀] at h
  rw [c.path_eq i]
  exact h

/-- The vertices of the cluster are the vertices of its faces: a vertex of `G` is an image of a
vertex of the type if and only if it lies on a face of `F(c)`. -/
theorem exists_vertex_iff (c : Cluster H f) (x : V) :
    (∃ v, c.φ v = x) ↔ ∃ g ∈ c.faceSet, x ∈ H.ρ.faceVerts g := by
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨m, hm⟩ := orientedTypes_vertex_covered c.T c.mem v
    exact ⟨H.ρ.face (c.dart m), c.face_dart_mem_faceSet m, (c.mem_face_iff m v).1 hm⟩
  · rintro ⟨g, hg, hx⟩
    obtain ⟨m, rfl⟩ := (c.mem_faceSet_iff g).1 hg
    obtain ⟨j, hj, hjx⟩ := (H.ρ.mem_faceVerts_iff_exists _ _).1 hx
    rw [c.dart_len m] at hj
    refine ⟨(c.T.faces.get m).get ⟨j, hj⟩, ?_⟩
    rw [← c.dart_vert m ⟨j, hj⟩]
    exact hjx

/-- The vertex set of a cluster, as a finite set of `G`. -/
noncomputable def vertexSet (c : Cluster H f) : Finset V := Finset.univ.image c.φ

theorem mem_vertexSet_iff (c : Cluster H f) (x : V) :
    x ∈ c.vertexSet ↔ ∃ g ∈ c.faceSet, x ∈ H.ρ.faceVerts g := by
  rw [← c.exists_vertex_iff]
  simp [vertexSet]

/-- The face set determines the vertex set of a cluster. -/
theorem vertexSet_eq_of_faceSet_eq (c c' : Cluster H f) (h : c.faceSet = c'.faceSet) :
    c.vertexSet = c'.vertexSet := by
  ext x
  rw [c.mem_vertexSet_iff, c'.mem_vertexSet_iff, h]

end Cluster

/-- The clusters of `f` whose face set is inclusion-maximal: `Π_f` of [HK] §3, in the choice-free
form of Track S3 (`BLUEPRINT_HK_S3_2026-11-29.md` §2.6). -/
def PiF (H : HKData G) (f : H.ρ.Face) : Set (Cluster H f) :=
  {c | ∀ c' : Cluster H f, c.faceSet ⊆ c'.faceSet → c'.faceSet ⊆ c.faceSet}

/-- The face sets of the clusters of `f` are finitely many. -/
theorem faceSets_finite (H : HKData G) (f : H.ρ.Face) :
    {S : Finset H.ρ.Face | ∃ c : Cluster H f, c.faceSet = S}.Finite :=
  Set.toFinite _

/-- Every cluster lies under a cluster of `Π_f`: for every cluster `c` there is `c' ∈ Π_f` with
`F(c) ⊆ F(c')`. -/
theorem exists_mem_piF (H : HKData G) (f : H.ρ.Face) (c : Cluster H f) :
    ∃ c' ∈ PiF H f, c.faceSet ⊆ c'.faceSet := by
  let M : Set (Finset H.ρ.Face) := {S | ∃ c' : Cluster H f, c'.faceSet = S ∧ c.faceSet ⊆ S}
  have hfin : M.Finite := Set.toFinite M
  have hne : M.Nonempty := ⟨c.faceSet, c, rfl, subset_rfl⟩
  obtain ⟨S, hS⟩ := hfin.exists_maximal hne
  obtain ⟨c', rfl, hsub⟩ := hS.1
  refine ⟨c', ?_, hsub⟩
  change ∀ c'' : Cluster H f, c'.faceSet ⊆ c''.faceSet → c''.faceSet ⊆ c'.faceSet
  intro c'' hc''
  have hmem : c''.faceSet ∈ M := ⟨c'', rfl, hsub.trans hc''⟩
  exact hS.2 hmem hc''

end Erdos64.Planar.HK.S3
