/-
Erdős Problem 64 for cubic planar graphs: faces as cycle lists, and the union of two faces.
-/
module

public import Erdos64.Planar.CycleList
public import Erdos64.Planar.HK.Interface
public import Erdos64.Planar.HK.Vertex
public import Erdos64.Planar.Map.Jordan

/-!
# Faces as cycle lists, and the cycle around two adjacent faces

* `RotationSystem.mem_faceList_iff`, `RotationSystem.mem_cycEdges_faceList_iff`: the vertex list
  `ρ.faceList d₀` of a face has the vertices of the face, and its cyclic edge list
  (`Erdos64.Planar.CycleList.cycEdges`) has the edges of the face.
* `RotationSystem.eq_of_faces_of_fst_eq`: in a cubic graph whose faces visit each vertex at most
  once, the two faces of the edge of `d` have no other common edge at the tail of `d`.
* `HK.HKData.not_isBridge`, `HK.HKData.face_ne_face_symm`: under the interface there is no bridge,
  so the two sides of an edge are different faces.
* `HK.HKData.common_vertex_two_faces`: the two faces of an edge, if they are not both exceptional,
  have no common vertex other than the two ends of the edge.
* `HK.HKData.exists_isCyc_two_faces`: then the union of the two faces is bounded by a cycle of
  length `|f| + |g| - 2` (Lemma 2.2 (1) of Heckman–Krakovski for two faces).
-/

@[expose] public section

namespace Erdos64.Planar

open SimpleGraph Finset

namespace RotationSystem

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (ρ : RotationSystem G)

/-- A vertex lies on the face of `d₀` if and only if it is one of the vertices `ρ.fvert d₀ j` with
`j < ρ.faceLen (ρ.face d₀)`. -/
theorem mem_faceVerts_iff_exists (d₀ : G.Dart) (x : V) :
    x ∈ ρ.faceVerts (ρ.face d₀) ↔ ∃ j < ρ.faceLen (ρ.face d₀), ρ.fvert d₀ j = x := by
  constructor
  · intro hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj, hjd⟩ := ρ.exists_fdart_eq d₀ (ρ.mem_darts.1 hd)
    exact ⟨j, hj, by rw [fvert, hjd]⟩
  · rintro ⟨j, -, rfl⟩
    exact Finset.mem_image.2 ⟨ρ.fdart d₀ j, ρ.mem_darts.2 (ρ.face_fdart d₀ j), rfl⟩

/-- The vertex list of a face has exactly the vertices of the face. -/
theorem mem_faceList_iff (d₀ : G.Dart) (x : V) :
    x ∈ ρ.faceList d₀ ↔ x ∈ ρ.faceVerts (ρ.face d₀) := by
  rw [mem_faceList, mem_faceVerts_iff_exists]

/-- An edge lies on the face of `d₀` if and only if it is the edge of one of the darts
`ρ.fdart d₀ j` with `j < ρ.faceLen (ρ.face d₀)`. -/
theorem mem_faceEdges_iff_exists (d₀ : G.Dart) (e : Sym2 V) :
    e ∈ ρ.faceEdges (ρ.face d₀) ↔ ∃ j < ρ.faceLen (ρ.face d₀), (ρ.fdart d₀ j).edge = e := by
  constructor
  · intro he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨j, hj, hjd⟩ := ρ.exists_fdart_eq d₀ (ρ.mem_darts.1 hd)
    exact ⟨j, hj, by rw [hjd]⟩
  · rintro ⟨j, -, rfl⟩
    exact Finset.mem_image.2 ⟨ρ.fdart d₀ j, ρ.mem_darts.2 (ρ.face_fdart d₀ j), rfl⟩

/-- The edges of the path `g a, g (a + 1), …, g (a + m)`. -/
theorem pathEdges_map_range' {α : Type*} (g : ℕ → α) : ∀ a m : ℕ,
    CycleList.pathEdges ((List.range' a (m + 1)).map g) =
      (List.range' a m).map (fun j => s(g j, g (j + 1)))
  | _, 0 => by simp
  | a, m + 1 => by
    have ih := pathEdges_map_range' g (a + 1) m
    rw [List.range'_succ, List.map_cons, List.range'_succ, List.map_cons,
      CycleList.pathEdges_cons_cons, List.range'_succ, List.map_cons, ← ih]
    rw [List.range'_succ, List.map_cons]

/-- The cyclic edge list of the vertex list of a face has exactly the edges of the face. -/
theorem mem_cycEdges_faceList_iff (d₀ : G.Dart) (e : Sym2 V) :
    e ∈ CycleList.cycEdges (ρ.faceList d₀) ↔ e ∈ ρ.faceEdges (ρ.face d₀) := by
  obtain ⟨m, hm⟩ : ∃ m, ρ.faceLen (ρ.face d₀) = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (ρ.faceLen_pos d₀)).symm⟩
  have hlist : ρ.faceList d₀ ++ (ρ.faceList d₀).take 1 =
      (List.range' 0 (m + 1 + 1)).map (ρ.fvert d₀) := by
    have htake : (ρ.faceList d₀).take 1 = [ρ.fvert d₀ 0] := by
      rw [faceList, hm, List.range_succ_eq_map]
      simp
    have hper : ρ.fvert d₀ (m + 1) = ρ.fvert d₀ 0 := by
      rw [← hm]
      exact ρ.fvert_faceLen d₀
    rw [htake, List.range'_concat, List.map_append, List.map_singleton, faceList, hm,
      List.range_eq_range']
    simp [hper]
  rw [CycleList.cycEdges, hlist, pathEdges_map_range', mem_faceEdges_iff_exists, List.mem_map]
  simp only [List.mem_range'_1, Nat.zero_add, zero_le, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, by omega, ρ.edge_fdart d₀ j⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, by omega, (ρ.edge_fdart d₀ j).symm⟩

omit [DecidableEq V] in
/-- In a cubic graph whose faces visit each vertex at most once: a dart `d'` with the tail of `d`,
whose edge lies on the two faces of the edge of `d`, is `d`. -/
theorem eq_of_faces_of_fst_eq (hreg : G.IsRegularOfDegree 3) (htd : ∀ f : ρ.Face, ρ.TailsDistinct f)
    {d d' : G.Dart} (hfst : d'.fst = d.fst)
    (h1 : ρ.face d' = ρ.face d ∨ ρ.face d' = ρ.face d.symm)
    (h2 : ρ.face d'.symm = ρ.face d ∨ ρ.face d'.symm = ρ.face d.symm) : d' = d := by
  rcases ρ.eq_or_eq_rot_or_eq_rot_rot hreg d d' hfst with rfl | rfl | rfl
  · rfl
  · exfalso
    have hs : ρ.face (ρ.rot d).symm = ρ.face (ρ.rot (ρ.rot d)) := (ρ.face_rot (ρ.rot d)).symm
    rcases h2 with h | h
    · rw [hs] at h
      exact ρ.face_rot_rot_ne hreg d (htd _) h
    · have h' : ρ.face (ρ.rot (ρ.rot d)) = ρ.face (ρ.rot d) := by
        rw [← hs, h, ρ.face_rot]
      exact ρ.face_rot_rot_ne_face_rot hreg d (htd _) h'
  · exfalso
    rcases h1 with h | h
    · exact ρ.face_rot_rot_ne hreg d (htd _) h
    · rw [← face_rot] at h
      exact ρ.face_rot_rot_ne_face_rot hreg d (htd _) h

end RotationSystem

namespace HK.HKData

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (H : HKData G)

/-- Euler's formula in the form of `Defs.lean` (with `Nat.card`). -/
theorem euler_natCard : Nat.card V + H.ρ.numFaces = Nat.card G.edgeSet + 2 := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact H.euler

include H in
/-- Under the interface, no edge is a bridge (a bridge would make its end a cut-vertex). -/
theorem not_isBridge (d : G.Dart) : ¬ G.IsBridge d.edge := by
  intro hb
  set u := d.fst
  set v := d.snd
  set w := (H.ρ.rot d).snd
  have hrot : (H.ρ.rot d).fst = u := H.ρ.fst_rot d
  have hwv : w ≠ v := by
    intro h
    apply H.ρ.rot_ne_self H.cubic d
    exact Dart.ext _ _ (Prod.ext hrot h)
  have huv : v ≠ u := (G.ne_of_adj d.adj).symm
  have hwu : w ≠ u := by
    have := (H.ρ.rot d).adj
    rw [hrot] at this
    exact (G.ne_of_adj this).symm
  have hadj_uw : G.Adj u w := by
    have := (H.ρ.rot d).adj
    rwa [hrot] at this
  obtain ⟨p, hp⟩ := H.noCut u v w huv hwu
  let q : G.Walk v u := p.concat hadj_uw.symm
  have hnot : s(u, v) ∉ q.edges := by
    intro hmem
    simp only [q, Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hmem
    rcases hmem with hmem | hmem
    · exact (hp u (p.fst_mem_support_of_mem_edges hmem)) rfl
    · rw [Sym2.eq_iff] at hmem
      rcases hmem with ⟨h, _⟩ | ⟨_, h⟩
      · exact hwu h.symm
      · exact hwv h.symm
  have hb' : G.IsBridge s(u, v) := hb
  rw [isBridge_iff_forall_walk_mem_edges] at hb'
  apply hnot
  have := hb' q.reverse
  rwa [Walk.edges_reverse, List.mem_reverse] at this

/-- Under the interface, the two sides of an edge are different faces. -/
theorem face_ne_face_symm (d : G.Dart) : H.ρ.face d ≠ H.ρ.face d.symm := fun h =>
  H.not_isBridge d (H.ρ.isBridge_of_face_eq H.connected H.euler_natCard d h)

/-- The two faces of the edge of `d`, if they are not both exceptional, have no common vertex
other than the two ends of the edge. -/
theorem common_vertex_two_faces (d : G.Dart)
    (hn : H.ρ.face d ∉ H.exc ∨ H.ρ.face d.symm ∉ H.exc) {x : V}
    (hxf : x ∈ H.ρ.faceVerts (H.ρ.face d)) (hxg : x ∈ H.ρ.faceVerts (H.ρ.face d.symm)) :
    x = d.fst ∨ x = d.snd := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hadj, hef, heg⟩ := H.lemma13 _ _ (H.face_ne_face_symm d) hn x d.fst hne.1 hxf
    (H.ρ.fst_mem_faceVerts d) hxg (H.ρ.snd_mem_faceVerts d.symm)
  -- the dart from `d.fst` to `x`
  let d' : G.Dart := ⟨(d.fst, x), hadj.symm⟩
  have hd'e : d'.edge = s(x, d.fst) := Sym2.eq_swap
  have h1 := (H.ρ.mem_faceEdges_iff d' (H.ρ.face d)).1 (hd'e ▸ hef)
  have h2 := (H.ρ.mem_faceEdges_iff d' (H.ρ.face d.symm)).1 (hd'e ▸ heg)
  have hfg := H.face_ne_face_symm d
  have key : d' = d := by
    apply H.ρ.eq_of_faces_of_fst_eq H.cubic H.faceCycle (d := d) (d' := d') rfl
    · rcases h1 with h | h
      · exact Or.inl h.symm
      · rcases h2 with h' | h'
        · exact Or.inr h'.symm
        · exact absurd (h.trans h'.symm) hfg
    · rcases h1 with h | h
      · rcases h2 with h' | h'
        · exact absurd (h.trans h'.symm) hfg
        · exact Or.inr h'.symm
      · exact Or.inl h.symm
  have : x = d.snd := by
    have := congrArg (fun e : G.Dart => e.snd) key
    simpa [d'] using this
  exact hne.2 this

/-- The cycle around two adjacent faces: if the two faces of the edge of `d` are not both
exceptional, there is a cycle of length `|f| + |g| - 2` whose vertices are the vertices of the two
faces. -/
theorem exists_isCyc_two_faces (d : G.Dart)
    (hn : H.ρ.face d ∉ H.exc ∨ H.ρ.face d.symm ∉ H.exc) :
    ∃ l : List V, Erdos64.IsCyc G.Adj l ∧
      l.length + 2 = H.ρ.faceLen (H.ρ.face d) + H.ρ.faceLen (H.ρ.face d.symm) ∧
      ∀ x, x ∈ l ↔ x ∈ H.ρ.faceVerts (H.ρ.face d) ∨ x ∈ H.ρ.faceVerts (H.ρ.face d.symm) := by
  have e₁ : s(d.fst, d.snd) ∈ CycleList.cycEdges (H.ρ.faceList d) := by
    rw [H.ρ.mem_cycEdges_faceList_iff]
    exact H.ρ.edge_mem_faceEdges d
  have e₂ : s(d.fst, d.snd) ∈ CycleList.cycEdges (H.ρ.faceList d.symm) := by
    rw [H.ρ.mem_cycEdges_faceList_iff]
    exact H.ρ.edge_mem_faceEdges_symm d
  obtain ⟨l, hl, hlen, hmem, -⟩ := CycleList.exists_isCyc_glue_mem G.symm (H.isCyc_faceList d)
    (H.isCyc_faceList d.symm) e₁ e₂ (fun x hx₁ hx₂ => H.common_vertex_two_faces d hn
      ((H.ρ.mem_faceList_iff d x).1 hx₁) ((H.ρ.mem_faceList_iff d.symm x).1 hx₂))
  refine ⟨l, hl, ?_, fun x => ?_⟩
  · rw [hlen, RotationSystem.length_faceList, RotationSystem.length_faceList]
  · rw [hmem, H.ρ.mem_faceList_iff, H.ρ.mem_faceList_iff]

end HK.HKData

end Erdos64.Planar
