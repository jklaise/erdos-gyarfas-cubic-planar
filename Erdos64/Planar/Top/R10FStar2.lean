/-
Erdős Problem 64 for cubic planar graphs: the neighbours of a `3`-face across an edge of a face (agent R10F,
2026-12-03).
-/
module

public import Erdos64.Planar.Top.R10FStar

/-!
# The neighbours of a `3`-face next to a face

Let `T` be the face across the edge `p` of a face `f = face D`, and let `T` be a `3`-face.

* `tri_nbr_vert`: every face `X ≠ f, T` adjacent to `T` contains the vertex `p` or the vertex `p + 1` of `f`
  (the edges of `T` other than the edge of `f` each contain one of them).
* `tri_adj_pos`: if moreover `X` is the face across the edge `q` of `f` (`f` normal, `q ≠ p`), then `q` is next to `p`
  on `f` (a common vertex of `X` and `f` lies on their common edge).
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem tri_nbr_vert (H : HK.HKData G) (D : G.Dart) (p : ℕ) (hT : H.ρ.faceLen (H.ρ.nbr D p) = 3)
    (X : H.ρ.Face) (hXf : X ≠ H.ρ.face D) (hXT : X ≠ H.ρ.nbr D p) (hadj : H.FaceAdj (H.ρ.nbr D p) X) :
    H.ρ.fvert D p ∈ H.ρ.faceVerts X ∨ H.ρ.fvert D (p + 1) ∈ H.ρ.faceVerts X := by
  obtain ⟨e, heT, heX⟩ := hadj
  have hT' : H.ρ.faceLen (H.ρ.face (H.ρ.fdart D p).symm) = 3 := hT
  have heT' : e ∈ H.ρ.faceEdges (H.ρ.face (H.ρ.fdart D p).symm) := heT
  obtain ⟨j, hj, hje⟩ := (H.ρ.mem_faceEdges_iff_exists (H.ρ.fdart D p).symm e).1 heT'
  rw [hT'] at hj
  have hv0 : H.ρ.fvert (H.ρ.fdart D p).symm 0 = H.ρ.fvert D (p + 1) := by
    rw [← H.ρ.snd_fdart]
    rfl
  have hv1 : H.ρ.fvert (H.ρ.fdart D p).symm 1 = H.ρ.fvert D p := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, ← H.ρ.snd_fdart]
    rfl
  have hv3 : H.ρ.fvert (H.ρ.fdart D p).symm (2 + 1) = H.ρ.fvert (H.ρ.fdart D p).symm 0 := by
    have h := H.ρ.fvert_faceLen (H.ρ.fdart D p).symm
    rw [hT'] at h
    exact h
  interval_cases j
  · exfalso
    have he0 : e = (H.ρ.fdart D p).edge := by
      rw [← hje, H.ρ.fdart_zero, SimpleGraph.Dart.edge_symm]
    have hef : e ∈ H.ρ.faceEdges (H.ρ.face D) := by
      rw [he0]
      have h := H.ρ.edge_mem_faceEdges (H.ρ.fdart D p)
      rw [H.ρ.face_fdart] at h
      exact h
    exact H.not_three_faces_on_edge (S12.nbr_ne_face' H D p) (fun h => hXf h.symm) (fun h => hXT h.symm)
      hef heT heX
  · left
    apply H.mem_faceVerts_of_mem_faceEdges heX
    rw [← hje, RotationSystem.mem_edge_iff]
    left
    exact hv1.symm
  · right
    apply H.mem_faceVerts_of_mem_faceEdges heX
    rw [← hje, RotationSystem.mem_edge_iff]
    right
    rw [H.ρ.snd_fdart, hv3, hv0]

theorem tri_adj_pos (H : HK.HKData G) (D : G.Dart) (hne : H.ρ.face D ∉ H.exc) {p q : ℕ}
    (hp : p < H.ρ.faceLen (H.ρ.face D)) (hq : q < H.ρ.faceLen (H.ρ.face D)) (hpq : p ≠ q)
    (hT : H.ρ.faceLen (H.ρ.nbr D p) = 3) (h3 : 3 ≤ H.ρ.faceLen (H.ρ.face D))
    (hadj : H.FaceAdj (H.ρ.nbr D p) (H.ρ.nbr D q)) :
    q + 1 = p ∨ p + 1 = q ∨ (p = 0 ∧ q + 1 = H.ρ.faceLen (H.ρ.face D)) ∨
      (q = 0 ∧ p + 1 = H.ρ.faceLen (H.ρ.face D)) := by
  have hXT : H.ρ.nbr D q ≠ H.ρ.nbr D p := by
    rcases Nat.lt_or_gt_of_ne hpq with h | h
    · exact (nbr_ne_of_lt H D h3 hne h hq).symm
    · exact nbr_ne_of_lt H D h3 hne h hp
  have hfX : H.ρ.face D ≠ H.ρ.nbr D q := S12.nbr_ne_face' H D q
  have he1 : (H.ρ.fdart D q).edge ∈ H.ρ.faceEdges (H.ρ.face D) := by
    have h := H.ρ.edge_mem_faceEdges (H.ρ.fdart D q)
    rw [H.ρ.face_fdart] at h
    exact h
  have he2 : (H.ρ.fdart D q).edge ∈ H.ρ.faceEdges (H.ρ.nbr D q) := H.ρ.edge_mem_faceEdges_symm _
  -- a vertex `r` of `f` on the face across `q` is `q` or `q + 1`
  have key : ∀ r, r < H.ρ.faceLen (H.ρ.face D) → H.ρ.fvert D r ∈ H.ρ.faceVerts (H.ρ.nbr D q) →
      r = q ∨ r = q + 1 ∨ (r = 0 ∧ q + 1 = H.ρ.faceLen (H.ρ.face D)) := by
    intro r hr hmem
    have hin := H.common_vertex_mem_edge hfX (Or.inl hne) he1 he2 (H.ρ.fvert_mem_faceVerts D r) hmem
    rw [RotationSystem.mem_edge_iff] at hin
    rcases hin with h | h
    · left
      exact H.ρ.fvert_injOn D (H.faceCycle _) hr hq h
    · rw [H.ρ.snd_fdart] at h
      by_cases hql : q + 1 < H.ρ.faceLen (H.ρ.face D)
      · right; left
        exact H.ρ.fvert_injOn D (H.faceCycle _) hr hql h
      · have hqe : q + 1 = H.ρ.faceLen (H.ρ.face D) := by omega
        rw [hqe, H.ρ.fvert_faceLen] at h
        right; right
        exact ⟨H.ρ.fvert_injOn D (H.faceCycle _) hr (by omega) h, hqe⟩
  rcases tri_nbr_vert H D p hT (H.ρ.nbr D q) (fun h => hfX h.symm) hXT hadj with h | h
  · rcases key p hp h with h' | h' | ⟨h', h''⟩
    · exact absurd h' hpq
    · left; omega
    · right; right; left; exact ⟨h', h''⟩
  · by_cases hpl : p + 1 < H.ρ.faceLen (H.ρ.face D)
    · rcases key (p + 1) hpl h with h' | h' | ⟨h', -⟩
      · right; left; omega
      · omega
      · omega
    · have hpe : p + 1 = H.ρ.faceLen (H.ρ.face D) := by omega
      have h0 : H.ρ.fvert D 0 ∈ H.ρ.faceVerts (H.ρ.nbr D q) := by
        rw [← H.ρ.fvert_faceLen, ← hpe]
        exact h
      rcases key 0 (by omega) h0 with h' | h' | ⟨-, h''⟩
      · right; right; right; exact ⟨h'.symm, hpe⟩
      · omega
      · omega

end Erdos64.Planar.Top.R10F

end

#print axioms Erdos64.Planar.Top.R10F.tri_nbr_vert
#print axioms Erdos64.Planar.Top.R10F.tri_adj_pos
