/-
Erdős Problem 64 for cubic planar graphs: stars of faces around a face, and distinct faces at distinct positions
(agent R10F, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.S12Local

/-!
# Stars of faces, and the faces across the edges of a face

* `star_tree`: a face `f` and faces `g 0, …, g (n-1)` adjacent to `f`, pairwise distinct, distinct from `f` and
  pairwise not adjacent form a tree of faces (a star), so `|f| + ∑ |g i| ≠ 2 n + 2 ^ m` (`item22_one`).
* `nbr_ne_of_lt`: on a normal face of length at least `3`, the faces across two different edges are different (a common
  vertex of two adjacent faces lies on their common edge, `common_vertex_mem_edge`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **A star of faces.** -/
theorem star_tree (H : HK.HKData G) (m : ℕ) (hm2 : 2 ≤ m) (hm7 : m ≤ 7) (f : H.ρ.Face) (n : ℕ)
    (g : ℕ → H.ρ.Face) (hinj : ∀ i < n, ∀ j < n, g i = g j → i = j) (hf : ∀ i < n, g i ≠ f)
    (hadj : ∀ i < n, H.FaceAdj (g i) f) (hna : ∀ i < n, ∀ j < n, i ≠ j → ¬ H.FaceAdj (g i) (g j)) :
    H.ρ.faceLen f + ∑ i ∈ range n, H.ρ.faceLen (g i) ≠ 2 * n + 2 ^ m := by
  let F : ℕ → H.ρ.Face := fun i => if i = 0 then f else g (i - 1)
  have F0 : F 0 = f := rfl
  have FS : ∀ i, F (i + 1) = g i := fun i => by
    show (if i + 1 = 0 then f else g (i + 1 - 1)) = g i
    rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
  have hinjF : ∀ i ≤ n, ∀ j ≤ n, F i = F j → i = j := by
    intro i hi j hj hij
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rfl
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [F0, FS] at hij
        exact absurd hij.symm (hf j' (by omega))
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [F0, FS] at hij
        exact absurd hij (hf i' (by omega))
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [FS, FS] at hij
        rw [hinj i' (by omega) j' (by omega) hij]
  have htree : ∀ i, 1 ≤ i → i ≤ n → ∃! j, j < i ∧ H.FaceAdj (F i) (F j) := by
    intro i h1 hi
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    refine ⟨0, ⟨by omega, ?_⟩, fun j hj => ?_⟩
    · rw [FS, F0]
      exact hadj i' (by omega)
    · obtain ⟨hj1, hjadj⟩ := hj
      by_contra hj0
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [FS, FS] at hjadj
      exact hna i' (by omega) j' (by omega) (by omega) hjadj
  have h := H.item22_one n m hm2 hm7 F hinjF htree
  intro hsum
  apply h
  rw [Finset.sum_range_succ', F0]
  have hs : ∑ i ∈ range n, H.ρ.faceLen (F (i + 1)) = ∑ i ∈ range n, H.ρ.faceLen (g i) :=
    Finset.sum_congr rfl (fun i _ => by rw [FS])
  rw [hs]
  omega

/-- **Faces across different edges are different** (a normal face of length at least `3`). -/
theorem nbr_ne_of_lt (H : HK.HKData G) (D : G.Dart) (h3 : 3 ≤ H.ρ.faceLen (H.ρ.face D))
    (hne : H.ρ.face D ∉ H.exc) {p p' : ℕ} (hpp : p < p') (hp' : p' < H.ρ.faceLen (H.ρ.face D)) :
    H.ρ.nbr D p ≠ H.ρ.nbr D p' := by
  intro hX
  have hfX : H.ρ.face D ≠ H.ρ.nbr D p := S12.nbr_ne_face' H D p
  have he1 : (H.ρ.fdart D p).edge ∈ H.ρ.faceEdges (H.ρ.face D) := by
    have h := H.ρ.edge_mem_faceEdges (H.ρ.fdart D p)
    rw [H.ρ.face_fdart] at h
    exact h
  have he2 : (H.ρ.fdart D p).edge ∈ H.ρ.faceEdges (H.ρ.nbr D p) := H.ρ.edge_mem_faceEdges_symm _
  -- a vertex of `f` that lies on the face across the edge `p` lies on that edge
  have key : ∀ q, q < H.ρ.faceLen (H.ρ.face D) → H.ρ.fvert D q ∈ H.ρ.faceVerts (H.ρ.nbr D p) →
      q = p ∨ q = p + 1 ∨ (q = 0 ∧ p + 1 = H.ρ.faceLen (H.ρ.face D)) := by
    intro q hq hmem
    have hin := H.common_vertex_mem_edge hfX (Or.inl hne) he1 he2 (H.ρ.fvert_mem_faceVerts D q) hmem
    rw [RotationSystem.mem_edge_iff] at hin
    have hp : p < H.ρ.faceLen (H.ρ.face D) := by omega
    rcases hin with h | h
    · left
      exact H.ρ.fvert_injOn D (H.faceCycle _) hq hp h
    · rw [H.ρ.snd_fdart] at h
      by_cases hpl : p + 1 < H.ρ.faceLen (H.ρ.face D)
      · right; left
        exact H.ρ.fvert_injOn D (H.faceCycle _) hq hpl h
      · have hpe : p + 1 = H.ρ.faceLen (H.ρ.face D) := by omega
        rw [hpe, H.ρ.fvert_faceLen] at h
        right; right
        exact ⟨H.ρ.fvert_injOn D (H.faceCycle _) hq (by omega) h, hpe⟩
  have h1 : H.ρ.fvert D p' ∈ H.ρ.faceVerts (H.ρ.nbr D p) := by
    rw [hX]
    exact S12.fvert_mem_nbr H D p'
  rcases key p' hp' h1 with h | h | ⟨h, -⟩
  · omega
  · -- `p' = p + 1`: the next vertex also lies on the face across `p`
    subst h
    by_cases hlast : p + 2 < H.ρ.faceLen (H.ρ.face D)
    · have h2 : H.ρ.fvert D (p + 2) ∈ H.ρ.faceVerts (H.ρ.nbr D p) := by
        rw [hX]
        exact S12.fvert_succ_mem_nbr H D (p + 1)
      rcases key (p + 2) hlast h2 with h | h | ⟨h, -⟩ <;> omega
    · have hpe : p + 2 = H.ρ.faceLen (H.ρ.face D) := by omega
      have h2 : H.ρ.fvert D 0 ∈ H.ρ.faceVerts (H.ρ.nbr D p) := by
        rw [hX, ← H.ρ.fvert_faceLen, ← hpe]
        exact S12.fvert_succ_mem_nbr H D (p + 1)
      rcases key 0 (by omega) h2 with h | h | ⟨-, h⟩ <;> omega
  · omega

end Erdos64.Planar.Top.R10F

end

#print axioms Erdos64.Planar.Top.R10F.star_tree
#print axioms Erdos64.Planar.Top.R10F.nbr_ne_of_lt
