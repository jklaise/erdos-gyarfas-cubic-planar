/-
Erdős Problem 64 for cubic planar graphs: at length 19, a 9-face next to `f` and a second 9-face next to `f` with a
3-face beside it close a cycle of length 32 (agent T54M, 2026-12-04).
-/
module

public import Erdos64.Planar.Top.R10FDisc16

/-!
# The 32-cycle at length 19

Let `f = face D` have length `19` and `g₁ = nbr D 0` length `9`. On the positions `t, t+1, t+2` of `f`
(`2 ≤ t ≤ 16`) let a 9-face `g₂` and a 3-face `T` be next to each other: `(9,3)` is `g₂ = nbr D t`,
`T = nbr D (t+1)` (`cyc32_93`), `(3,9)` is `T = nbr D t`, `g₂ = nbr D (t+1)` (`cyc32_39`). The walk along `f` with
the edge `0` replaced by the other 8 edges of `g₁`, and the two edges `t, t+1` replaced by 7 edges of `g₂` and one
edge of `T`, is a cycle of length `19 + 7 + 6 = 32` (`exists_isCyc_blocks`, two blocks). `noU7` forbids it.

* `nbr_off`: the vertices `2, …, L-1` of the face across an edge of a normal face are not on the face.
* `blk9_ok`: a block with 9 vertices (ends on `f`, 7 inner vertices off `f`) is `FaceBlock.OK`.
* `cyc32_core`: two blocks (positions `0, 1` and `t, t+1, t+2`) with 9 vertices each and disjoint vertices.
* `cyc32`: the block of `g₁` and a second block whose inner vertices lie on a 9-face `g₂ ≠ g₁`. The faces `g₁`,
  `g₂` have no common vertex (they are not adjacent: `9 + 9 = 2 + 2^4`, `not_faceAdj_of_sum`), and the vertices of
  `f` on `g₁` are the vertices `0`, `1` (`common_vertex_mem_edge`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The vertices `2, …, L-1` of the face across the edge `k` of a normal face are not on the face. -/
theorem nbr_off (H : HK.HKData G) (D : G.Dart) (hn : H.ρ.face D ∉ H.exc) (k L : ℕ)
    (hL : H.ρ.faceLen (H.ρ.nbr D k) = L) (i : ℕ) (h2 : 2 ≤ i) (hi : i < L) :
    H.ρ.fvert (H.ρ.fdart D k).symm i ∉ H.ρ.faceVerts (H.ρ.face D) := by
  intro hmem
  have hfg : H.ρ.face D ≠ H.ρ.nbr D k := S12.nbr_ne_face' H D k
  have he1 : (H.ρ.fdart D k).edge ∈ H.ρ.faceEdges (H.ρ.face D) := by
    have h := H.ρ.edge_mem_faceEdges (H.ρ.fdart D k)
    rw [H.ρ.face_fdart] at h
    exact h
  have he2 : (H.ρ.fdart D k).edge ∈ H.ρ.faceEdges (H.ρ.nbr D k) := H.ρ.edge_mem_faceEdges_symm _
  have h := H.common_vertex_mem_edge hfg (Or.inl hn) he1 he2 hmem
    (H.ρ.fvert_mem_faceVerts (H.ρ.fdart D k).symm i)
  rw [RotationSystem.mem_edge_iff] at h
  have hgl : H.ρ.faceLen (H.ρ.face (H.ρ.fdart D k).symm) = L := hL
  have hinj : ∀ j, j < L → H.ρ.fvert (H.ρ.fdart D k).symm i = H.ρ.fvert (H.ρ.fdart D k).symm j → i = j :=
    fun j hj e => H.ρ.fvert_injOn (H.ρ.fdart D k).symm (H.faceCycle _) (by rw [hgl]; exact hi)
      (by rw [hgl]; exact hj) e
  rcases h with h | h
  · have e1 : H.ρ.fvert (H.ρ.fdart D k).symm 1 = (H.ρ.fdart D k).fst :=
      (H.ρ.snd_fdart (H.ρ.fdart D k).symm 0).symm
    have := hinj 1 (by omega) (h.trans e1.symm)
    omega
  · have e0 : H.ρ.fvert (H.ρ.fdart D k).symm 0 = (H.ρ.fdart D k).snd := rfl
    have := hinj 0 (by omega) (h.trans e0.symm)
    omega

/-- A block with 9 vertices: the ends are the positions `s` and `s + p - 1` of `f`, the inner vertices `w 2, …, w 8`
are consecutive, distinct and off `f`. -/
theorem blk9_ok (H : HK.HKData G) (D : G.Dart) (s p : ℕ) (hp : 2 ≤ p) (hp9 : p ≤ 9) (w : ℕ → V)
    (hstep : ∀ j, G.Adj (w j) (w (j + 1)))
    (hA : G.Adj (H.ρ.fvert D s) (w 2)) (hB : G.Adj (w 8) (H.ρ.fvert D (s + p - 1)))
    (hw : ∀ i j, 2 ≤ i → i ≤ 8 → 2 ≤ j → j ≤ 8 → w i = w j → i = j)
    (hoff : ∀ i, 2 ≤ i → i ≤ 8 → w i ∉ H.ρ.faceVerts (H.ρ.face D))
    (hab : H.ρ.fvert D s ≠ H.ρ.fvert D (s + p - 1)) :
    (⟨s, p, [H.ρ.fvert D s, w 2, w 3, w 4, w 5, w 6, w 7, w 8, H.ρ.fvert D (s + p - 1)]⟩ :
      FaceBlock V).OK H D := by
  have ha : ∀ i, 2 ≤ i ∧ i ≤ 8 → H.ρ.fvert D s ≠ w i := fun i hi e =>
    hoff i hi.1 hi.2 (by rw [← e]; exact H.ρ.fvert_mem_faceVerts D s)
  have hb : ∀ i, 2 ≤ i ∧ i ≤ 8 → w i ≠ H.ρ.fvert D (s + p - 1) := fun i hi e =>
    hoff i hi.1 hi.2 (by rw [e]; exact H.ρ.fvert_mem_faceVerts D _)
  have hq : ∀ i j, 2 ≤ i ∧ i < j ∧ j ≤ 8 → w i ≠ w j := fun i j h e => by
    have := hw i j h.1 (by omega) (by omega) h.2.2 e
    omega
  refine ⟨hp, by simp only [List.length_cons, List.length_nil]; omega, ?_, ?_, rfl, rfl, ?_⟩
  · simp only [Erdos64.IsPath, and_true]
    exact ⟨hA, hstep 2, hstep 3, hstep 4, hstep 5, hstep 6, hstep 7, hB⟩
  · simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true, or_false]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hab⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    all_goals first
      | exact ha _ ⟨by norm_num, by norm_num⟩
      | exact hq _ _ ⟨by norm_num, by norm_num, by norm_num⟩
      | exact hb _ ⟨by norm_num, by norm_num⟩
  · intro x hx hxf
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by show 0 < p; omega,
        by show H.ρ.fvert D s = H.ρ.fvert D (s + 0); rw [Nat.add_zero]⟩
    all_goals first
      | exact absurd hxf (hoff _ (by norm_num) (by norm_num))
      | exact ⟨p - 1, by show p - 1 < p; omega, by
          show H.ρ.fvert D (s + p - 1) = H.ρ.fvert D (s + (p - 1)); rw [show s + (p - 1) = s + p - 1 by omega]⟩

/-- **The two-block cycle.** Blocks on the positions `0, 1` and `t, t+1, t+2` of a face of length 19, each with 9
vertices and with no common vertex, close a cycle of length `19 + 9 + 9 - 2 - 3 = 32`. -/
theorem cyc32_core (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 19) (t : ℕ) (ht2 : 2 ≤ t)
    (ht : t ≤ 16) (W1 W2 : List V) (h1 : (⟨0, 2, W1⟩ : FaceBlock V).OK H D)
    (h2 : (⟨t, 3, W2⟩ : FaceBlock V).OK H D) (hl1 : W1.length = 9) (hl2 : W2.length = 9)
    (hdisj : ∀ x ∈ W1, x ∉ W2) : False := by
  obtain ⟨l, hl, hlen⟩ := exists_isCyc_blocks H D [⟨0, 2, W1⟩, ⟨t, 3, W2⟩]
    (fun b hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact h1
      · exact h2)
    (by
      show 0 ≤ 0 ∧ 0 + 2 ≤ t ∧ t + 3 ≤ H.ρ.faceLen (H.ρ.face D)
      rw [hf]
      exact ⟨le_refl 0, by omega, by omega⟩)
    (List.pairwise_pair.2 hdisj)
  have hl32 : l.length = 32 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hl1, hl2, hf] at hlen
    omega
  exact H.noU7 l hl (by rw [hl32]; decide)

/-- **The 32-cycle.** A 9-face `g₁` across the edge `0` of `D` (`|f| = 19`) and a block on the positions
`t, t+1, t+2` whose 7 inner vertices lie on a 9-face across another edge `k`. -/
theorem cyc32 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 19)
    (hg1 : H.ρ.faceLen (H.ρ.nbr D 0) = 9) (k : ℕ) (hk0 : 0 < k) (hk : k < 19)
    (hg2 : H.ρ.faceLen (H.ρ.nbr D k) = 9) (t : ℕ) (ht2 : 2 ≤ t) (ht : t ≤ 16) (w : ℕ → V)
    (hw : ∀ i, 2 ≤ i → i ≤ 8 → w i ∈ H.ρ.faceVerts (H.ρ.nbr D k))
    (hW : (⟨t, 3, [H.ρ.fvert D t, w 2, w 3, w 4, w 5, w 6, w 7, w 8, H.ρ.fvert D (t + 3 - 1)]⟩ :
      FaceBlock V).OK H D) : False := by
  have hn : H.ρ.face D ∉ H.exc := fun h => by
    have := H.exc_len _ h
    omega
  -- the block of `g₁`
  have hgl : H.ρ.faceLen (H.ρ.face (H.ρ.fdart D 0).symm) = 9 := hg1
  have e1 : H.ρ.fvert (H.ρ.fdart D 0).symm 1 = H.ρ.fvert D 0 := (H.ρ.snd_fdart (H.ρ.fdart D 0).symm 0).symm
  have e0 : H.ρ.fvert (H.ρ.fdart D 0).symm 0 = H.ρ.fvert D (0 + 2 - 1) := H.ρ.snd_fdart D 0
  have hB1 : G.Adj (H.ρ.fvert (H.ρ.fdart D 0).symm 8) (H.ρ.fvert D (0 + 2 - 1)) := by
    have h := H.ρ.adj_fvert_succ (H.ρ.fdart D 0).symm 8
    rw [show 8 + 1 = 0 + 9 from rfl, H.ρ.fvert_add_len _ 9 hgl 0, e0] at h
    exact h
  have hW1 := blk9_ok H D 0 2 (by norm_num) (by norm_num) (H.ρ.fvert (H.ρ.fdart D 0).symm)
    (fun j => H.ρ.adj_fvert_succ (H.ρ.fdart D 0).symm j)
    (by rw [← e1]; exact H.ρ.adj_fvert_succ (H.ρ.fdart D 0).symm 1) hB1
    (fun i j _ _ _ _ e => H.ρ.fvert_injOn (H.ρ.fdart D 0).symm (H.faceCycle _) (by rw [hgl]; omega)
      (by rw [hgl]; omega) e)
    (fun i h2 h8 => nbr_off H D hn 0 9 hg1 i h2 (by omega))
    (fun e => by
      have := H.ρ.fvert_injOn D (H.faceCycle _) (by rw [hf]; norm_num) (by rw [hf]; norm_num) e
      omega)
  -- `g₁` and `g₂` have no common vertex
  have hne : H.ρ.nbr D 0 ≠ H.ρ.nbr D k := R10F.nbr_ne_of_lt H D (by omega) hn hk0 (by omega)
  have hdj := H.disjoint_faceVerts_of_not_faceAdj hne
    (H.not_faceAdj_of_sum 4 (by norm_num) (by norm_num) _ _ hne (by norm_num [hg1, hg2]))
  -- the vertices of `f` on `g₁` are the vertices `0` and `1`
  have hfg : H.ρ.face D ≠ H.ρ.nbr D 0 := S12.nbr_ne_face' H D 0
  have he1 : (H.ρ.fdart D 0).edge ∈ H.ρ.faceEdges (H.ρ.face D) := by
    have h := H.ρ.edge_mem_faceEdges (H.ρ.fdart D 0)
    rw [H.ρ.face_fdart] at h
    exact h
  have he2 : (H.ρ.fdart D 0).edge ∈ H.ρ.faceEdges (H.ρ.nbr D 0) := H.ρ.edge_mem_faceEdges_symm _
  have hon : ∀ j, j < 19 → H.ρ.fvert D j ∈ H.ρ.faceVerts (H.ρ.nbr D 0) → j = 0 ∨ j = 1 := by
    intro j hj hm
    have h := H.common_vertex_mem_edge hfg (Or.inl hn) he1 he2 (H.ρ.fvert_mem_faceVerts D j) hm
    rw [RotationSystem.mem_edge_iff, H.ρ.snd_fdart] at h
    rcases h with h | h
    · exact Or.inl (H.ρ.fvert_injOn D (H.faceCycle _) (by rw [hf]; exact hj) (by rw [hf]; norm_num) h)
    · exact Or.inr (H.ρ.fvert_injOn D (H.faceCycle _) (by rw [hf]; exact hj) (by rw [hf]; norm_num) h)
  refine cyc32_core H D hf t ht2 ht _ _ hW1 hW rfl rfl (fun x hx hx2 => ?_)
  -- `x` lies on `g₁`
  have hx1 : x ∈ H.ρ.faceVerts (H.ρ.nbr D 0) := by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← e1]
      exact H.ρ.fvert_mem_faceVerts _ 1
    all_goals first
      | (rw [← e0]; exact H.ρ.fvert_mem_faceVerts _ 0)
      | exact H.ρ.fvert_mem_faceVerts _ _
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx2
  rcases hx2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hon t (by omega) hx1 with h | h <;> omega
  all_goals first
    | exact Finset.disjoint_left.1 hdj hx1 (hw _ (by norm_num) (by norm_num))
    | (rcases hon (t + 3 - 1) (by omega) hx1 with h | h <;> omega)

/-- **The 32-cycle, form `(9,3)`**: `g₁ = nbr D 0`, `g₂ = nbr D t` (length 9) and `T = nbr D (t+1)` (length 3). -/
theorem cyc32_93 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 19)
    (hg1 : H.ρ.faceLen (H.ρ.nbr D 0) = 9) (t : ℕ) (ht2 : 2 ≤ t) (ht : t ≤ 16)
    (hg2 : H.ρ.faceLen (H.ρ.nbr D t) = 9) (hT : H.ρ.faceLen (H.ρ.nbr D (t + 1)) = 3) : False := by
  have hn : H.ρ.face D ∉ H.exc := fun h => by
    have := H.exc_len _ h
    omega
  have hgl : H.ρ.faceLen (H.ρ.face (H.ρ.fdart D t).symm) = 9 := hg2
  have hs1 : H.ρ.fdart (H.ρ.fdart D (t + 1)).symm 1 = H.ρ.spoke D (t + 1) := S12.fdart_symm_one H D (t + 1)
  have hs8 : H.ρ.fdart (H.ρ.fdart D t).symm 8 = (H.ρ.spoke D (t + 1)).symm :=
    S12.fdart_symm_last H D t 8 (by rw [hg2])
  have hT2 : H.ρ.fdart (H.ρ.fdart D (t + 1)).symm 2 = (H.ρ.spoke D (t + 1 + 1)).symm :=
    S12.fdart_symm_last H D (t + 1) 2 (by rw [hT])
  -- the vertex `8` of `g₂` is the apex of `T`; it is adjacent to the vertex `t + 2` of `f`
  have hB : G.Adj (H.ρ.fvert (H.ρ.fdart D t).symm 8) (H.ρ.fvert D (t + 3 - 1)) := by
    have h := (H.ρ.fdart (H.ρ.fdart D (t + 1)).symm 2).adj
    have e1 : (H.ρ.fdart (H.ρ.fdart D (t + 1)).symm 2).fst = H.ρ.fvert (H.ρ.fdart D t).symm 8 := by
      have h' := H.ρ.snd_fdart (H.ρ.fdart D (t + 1)).symm 1
      rw [hs1] at h'
      show _ = (H.ρ.fdart (H.ρ.fdart D t).symm 8).fst
      rw [hs8]
      exact h'.symm
    have e2 : (H.ρ.fdart (H.ρ.fdart D (t + 1)).symm 2).snd = H.ρ.fvert D (t + 3 - 1) := by
      rw [hT2, show t + 3 - 1 = t + 1 + 1 by omega]
      exact H.ρ.fst_spoke D (t + 1 + 1)
    rw [e1, e2] at h
    exact h
  have e1 : H.ρ.fvert (H.ρ.fdart D t).symm 1 = H.ρ.fvert D t := (H.ρ.snd_fdart (H.ρ.fdart D t).symm 0).symm
  exact cyc32 H D hf hg1 t (by omega) (by omega) hg2 t ht2 ht (H.ρ.fvert (H.ρ.fdart D t).symm)
    (fun i _ _ => H.ρ.fvert_mem_faceVerts (H.ρ.fdart D t).symm i)
    (blk9_ok H D t 3 (by norm_num) (by norm_num) (H.ρ.fvert (H.ρ.fdart D t).symm)
      (fun j => H.ρ.adj_fvert_succ (H.ρ.fdart D t).symm j)
      (by rw [← e1]; exact H.ρ.adj_fvert_succ (H.ρ.fdart D t).symm 1) hB
      (fun i j _ _ _ _ e => H.ρ.fvert_injOn (H.ρ.fdart D t).symm (H.faceCycle _) (by rw [hgl]; omega)
        (by rw [hgl]; omega) e)
      (fun i h2 h8 => nbr_off H D hn t 9 hg2 i h2 (by omega))
      (fun e => by
        have := H.ρ.fvert_injOn D (H.faceCycle _) (by rw [hf]; omega) (by rw [hf]; omega) e
        omega))

/-- **The 32-cycle, form `(3,9)`**: `g₁ = nbr D 0`, `T = nbr D t` (length 3) and `g₂ = nbr D (t+1)` (length 9). -/
theorem cyc32_39 (H : HK.HKData G) (D : G.Dart) (hf : H.ρ.faceLen (H.ρ.face D) = 19)
    (hg1 : H.ρ.faceLen (H.ρ.nbr D 0) = 9) (t : ℕ) (ht2 : 2 ≤ t) (ht : t ≤ 16)
    (hT : H.ρ.faceLen (H.ρ.nbr D t) = 3) (hg2 : H.ρ.faceLen (H.ρ.nbr D (t + 1)) = 9) : False := by
  have hn : H.ρ.face D ∉ H.exc := fun h => by
    have := H.exc_len _ h
    omega
  have hgl : H.ρ.faceLen (H.ρ.face (H.ρ.fdart D (t + 1)).symm) = 9 := hg2
  have hT1 : H.ρ.fdart (H.ρ.fdart D t).symm 1 = H.ρ.spoke D t := S12.fdart_symm_one H D t
  have hT2 : H.ρ.fdart (H.ρ.fdart D t).symm 2 = (H.ρ.spoke D (t + 1)).symm :=
    S12.fdart_symm_last H D t 2 (by rw [hT])
  have hu1 : H.ρ.fdart (H.ρ.fdart D (t + 1)).symm 1 = H.ρ.spoke D (t + 1) := S12.fdart_symm_one H D (t + 1)
  -- the vertex `2` of `g₂` is the apex of `T`; it is adjacent to the vertex `t` of `f`
  have hA : G.Adj (H.ρ.fvert D t) (H.ρ.fvert (H.ρ.fdart D (t + 1)).symm 2) := by
    have h1 : (H.ρ.spoke D t).snd = H.ρ.fvert (H.ρ.fdart D t).symm 2 := by
      have h := H.ρ.snd_fdart (H.ρ.fdart D t).symm 1
      rw [hT1] at h
      exact h
    have h2 : (H.ρ.spoke D (t + 1)).snd = H.ρ.fvert (H.ρ.fdart D (t + 1)).symm 2 := by
      have h := H.ρ.snd_fdart (H.ρ.fdart D (t + 1)).symm 1
      rw [hu1] at h
      exact h
    have h3 : H.ρ.fvert (H.ρ.fdart D t).symm 2 = (H.ρ.spoke D (t + 1)).snd := by
      show (H.ρ.fdart (H.ρ.fdart D t).symm 2).fst = _
      rw [hT2]
      rfl
    have h := (H.ρ.spoke D t).adj
    rw [H.ρ.fst_spoke, h1, h3, h2] at h
    exact h
  have hB : G.Adj (H.ρ.fvert (H.ρ.fdart D (t + 1)).symm 8) (H.ρ.fvert D (t + 3 - 1)) := by
    have h := H.ρ.adj_fvert_succ (H.ρ.fdart D (t + 1)).symm 8
    rw [show 8 + 1 = 0 + 9 from rfl, H.ρ.fvert_add_len _ 9 hgl 0] at h
    rw [show t + 3 - 1 = t + 1 + 1 by omega, ← H.ρ.snd_fdart D (t + 1)]
    exact h
  exact cyc32 H D hf hg1 (t + 1) (by omega) (by omega) hg2 t ht2 ht (H.ρ.fvert (H.ρ.fdart D (t + 1)).symm)
    (fun i _ _ => H.ρ.fvert_mem_faceVerts (H.ρ.fdart D (t + 1)).symm i)
    (blk9_ok H D t 3 (by norm_num) (by norm_num) (H.ρ.fvert (H.ρ.fdart D (t + 1)).symm)
      (fun j => H.ρ.adj_fvert_succ (H.ρ.fdart D (t + 1)).symm j) hA hB
      (fun i j _ _ _ _ e => H.ρ.fvert_injOn (H.ρ.fdart D (t + 1)).symm (H.faceCycle _) (by rw [hgl]; omega)
        (by rw [hgl]; omega) e)
      (fun i h2 h8 => nbr_off H D hn (t + 1) 9 hg2 i h2 (by omega))
      (fun e => by
        have := H.ρ.fvert_injOn D (H.faceCycle _) (by rw [hf]; omega) (by rw [hf]; omega) e
        omega))

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.nbr_off
#print axioms Erdos64.Planar.Top.T54M.blk9_ok
#print axioms Erdos64.Planar.Top.T54M.cyc32_core
#print axioms Erdos64.Planar.Top.T54M.cyc32
#print axioms Erdos64.Planar.Top.T54M.cyc32_93
#print axioms Erdos64.Planar.Top.T54M.cyc32_39
