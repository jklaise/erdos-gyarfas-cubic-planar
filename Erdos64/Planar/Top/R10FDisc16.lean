/-
Erdős Problem 64 for cubic planar graphs: a face of length 10 next to a face of length 10 between two 3-faces closes a
16-cycle (agent R10F, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.R10FStar
public import Erdos64.Planar.HK.S4.MrowCompose

/-!
# The disc `f + g + T + T'`

Let `f = face D` have length `10`, and let the faces across the edges `0`, `1`, `2` of `f` be a `3`-face `T`, a face
`g` of length `10` and a `3`-face `T'`. The walk from the vertex `0` of `f` over the apex `t` of `T`, along `g` to the
apex `t'` of `T'`, and to the vertex `3` of `f` has `10` vertices and replaces the `4` vertices `0, 1, 2, 3` of `f`
(`exists_isCyc_blocks`, one block). The cycle has length `10 + 10 - 4 = 16`, which `noU7` forbids (`disc16`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F

open SimpleGraph Finset HK.S5 HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem disc16 (H : HK.HKData G) (D : G.Dart) (h10 : H.ρ.faceLen (H.ρ.face D) = 10)
    (hT : H.ρ.faceLen (H.ρ.nbr D 0) = 3) (hg : H.ρ.faceLen (H.ρ.nbr D 1) = 10)
    (hT' : H.ρ.faceLen (H.ρ.nbr D 2) = 3) : False := by
  -- the darts around the apexes
  have hs1 : H.ρ.fdart (H.ρ.fdart D 1).symm 1 = H.ρ.spoke D 1 := S12.fdart_symm_one H D 1
  have hs9 : H.ρ.fdart (H.ρ.fdart D 1).symm 9 = (H.ρ.spoke D 2).symm :=
    S12.fdart_symm_last H D 1 9 (by rw [hg])
  have hT1 : H.ρ.fdart (H.ρ.fdart D 0).symm 1 = H.ρ.spoke D 0 := S12.fdart_symm_one H D 0
  have hT2 : H.ρ.fdart (H.ρ.fdart D 0).symm 2 = (H.ρ.spoke D 1).symm :=
    S12.fdart_symm_last H D 0 2 (by rw [hT])
  have hU1 : H.ρ.fdart (H.ρ.fdart D 2).symm 1 = H.ρ.spoke D 2 := S12.fdart_symm_one H D 2
  have hU2 : H.ρ.fdart (H.ρ.fdart D 2).symm 2 = (H.ρ.spoke D 3).symm :=
    S12.fdart_symm_last H D 2 2 (by rw [hT'])
  -- vertices of `g` (from the dart `(fdart D 1).symm`)
  have hg2 : H.ρ.fvert (H.ρ.fdart D 1).symm 2 = (H.ρ.spoke D 1).snd := by
    have h := H.ρ.snd_fdart (H.ρ.fdart D 1).symm 1
    rw [hs1] at h
    exact h.symm
  have hg9 : H.ρ.fvert (H.ρ.fdart D 1).symm 9 = (H.ρ.spoke D 2).snd := by
    show (H.ρ.fdart (H.ρ.fdart D 1).symm 9).fst = _
    rw [hs9]
    rfl
  have hg0 : H.ρ.fvert (H.ρ.fdart D 1).symm 0 = H.ρ.fvert D 2 := by
    show (H.ρ.fdart D 1).snd = _
    exact H.ρ.snd_fdart D 1
  have hg1 : H.ρ.fvert (H.ρ.fdart D 1).symm 1 = H.ρ.fvert D 1 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart D 1).symm 0
    exact h.symm
  -- the two edges at the apexes
  have hadj0 : G.Adj (H.ρ.fvert D 0) (H.ρ.spoke D 1).snd := by
    have h := (H.ρ.spoke D 0).adj
    rw [H.ρ.fst_spoke] at h
    have e : (H.ρ.spoke D 0).snd = (H.ρ.spoke D 1).snd := by
      rw [← hT1, H.ρ.snd_fdart]
      show (H.ρ.fdart (H.ρ.fdart D 0).symm 2).fst = _
      rw [hT2]
      rfl
    rw [e] at h
    exact h
  have hadj9 : G.Adj (H.ρ.spoke D 2).snd (H.ρ.fvert D 3) := by
    have h := (H.ρ.fdart (H.ρ.fdart D 2).symm 2).adj
    have e1 : (H.ρ.fdart (H.ρ.fdart D 2).symm 2).fst = (H.ρ.spoke D 2).snd := by
      have h' := H.ρ.snd_fdart (H.ρ.fdart D 2).symm 1
      rw [hU1] at h'
      exact h'.symm
    have e2 : (H.ρ.fdart (H.ρ.fdart D 2).symm 2).snd = H.ρ.fvert D 3 := by
      rw [hU2]
      exact H.ρ.fst_spoke D 3
    rw [e1, e2] at h
    exact h
  have hstep : ∀ i, G.Adj (H.ρ.fvert (H.ρ.fdart D 1).symm i) (H.ρ.fvert (H.ρ.fdart D 1).symm (i + 1)) := by
    intro i
    have h := (H.ρ.fdart (H.ρ.fdart D 1).symm i).adj
    rw [H.ρ.snd_fdart] at h
    exact h
  -- injectivity on `f` and on `g`
  have hgl : H.ρ.faceLen (H.ρ.face (H.ρ.fdart D 1).symm) = 10 := hg
  have hinjg : ∀ i j, i < 10 → j < 10 →
      H.ρ.fvert (H.ρ.fdart D 1).symm i = H.ρ.fvert (H.ρ.fdart D 1).symm j → i = j := fun i j hi hj h =>
    H.ρ.fvert_injOn (H.ρ.fdart D 1).symm (H.faceCycle _) (by rw [hgl]; exact hi) (by rw [hgl]; exact hj) h
  have hinjf : ∀ i j, i < 10 → j < 10 → H.ρ.fvert D i = H.ρ.fvert D j → i = j := fun i j hi hj h =>
    H.ρ.fvert_injOn D (H.faceCycle _) (by rw [h10]; exact hi) (by rw [h10]; exact hj) h
  -- a vertex of `f` on `g` is the vertex `1` or `2` of `f`
  have hne : H.ρ.face D ∉ H.exc := fun h => by
    have := H.exc_len _ h
    omega
  have hfg : H.ρ.face D ≠ H.ρ.nbr D 1 := S12.nbr_ne_face' H D 1
  have he1 : (H.ρ.fdart D 1).edge ∈ H.ρ.faceEdges (H.ρ.face D) := by
    have h := H.ρ.edge_mem_faceEdges (H.ρ.fdart D 1)
    rw [H.ρ.face_fdart] at h
    exact h
  have he2 : (H.ρ.fdart D 1).edge ∈ H.ρ.faceEdges (H.ρ.nbr D 1) := H.ρ.edge_mem_faceEdges_symm _
  have hon : ∀ x, x ∈ H.ρ.faceVerts (H.ρ.face D) → x ∈ H.ρ.faceVerts (H.ρ.nbr D 1) →
      x = H.ρ.fvert D 1 ∨ x = H.ρ.fvert D 2 := by
    intro x hxf hxg
    have h := H.common_vertex_mem_edge hfg (Or.inl hne) he1 he2 hxf hxg
    rw [RotationSystem.mem_edge_iff, H.ρ.snd_fdart] at h
    exact h
  have hgv : ∀ i, H.ρ.fvert (H.ρ.fdart D 1).symm i ∈ H.ρ.faceVerts (H.ρ.nbr D 1) :=
    fun i => H.ρ.fvert_mem_faceVerts (H.ρ.fdart D 1).symm i
  -- the replacement walk
  let W : List V := [H.ρ.fvert D 0, H.ρ.fvert (H.ρ.fdart D 1).symm 2, H.ρ.fvert (H.ρ.fdart D 1).symm 3,
    H.ρ.fvert (H.ρ.fdart D 1).symm 4, H.ρ.fvert (H.ρ.fdart D 1).symm 5, H.ρ.fvert (H.ρ.fdart D 1).symm 6,
    H.ρ.fvert (H.ρ.fdart D 1).symm 7, H.ρ.fvert (H.ρ.fdart D 1).symm 8, H.ρ.fvert (H.ρ.fdart D 1).symm 9,
    H.ρ.fvert D 3]
  -- vertices `2..9` of `g` are not on `f`
  have hoff : ∀ i, 2 ≤ i → i < 10 → H.ρ.fvert (H.ρ.fdart D 1).symm i ∉ H.ρ.faceVerts (H.ρ.face D) := by
    intro i h2 hi hmem
    rcases hon _ hmem (hgv i) with h | h
    · rw [← hg1] at h
      have := hinjg i 1 hi (by norm_num) h
      omega
    · rw [← hg0] at h
      have := hinjg i 0 hi (by norm_num) h
      omega
  -- the vertices `0` and `3` of `f` are not on `g`
  have h0g : ∀ i, i < 10 → H.ρ.fvert (H.ρ.fdart D 1).symm i ≠ H.ρ.fvert D 0 := by
    intro i hi h
    have hm : H.ρ.fvert D 0 ∈ H.ρ.faceVerts (H.ρ.nbr D 1) := by rw [← h]; exact hgv i
    rcases hon _ (H.ρ.fvert_mem_faceVerts D 0) hm with h' | h'
    · have := hinjf 0 1 (by norm_num) (by norm_num) h'
      omega
    · have := hinjf 0 2 (by norm_num) (by norm_num) h'
      omega
  have h3g : ∀ i, i < 10 → H.ρ.fvert (H.ρ.fdart D 1).symm i ≠ H.ρ.fvert D 3 := by
    intro i hi h
    have hm : H.ρ.fvert D 3 ∈ H.ρ.faceVerts (H.ρ.nbr D 1) := by rw [← h]; exact hgv i
    rcases hon _ (H.ρ.fvert_mem_faceVerts D 3) hm with h' | h'
    · have := hinjf 3 1 (by norm_num) (by norm_num) h'
      omega
    · have := hinjf 3 2 (by norm_num) (by norm_num) h'
      omega
  have h03 : H.ρ.fvert D 0 ≠ H.ρ.fvert D 3 := fun h => by
    have := hinjf 0 3 (by norm_num) (by norm_num) h
    omega
  have hgg : ∀ i j, i < 10 → j < 10 → i ≠ j →
      H.ρ.fvert (H.ρ.fdart D 1).symm i ≠ H.ρ.fvert (H.ρ.fdart D 1).symm j :=
    fun i j hi hj hij h => hij (hinjg i j hi hj h)
  have hpath : Erdos64.IsPath G.Adj W := by
    simp only [W, Erdos64.IsPath, and_true]
    refine ⟨?_, hstep 2, hstep 3, hstep 4, hstep 5, hstep 6, hstep 7, hstep 8, ?_⟩
    · rw [hg2]
      exact hadj0
    · rw [hg9]
      exact hadj9
  have hnodup : W.Nodup := by
    simp only [W, List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨(h0g 2 (by norm_num)).symm, (h0g 3 (by norm_num)).symm, (h0g 4 (by norm_num)).symm,
      (h0g 5 (by norm_num)).symm, (h0g 6 (by norm_num)).symm, (h0g 7 (by norm_num)).symm,
      (h0g 8 (by norm_num)).symm, (h0g 9 (by norm_num)).symm, h03⟩, ?_⟩
    refine ⟨⟨hgg 2 3 (by norm_num) (by norm_num) (by norm_num), hgg 2 4 (by norm_num) (by norm_num) (by norm_num),
      hgg 2 5 (by norm_num) (by norm_num) (by norm_num), hgg 2 6 (by norm_num) (by norm_num) (by norm_num),
      hgg 2 7 (by norm_num) (by norm_num) (by norm_num), hgg 2 8 (by norm_num) (by norm_num) (by norm_num),
      hgg 2 9 (by norm_num) (by norm_num) (by norm_num), h3g 2 (by norm_num)⟩, ?_⟩
    refine ⟨⟨hgg 3 4 (by norm_num) (by norm_num) (by norm_num), hgg 3 5 (by norm_num) (by norm_num) (by norm_num),
      hgg 3 6 (by norm_num) (by norm_num) (by norm_num), hgg 3 7 (by norm_num) (by norm_num) (by norm_num),
      hgg 3 8 (by norm_num) (by norm_num) (by norm_num), hgg 3 9 (by norm_num) (by norm_num) (by norm_num),
      h3g 3 (by norm_num)⟩, ?_⟩
    refine ⟨⟨hgg 4 5 (by norm_num) (by norm_num) (by norm_num), hgg 4 6 (by norm_num) (by norm_num) (by norm_num),
      hgg 4 7 (by norm_num) (by norm_num) (by norm_num), hgg 4 8 (by norm_num) (by norm_num) (by norm_num),
      hgg 4 9 (by norm_num) (by norm_num) (by norm_num), h3g 4 (by norm_num)⟩, ?_⟩
    refine ⟨⟨hgg 5 6 (by norm_num) (by norm_num) (by norm_num), hgg 5 7 (by norm_num) (by norm_num) (by norm_num),
      hgg 5 8 (by norm_num) (by norm_num) (by norm_num), hgg 5 9 (by norm_num) (by norm_num) (by norm_num),
      h3g 5 (by norm_num)⟩, ?_⟩
    refine ⟨⟨hgg 6 7 (by norm_num) (by norm_num) (by norm_num), hgg 6 8 (by norm_num) (by norm_num) (by norm_num),
      hgg 6 9 (by norm_num) (by norm_num) (by norm_num), h3g 6 (by norm_num)⟩, ?_⟩
    refine ⟨⟨hgg 7 8 (by norm_num) (by norm_num) (by norm_num), hgg 7 9 (by norm_num) (by norm_num) (by norm_num),
      h3g 7 (by norm_num)⟩, ?_⟩
    refine ⟨⟨hgg 8 9 (by norm_num) (by norm_num) (by norm_num), h3g 8 (by norm_num)⟩, ?_⟩
    exact h3g 9 (by norm_num)
  have hblock : (⟨0, 4, W⟩ : FaceBlock V).OK H D := by
    refine ⟨by norm_num, by simp [W], hpath, hnodup, rfl, rfl, ?_⟩
    intro x hx hxf
    simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by norm_num, rfl⟩
    · exact absurd hxf (hoff 2 (by norm_num) (by norm_num))
    · exact absurd hxf (hoff 3 (by norm_num) (by norm_num))
    · exact absurd hxf (hoff 4 (by norm_num) (by norm_num))
    · exact absurd hxf (hoff 5 (by norm_num) (by norm_num))
    · exact absurd hxf (hoff 6 (by norm_num) (by norm_num))
    · exact absurd hxf (hoff 7 (by norm_num) (by norm_num))
    · exact absurd hxf (hoff 8 (by norm_num) (by norm_num))
    · exact absurd hxf (hoff 9 (by norm_num) (by norm_num))
    · exact ⟨3, by norm_num, rfl⟩
  obtain ⟨l, hl, hlen⟩ := exists_isCyc_blocks H D [⟨0, 4, W⟩]
    (fun b hb => by rw [List.mem_singleton] at hb; rw [hb]; exact hblock)
    (by
      show 0 ≤ 0 ∧ 0 + 4 ≤ H.ρ.faceLen (H.ρ.face D)
      rw [h10]
      norm_num)
    (List.pairwise_singleton _ _)
  have hl16 : l.length = 16 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hlen
    rw [h10] at hlen
    have hW : W.length = 10 := rfl
    simp only [hW] at hlen
    omega
  exact H.noU7 l hl (by rw [hl16]; decide)

end Erdos64.Planar.Top.R10F

end

#print axioms Erdos64.Planar.Top.R10F.disc16
