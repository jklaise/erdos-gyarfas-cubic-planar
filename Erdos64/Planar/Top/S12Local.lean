/-
Erdős Problem 64 for cubic planar graphs: local lemmas at a face of length 12 (agent S12, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.M3Use
public import Erdos64.Planar.HK.S2.BaseItems
public import Erdos64.Planar.HK.S5.Three3
public import Erdos64.Planar.HK.S3.ConstructCluster
public import Erdos64.Planar.HK.S3.LeafItems

/-!
# Local lemmas at a face of length 12

* Darts around a face: `fdart_rebase` (on a face of length 12 the darts of `fdart d 11` are the darts of `d`,
  shifted by one), `rot_rot_fdart_succ`, `ownAmt_succ`, `nbr_symm_one`, `nbr_symm_last` (the first and the last
  neighbour of the face across an edge of `f`).
* At a face of length 12 no neighbour face has length 6 (`nbr_ne_six`), so every link into the face is zero
  (`lnk_zero12`): every link pattern of `lnk` needs `nz (rot (rot x)) 0 = 6`, the length of a face at the vertex
  next to the face.
* `dir5` is zero when the 5-face has a 3-neighbour, and at most `1/3` when `nz 1` is not 6.
* The rule tables at a receiver of length 12 (`own3x`, `ownx3`, `own5x`, `ownx5`, `T3_x5`, `T3_5x`) and the
  bounds used for the keys 1-4.
* `sep_core` (Lemma 1.3): a 3-face across an edge of `f` and a face across another edge of `f`, the two edges
  without a common end, are distinct and not adjacent.
* `pn3`: the only 3-faces adjacent to the 5-face of a `(3,5,3)` window are its two 3-faces.
* The rows of the types of keys 1-4 (`rows_k1`, `rows_k2f`, `rows_k2t`, `rows_k3`, `rows_k4`).
* `exists_cluster_five_three`: the mirror of `exists_cluster_three_five` (type `(5,3)`), and `nlp_false`
  (a cluster of `Π_f` with one face is not contained in a cluster with one more face).
-/

@[expose] public section

namespace Erdos64.Planar.Top.S12

open SimpleGraph Finset HK.S5 HK.S3
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Darts around a face -/

theorem fdart_fdart' (H : HK.HKData G) (d : G.Dart) (j k : ℕ) :
    H.ρ.fdart (H.ρ.fdart d j) k = H.ρ.fdart d (k + j) := by
  unfold RotationSystem.fdart
  rw [← Function.iterate_add_apply]

/-- On a face of length 12 the darts of `fdart d 11` are the darts of `d`, shifted by one. -/
theorem fdart_rebase (H : HK.HKData G) (d : G.Dart) (hL : H.ρ.faceLen (H.ρ.face d) = 12) (k : ℕ) :
    H.ρ.fdart (H.ρ.fdart d 11) (k + 1) = H.ρ.fdart d k := by
  rw [fdart_fdart', show k + 1 + 11 = k + H.ρ.faceLen (H.ρ.face d) by omega, H.ρ.fdart_add_faceLen]

/-- The third dart at the vertex `j + 1` of a face is the reverse of the dart `j`. -/
theorem rot_rot_fdart_succ (H : HK.HKData G) (d : G.Dart) (j : ℕ) :
    H.ρ.rot (H.ρ.rot (H.ρ.fdart d (j + 1))) = (H.ρ.fdart d j).symm := by
  rw [H.ρ.fdart_succ, H.ρ.facePerm_apply]
  exact H.ρ.rot_rot_rot H.cubic _

/-- The own amount at the vertex `j + 1` of a face: the three faces there are the face, the face across the
edge `j + 1` and the face across the edge `j`. -/
theorem ownAmt_succ (H : HK.HKData G) (d : G.Dart) (j : ℕ) :
    ownAmt H (H.ρ.fdart d (j + 1)) = ownVal (H.ρ.faceLen (H.ρ.face d))
      (H.ρ.faceLen (H.ρ.nbr d (j + 1))) (H.ρ.faceLen (H.ρ.nbr d j))
      (R14b H (H.ρ.fvert d (j + 1))) := by
  unfold ownAmt
  rw [H.ρ.face_fdart, rot_rot_fdart_succ H d j, H.ρ.face_rot]
  rfl

theorem fdart_symm_one (H : HK.HKData G) (d : G.Dart) (k : ℕ) :
    H.ρ.fdart (H.ρ.fdart d k).symm 1 = H.ρ.spoke d k := by
  show H.ρ.fdart (H.ρ.fdart d k).symm (0 + 1) = _
  rw [H.ρ.fdart_succ, H.ρ.fdart_zero, H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm]
  rfl

/-- The first neighbour (after the face itself) of the face across the edge `j + 1`. -/
theorem nbr_symm_one (H : HK.HKData G) (d : G.Dart) (j : ℕ) :
    H.ρ.nbr (H.ρ.fdart d (j + 1)).symm 1 = H.ρ.nbr d j := by
  show H.ρ.face (H.ρ.fdart (H.ρ.fdart d (j + 1)).symm 1).symm = _
  rw [fdart_symm_one, H.ρ.face_spoke_succ_symm d H.cubic j]

/-- The last dart of the face across the edge `k` is the reverse of the spoke at the vertex `k + 1`. -/
theorem fdart_symm_last (H : HK.HKData G) (d : G.Dart) (k len : ℕ)
    (hlen : H.ρ.faceLen (H.ρ.nbr d k) = len + 1) :
    H.ρ.fdart (H.ρ.fdart d k).symm len = (H.ρ.spoke d (k + 1)).symm := by
  apply H.ρ.facePerm.injective
  have h1 : H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart d k).symm len) = (H.ρ.fdart d k).symm := by
    rw [← H.ρ.fdart_succ]
    have h2 := H.ρ.fdart_faceLen (H.ρ.fdart d k).symm
    have h3 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d k).symm) = len + 1 := hlen
    rw [h3] at h2
    exact h2
  rw [h1, H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm]
  exact (rot_rot_fdart_succ H d k).symm

/-- The last neighbour of the face across the edge `k` is the face across the edge `k + 1`. -/
theorem nbr_symm_last (H : HK.HKData G) (d : G.Dart) (k len : ℕ)
    (hlen : H.ρ.faceLen (H.ρ.nbr d k) = len + 1) :
    H.ρ.nbr (H.ρ.fdart d k).symm len = H.ρ.nbr d (k + 1) := by
  show H.ρ.face (H.ρ.fdart (H.ρ.fdart d k).symm len).symm = _
  rw [fdart_symm_last H d k len hlen, SimpleGraph.Dart.symm_symm, H.ρ.face_spoke]

theorem nz_symm_zero (H : HK.HKData G) (d : G.Dart) (k : ℕ) :
    nz H (H.ρ.fdart d k).symm 0 = H.ρ.faceLen (H.ρ.face d) := by
  unfold nz RotationSystem.nbr
  rw [H.ρ.fdart_zero, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart]

theorem nz_symm_one (H : HK.HKData G) (d : G.Dart) (j : ℕ) :
    nz H (H.ρ.fdart d (j + 1)).symm 1 = H.ρ.faceLen (H.ρ.nbr d j) := by
  show H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart d (j + 1)).symm 1) = _
  rw [nbr_symm_one]

theorem nz_symm_last (H : HK.HKData G) (d : G.Dart) (k len : ℕ)
    (hlen : H.ρ.faceLen (H.ρ.nbr d k) = len + 1) :
    nz H (H.ρ.fdart d k).symm len = H.ρ.faceLen (H.ρ.nbr d (k + 1)) := by
  show H.ρ.faceLen (H.ρ.nbr (H.ρ.fdart d k).symm len) = _
  rw [nbr_symm_last H d k len hlen]

/-! ### Vertices on the faces next to a face -/

theorem fvert_mem_nbr (H : HK.HKData G) (d : G.Dart) (j : ℕ) :
    H.ρ.fvert d j ∈ H.ρ.faceVerts (H.ρ.nbr d j) := by
  have h := H.ρ.fst_mem_faceVerts (H.ρ.spoke d j)
  rw [H.ρ.fst_spoke, H.ρ.face_spoke] at h
  exact h

theorem fvert_succ_mem_nbr (H : HK.HKData G) (d : G.Dart) (j : ℕ) :
    H.ρ.fvert d (j + 1) ∈ H.ρ.faceVerts (H.ρ.nbr d j) := by
  rw [← H.ρ.snd_fdart]
  exact H.ρ.fst_mem_faceVerts (H.ρ.fdart d j).symm

theorem spoke_snd_mem_nbr (H : HK.HKData G) (d : G.Dart) (j : ℕ) :
    (H.ρ.spoke d j).snd ∈ H.ρ.faceVerts (H.ρ.nbr d j) := by
  have h := H.ρ.snd_mem_faceVerts (H.ρ.spoke d j)
  rw [H.ρ.face_spoke] at h
  exact h

theorem spoke_succ_snd_mem_nbr (H : HK.HKData G) (d : G.Dart) (j : ℕ) :
    (H.ρ.spoke d (j + 1)).snd ∈ H.ρ.faceVerts (H.ρ.nbr d j) := by
  have h := H.ρ.fst_mem_faceVerts (H.ρ.spoke d (j + 1)).symm
  rw [H.ρ.face_spoke_succ_symm d H.cubic j] at h
  exact h

/-! ### Adjacent faces -/

/-- The face across an edge is adjacent to the face. -/
theorem faceAdj_nbr (H : HK.HKData G) (d : G.Dart) (j : ℕ) :
    H.FaceAdj (H.ρ.nbr d j) (H.ρ.face d) := by
  refine ⟨(H.ρ.fdart d j).edge, H.ρ.edge_mem_faceEdges_symm _, ?_⟩
  have h := H.ρ.edge_mem_faceEdges (H.ρ.fdart d j)
  rw [H.ρ.face_fdart] at h
  exact h

/-- The faces across two consecutive edges share the spoke between them. -/
theorem faceAdj_spoke (H : HK.HKData G) (d : G.Dart) (j : ℕ) :
    H.FaceAdj (H.ρ.nbr d (j + 1)) (H.ρ.nbr d j) := by
  refine ⟨(H.ρ.spoke d (j + 1)).edge, ?_, ?_⟩
  · have h := H.ρ.edge_mem_faceEdges (H.ρ.spoke d (j + 1))
    rw [H.ρ.face_spoke] at h
    exact h
  · have h := H.ρ.edge_mem_faceEdges_symm (H.ρ.spoke d (j + 1))
    rw [H.ρ.face_spoke_succ_symm d H.cubic j] at h
    exact h

theorem nbr_ne_face' (H : HK.HKData G) (d : G.Dart) (j : ℕ) : H.ρ.face d ≠ H.ρ.nbr d j := by
  intro h
  have h' := H.face_ne_face_symm (H.ρ.fdart d j)
  rw [H.ρ.face_fdart] at h'
  exact h' h

/-- At a face of length 12 no neighbour face has length 6 (`12 + 6 = 2 + 16`). -/
theorem nbr_ne_six (H : HK.HKData G) (d : G.Dart) (hL : H.ρ.faceLen (H.ρ.face d) = 12) (j : ℕ) :
    H.ρ.faceLen (H.ρ.nbr d j) ≠ 6 := by
  intro h6
  refine H.not_faceAdj_of_sum 4 (by norm_num) (by norm_num) _ _ (nbr_ne_face' H d j) ?_
    (H.faceAdj_comm (faceAdj_nbr H d j))
  rw [hL, h6] <;> norm_num

/-- Two 3-faces with a common vertex are equal (two distinct ones would be adjacent, [HK] 2.3(1)). -/
theorem tri_eq_of_common (H : HK.HKData G) (g T : H.ρ.Face) (hg : H.ρ.faceLen g = 3)
    (hT : H.ρ.faceLen T = 3) (u : V) (hug : u ∈ H.ρ.faceVerts g) (huT : u ∈ H.ρ.faceVerts T) :
    g = T := by
  by_contra hne
  obtain ⟨e', h1, h2, -⟩ := H.ρ.exists_common_edge H.cubic hne hug huT
  exact H.item23_one g T hg hT hne ⟨e', h1, h2⟩

/-! ### Links, direct amounts -/

theorem nz_rot_rot_zero (H : HK.HKData G) (x : G.Dart) :
    nz H (H.ρ.rot (H.ρ.rot x)) 0 = H.ρ.faceLen (H.ρ.face x) := by
  unfold nz RotationSystem.nbr
  rw [H.ρ.fdart_zero, ← H.ρ.face_rot, H.ρ.rot_rot_rot H.cubic]

theorem lnk_spoke_succ (H : HK.HKData G) (d : G.Dart) (j : ℕ)
    (h6 : H.ρ.faceLen (H.ρ.nbr d j) ≠ 6) : lnk H (H.ρ.spoke d (j + 1)).symm = 0 := by
  by_contra hx
  obtain ⟨-, hcase⟩ := m3b_lnk_cases H _ hx
  have hz : nz H (H.ρ.rot (H.ρ.rot (H.ρ.spoke d (j + 1)).symm)) 0 ≠ 6 := by
    rw [nz_rot_rot_zero, H.ρ.face_spoke_succ_symm d H.cubic j]
    exact h6
  rcases hcase with h | h | h
  · exact hz h.2.1
  · exact hz h.2.1
  · exact hz (h.2 0 (by norm_num))

/-- **At a face of length 12 every link into the face is zero.** -/
theorem lnk_zero12 (H : HK.HKData G) (d : G.Dart) (hL : H.ρ.faceLen (H.ρ.face d) = 12) (x : ℕ) :
    lnk H (H.ρ.spoke d x).symm = 0 := by
  have hsp : H.ρ.spoke d x = H.ρ.spoke d (x + 11 + 1) := by
    unfold RotationSystem.spoke
    rw [show x + 11 + 1 = x + H.ρ.faceLen (H.ρ.face d) by omega, H.ρ.fdart_add_faceLen]
  rw [hsp]
  exact lnk_spoke_succ H d (x + 11) (nbr_ne_six H d hL _)

theorem dir_of_three (H : HK.HKData G) (d : G.Dart) (h : H.ρ.faceLen (H.ρ.face d) = 3) :
    dir H d = dir3 H d := by
  unfold dir
  rw [if_pos h]

theorem dir_of_five (H : HK.HKData G) (d : G.Dart) (h : H.ρ.faceLen (H.ρ.face d) = 5) :
    dir H d = dir5 H d := by
  unfold dir
  rw [if_neg (show ¬ H.ρ.faceLen (H.ρ.face d) = 3 by omega), if_pos h]

theorem dir5_of_three (H : HK.HKData G) (d : G.Dart) (k : ℕ) (hk : k < 5) (h3 : nz H d k = 3) :
    dir5 H d = 0 := by
  unfold dir5
  split_ifs with h1 h2
  · exact absurd h3 (h1.1 k hk)
  · exact absurd h3 (h2.1 k hk)
  · rfl

theorem dir5_le (H : HK.HKData G) (d : G.Dart) (h6 : nz H d 1 ≠ 6) : dir5 H d ≤ 1 / 3 := by
  unfold dir5
  split_ifs with h1 h2
  · norm_num
  · exact absurd h2.2.2.1 h6
  · norm_num

theorem amt4b_le (H : HK.HKData G) (d : G.Dart) : amt4b H d ≤ 5 / 6 := by
  simp only [amt4b]
  split_ifs <;> norm_num

theorem v4_le (H : HK.HKData G) (d : G.Dart) :
    (if R4bcond H d then amt4b H d else 1 / 2) ≤ (5 / 6 : ℚ) := by
  split_ifs
  · exact amt4b_le H d
  · norm_num

/-- The direct amount of a 3-face across the edge `k + 1` of a face of length 12. -/
theorem dir3_at (H : HK.HKData G) (d : G.Dart) (hL : H.ρ.faceLen (H.ρ.face d) = 12) (k : ℕ)
    (h3 : H.ρ.faceLen (H.ρ.nbr d (k + 1)) = 3) :
    dir H (H.ρ.fdart d (k + 1)).symm = T3 12 (H.ρ.faceLen (H.ρ.nbr d k))
      (H.ρ.faceLen (H.ρ.nbr d (k + 1 + 1)))
      (if R4bcond H (H.ρ.fdart d (k + 1)).symm then amt4b H (H.ρ.fdart d (k + 1)).symm else 1 / 2)
      (R5bcond H (H.ρ.fdart d (k + 1)).symm) := by
  rw [dir_of_three H (H.ρ.fdart d (k + 1)).symm h3, dir3_eq_T3, nz_symm_zero, nz_symm_one,
    nz_symm_last H d (k + 1) 2 h3, hL]

/-- A 5-face across the edge `k + 1` with a 3-face across the edge `k` sends nothing. -/
theorem dir5_zero_left (H : HK.HKData G) (d : G.Dart) (k : ℕ)
    (h5 : H.ρ.faceLen (H.ρ.nbr d (k + 1)) = 5) (h3 : H.ρ.faceLen (H.ρ.nbr d k) = 3) :
    dir H (H.ρ.fdart d (k + 1)).symm = 0 := by
  rw [dir_of_five H (H.ρ.fdart d (k + 1)).symm h5]
  exact dir5_of_three H _ 1 (by norm_num) (by rw [nz_symm_one]; exact h3)

/-- A 5-face across the edge `k` with a 3-face across the edge `k + 1` sends nothing. -/
theorem dir5_zero_right (H : HK.HKData G) (d : G.Dart) (k : ℕ)
    (h5 : H.ρ.faceLen (H.ρ.nbr d k) = 5) (h3 : H.ρ.faceLen (H.ρ.nbr d (k + 1)) = 3) :
    dir H (H.ρ.fdart d k).symm = 0 := by
  rw [dir_of_five H (H.ρ.fdart d k).symm h5]
  exact dir5_of_three H _ 4 (by norm_num) (by rw [nz_symm_last H d k 4 h5]; exact h3)

/-- A 5-face across the edge `k + 1` sends at most `1/3` when the face across the edge `k` is not a 6-face. -/
theorem dir5_le_at (H : HK.HKData G) (d : G.Dart) (k : ℕ)
    (h5 : H.ρ.faceLen (H.ρ.nbr d (k + 1)) = 5) (h6 : H.ρ.faceLen (H.ρ.nbr d k) ≠ 6) :
    dir H (H.ρ.fdart d (k + 1)).symm ≤ 1 / 3 := by
  rw [dir_of_five H (H.ρ.fdart d (k + 1)).symm h5]
  exact dir5_le H _ (by rw [nz_symm_one]; exact h6)

/-! ### The rule tables at a receiver of length 12 -/

theorem own3x (x : ℕ) (r : Prop) : ownVal 12 3 x r =
    if 9 ≤ x then 1 / 2 else if x = 6 then 2 / 3 else if x = 5 then (if r then 2 / 3 else 1)
      else 1 / 3 := by
  rcases Nat.lt_or_ge x 12 with hx | hx
  · interval_cases x <;> simp [ownVal, P12, P13, P14]
  · have h9 : 9 ≤ x := by omega
    have n3 : x ≠ 3 := by omega
    have n5 : x ≠ 5 := by omega
    have n6 : x ≠ 6 := by omega
    simp [ownVal, P12, P13, P14, h9, n3, n5, n6]

theorem ownx3 (x : ℕ) (r : Prop) : ownVal 12 x 3 r =
    if 9 ≤ x then 1 / 2 else if x = 6 then 2 / 3 else if x = 5 then (if r then 2 / 3 else 1)
      else 1 / 3 := by
  rcases Nat.lt_or_ge x 12 with hx | hx
  · interval_cases x <;> simp [ownVal, P12, P13, P14]
  · have h9 : 9 ≤ x := by omega
    have n3 : x ≠ 3 := by omega
    have n5 : x ≠ 5 := by omega
    have n6 : x ≠ 6 := by omega
    simp [ownVal, P12, P13, P14, h9, n3, n5, n6]

theorem own5x (x : ℕ) (r : Prop) : ownVal 12 5 x r = if x = 3 then (if r then 2 / 3 else 1) else 1 / 3 := by
  rcases Nat.lt_or_ge x 12 with hx | hx
  · interval_cases x <;> simp [ownVal, P12, P13, P14]
  · have h9 : 9 ≤ x := by omega
    have n3 : x ≠ 3 := by omega
    have n5 : x ≠ 5 := by omega
    have n6 : x ≠ 6 := by omega
    simp [ownVal, P12, P13, P14, h9, n3, n5, n6]

theorem ownx5 (x : ℕ) (r : Prop) : ownVal 12 x 5 r = if x = 3 then (if r then 2 / 3 else 1) else 1 / 3 := by
  rcases Nat.lt_or_ge x 12 with hx | hx
  · interval_cases x <;> simp [ownVal, P12, P13, P14]
  · have h9 : 9 ≤ x := by omega
    have n3 : x ≠ 3 := by omega
    have n5 : x ≠ 5 := by omega
    have n6 : x ≠ 6 := by omega
    simp [ownVal, P12, P13, P14, h9, n3, n5, n6]

theorem T3_x5 (x : ℕ) (v4 : ℚ) (P5 : Prop) :
    T3 12 x 5 v4 P5 = if 10 ≤ x then v4 else if x = 9 then (if P5 then 1 else 5 / 6) else 0 := by
  rcases Nat.lt_or_ge x 12 with hx | hx
  · interval_cases x <;> simp [T3, arr]
  · have h10 : 10 ≤ x := by omega
    have h11 : 11 ≤ x := by omega
    have n5 : x ≠ 5 := by omega
    have n6 : x ≠ 6 := by omega
    have n9 : x ≠ 9 := by omega
    have n10 : x ≠ 10 := by omega
    simp [T3, arr, h10, h11, n5, n6, n9, n10]

theorem T3_5x (x : ℕ) (v4 : ℚ) (P5 : Prop) :
    T3 12 5 x v4 P5 = if 10 ≤ x then v4 else if x = 9 then (if P5 then 1 else 5 / 6) else 0 := by
  rcases Nat.lt_or_ge x 12 with hx | hx
  · interval_cases x <;> simp [T3, arr]
  · have h10 : 10 ≤ x := by omega
    have h11 : 11 ≤ x := by omega
    have n5 : x ≠ 5 := by omega
    have n6 : x ≠ 6 := by omega
    have n9 : x ≠ 9 := by omega
    have n10 : x ≠ 10 := by omega
    simp [T3, arr, h10, h11, n5, n6, n9, n10]

theorem ownVal_le_one (a b c : ℕ) (r : Prop) : ownVal a b c r ≤ 1 := by
  unfold ownVal
  split_ifs <;> norm_num

theorem own3_le_half (x : ℕ) (r : Prop) (h5 : x ≠ 5) (h6 : x ≠ 6) : ownVal 12 3 x r ≤ 1 / 2 := by
  rw [own3x]
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem ownx3_le_half (x : ℕ) (r : Prop) (h5 : x ≠ 5) (h6 : x ≠ 6) : ownVal 12 x 3 r ≤ 1 / 2 := by
  rw [ownx3]
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem arr_eq_mem (x y z k : ℕ) (q r : ℕ → Prop) (h : arr x y z (fun t => t = k) q r) :
    x = k ∨ y = k ∨ z = k := by
  unfold arr at h
  rcases h with ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inr h)

/-- Key 1: without 5- and 6-neighbours a 3-face sends at most `1/2` to a face of length 12. -/
theorem T3_le_half (q r : ℕ) (v4 : ℚ) (P5 : Prop) (hq5 : q ≠ 5) (hq6 : q ≠ 6) (hr5 : r ≠ 5)
    (hr6 : r ≠ 6) : T3 12 q r v4 P5 ≤ 1 / 2 := by
  have n5 : ∀ A B : ℕ → Prop, ¬ arr 12 q r (fun t => t = 5) A B := by
    intro A B h
    rcases arr_eq_mem 12 q r 5 A B h with h | h | h <;> omega
  have n6 : ∀ A B : ℕ → Prop, ¬ arr 12 q r (fun t => t = 6) A B := by
    intro A B h
    rcases arr_eq_mem 12 q r 6 A B h with h | h | h <;> omega
  unfold T3
  simp only [n5, n6, if_false]
  split_ifs <;> norm_num

/-- The 3-face end of a `(3,5)` window: own amount plus direct amount at most `3/2`. -/
theorem end_le (x : ℕ) (r : Prop) (v4 : ℚ) (P5 : Prop) (hv : v4 ≤ 5 / 6) :
    ownVal 12 3 x r + T3 12 x 5 v4 P5 ≤ 3 / 2 := by
  rw [own3x, T3_x5]
  split_ifs <;> first | (exfalso; omega) | linarith

theorem endm_le (x : ℕ) (r : Prop) (v4 : ℚ) (P5 : Prop) (hv : v4 ≤ 5 / 6) :
    ownVal 12 x 3 r + T3 12 5 x v4 P5 ≤ 3 / 2 := by
  rw [ownx3, T3_5x]
  split_ifs <;> first | (exfalso; omega) | linarith

/-- As `end_le`, without the Rule 5(b) condition: at most `4/3`. -/
theorem end_le' (x : ℕ) (r : Prop) (v4 : ℚ) (P5 : Prop) (hv : v4 ≤ 5 / 6) (hP : ¬ P5) :
    ownVal 12 3 x r + T3 12 x 5 v4 P5 ≤ 4 / 3 := by
  rw [own3x, T3_x5]
  split_ifs <;> first | (exfalso; omega) | (exfalso; exact hP ‹_›) | linarith

theorem endm_le' (x : ℕ) (r : Prop) (v4 : ℚ) (P5 : Prop) (hv : v4 ≤ 5 / 6) (hP : ¬ P5) :
    ownVal 12 x 3 r + T3 12 5 x v4 P5 ≤ 4 / 3 := by
  rw [ownx3, T3_5x]
  split_ifs <;> first | (exfalso; omega) | (exfalso; exact hP ‹_›) | linarith

theorem own53_true (r : Prop) (hr : r) : ownVal 12 5 3 r = 2 / 3 := by
  rw [own5x]
  simp [hr]

theorem own35_true (r : Prop) (hr : r) : ownVal 12 3 5 r = 2 / 3 := by
  rw [own3x]
  simp [hr]

/-! ### Lemma 1.3 for two faces across edges of `f` -/

/-- **Separation.** Let the face across the edge `j` of `D2` be a 3-face, and let the ends of the edge `j` of
`D2` differ from the ends of the edge `i` of `D1` (both darts on one face of length at most 128). Then the faces
across the two edges are distinct and not adjacent (Lemma 1.3: a common vertex of the face across the edge `i`
and `f` is an end of the edge `i`). -/
theorem sep_core (H : HK.HKData G) (D1 D2 : G.Dart) (hface : H.ρ.face D1 = H.ρ.face D2)
    (hn : H.ρ.faceLen (H.ρ.face D1) ≤ 128) (i j : ℕ)
    (h3 : H.ρ.faceLen (H.ρ.nbr D2 j) = 3)
    (ha : H.ρ.fvert D2 j ≠ H.ρ.fvert D1 i ∧ H.ρ.fvert D2 j ≠ H.ρ.fvert D1 (i + 1))
    (hb : H.ρ.fvert D2 (j + 1) ≠ H.ρ.fvert D1 i ∧ H.ρ.fvert D2 (j + 1) ≠ H.ρ.fvert D1 (i + 1)) :
    H.ρ.nbr D1 i ≠ H.ρ.nbr D2 j ∧ ¬ H.FaceAdj (H.ρ.nbr D1 i) (H.ρ.nbr D2 j) := by
  have L13 : ∀ u, u ∈ H.ρ.faceVerts (H.ρ.face D1) → u ∈ H.ρ.faceVerts (H.ρ.nbr D1 i) →
      u = H.ρ.fvert D1 i ∨ u = H.ρ.fvert D1 (i + 1) := by
    intro u hu1 hu2
    have hn' : H.ρ.face (H.ρ.fdart D1 i) ∉ H.exc ∨ H.ρ.face (H.ρ.fdart D1 i).symm ∉ H.exc := by
      left
      rw [H.ρ.face_fdart]
      exact H.normal_of_faceLen_le hn
    have hx1 : u ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart D1 i)) := by
      rw [H.ρ.face_fdart]
      exact hu1
    rcases H.common_vertex_two_faces (H.ρ.fdart D1 i) hn' hx1 hu2 with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans (H.ρ.snd_fdart D1 i))
  have hjf : H.ρ.fvert D2 j ∈ H.ρ.faceVerts (H.ρ.face D1) := by
    rw [hface]
    exact H.ρ.fvert_mem_faceVerts_ex D2 j
  have hj1f : H.ρ.fvert D2 (j + 1) ∈ H.ρ.faceVerts (H.ρ.face D1) := by
    rw [hface]
    exact H.ρ.fvert_mem_faceVerts_ex D2 (j + 1)
  have hE3 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart D2 j).symm) = 3 := h3
  have hE0 : H.ρ.fvert (H.ρ.fdart D2 j).symm 0 = H.ρ.fvert D2 (j + 1) := H.ρ.fvert_symm_zero D2 j
  have hE1 : H.ρ.fvert (H.ρ.fdart D2 j).symm 1 = H.ρ.fvert D2 j := H.ρ.fvert_symm_one D2 j
  have hE3' : H.ρ.fvert (H.ρ.fdart D2 j).symm 3 = H.ρ.fvert D2 (j + 1) := by
    rw [← hE0]
    exact H.ρ.fvert_add_len _ 3 hE3 0
  have hedge : ∀ e ∈ H.ρ.faceEdges (H.ρ.face (H.ρ.fdart D2 j).symm),
      H.ρ.fvert D2 j ∈ e ∨ H.ρ.fvert D2 (j + 1) ∈ e := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := (H.ρ.mem_faceEdges_iff_exists (H.ρ.fdart D2 j).symm e).1 he
    rw [hE3] at hk
    rw [H.ρ.edge_fdart]
    interval_cases k
    · right
      rw [← hE0]
      exact Sym2.mem_mk_left _ _
    · left
      rw [← hE1]
      exact Sym2.mem_mk_left _ _
    · right
      rw [← hE3']
      exact Sym2.mem_mk_right _ _
  have hjT : H.ρ.fvert D2 j ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart D2 j).symm) := by
    rw [← hE1]
    exact H.ρ.fvert_mem_faceVerts_ex _ 1
  refine ⟨fun heq => ?_, fun hadj => ?_⟩
  · have h' : H.ρ.fvert D2 j ∈ H.ρ.faceVerts (H.ρ.nbr D1 i) := by
      rw [heq]
      exact hjT
    rcases L13 _ hjf h' with h | h
    · exact ha.1 h
    · exact ha.2 h
  · obtain ⟨e, he1, he2⟩ := hadj
    rcases hedge e he2 with hu | hu
    · rcases L13 _ hjf (H.mem_faceVerts_of_mem_faceEdges he1 hu) with h | h
      · exact ha.1 h
      · exact ha.2 h
    · rcases L13 _ hj1f (H.mem_faceVerts_of_mem_faceEdges he1 hu) with h | h
      · exact hb.1 h
      · exact hb.2 h

/-! ### The `(3,5,3)` window -/

/-- The only 3-faces adjacent to the 5-face across the edge 2 are the 3-faces across the edges 1 and 3:
every edge of the 5-face has an end on one of them, and two 3-faces with a common vertex are equal. -/
theorem pn3 (H : HK.HKData G) (e : G.Dart) (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3)
    (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5) (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) (g : H.ρ.Face)
    (hg : H.ρ.faceLen g = 3) (hadj : H.FaceAdj (H.ρ.nbr e 2) g) :
    g = H.ρ.nbr e 1 ∨ g = H.ρ.nbr e 3 := by
  obtain ⟨e', he1, he2⟩ := hadj
  have hP5 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart e 2).symm) = 5 := h2
  obtain ⟨j, hj, rfl⟩ := (H.ρ.mem_faceEdges_iff_exists (H.ρ.fdart e 2).symm e').1 he1
  rw [hP5] at hj
  have v0 : H.ρ.fvert (H.ρ.fdart e 2).symm 0 ∈ H.ρ.faceVerts (H.ρ.nbr e 3) := by
    rw [H.ρ.fvert_symm_zero]
    exact fvert_mem_nbr H e 3
  have v1 : H.ρ.fvert (H.ρ.fdart e 2).symm 1 ∈ H.ρ.faceVerts (H.ρ.nbr e 1) := by
    rw [H.ρ.fvert_symm_one]
    exact fvert_succ_mem_nbr H e 1
  have v2 : H.ρ.fvert (H.ρ.fdart e 2).symm 2 ∈ H.ρ.faceVerts (H.ρ.nbr e 1) := by
    rw [H.ρ.fvert_symm_two]
    exact spoke_succ_snd_mem_nbr H e 1
  have v4 : H.ρ.fvert (H.ρ.fdart e 2).symm 4 ∈ H.ρ.faceVerts (H.ρ.nbr e 3) := by
    show (H.ρ.fdart (H.ρ.fdart e 2).symm 4).fst ∈ _
    rw [fdart_symm_last H e 2 4 h2]
    exact spoke_snd_mem_nbr H e 3
  rw [H.ρ.edge_fdart] at he2
  have key : ∀ u, u ∈ s(H.ρ.fvert (H.ρ.fdart e 2).symm j, H.ρ.fvert (H.ρ.fdart e 2).symm (j + 1)) →
      (u ∈ H.ρ.faceVerts (H.ρ.nbr e 1) ∨ u ∈ H.ρ.faceVerts (H.ρ.nbr e 3)) →
      g = H.ρ.nbr e 1 ∨ g = H.ρ.nbr e 3 := by
    intro u hu hT
    have hug : u ∈ H.ρ.faceVerts g := H.mem_faceVerts_of_mem_faceEdges he2 hu
    rcases hT with hT | hT
    · exact Or.inl (tri_eq_of_common H g _ hg h1 u hug hT)
    · exact Or.inr (tri_eq_of_common H g _ hg h3 u hug hT)
  interval_cases j
  · exact key _ (Sym2.mem_mk_left _ _) (Or.inr v0)
  · exact key _ (Sym2.mem_mk_left _ _) (Or.inl v1)
  · exact key _ (Sym2.mem_mk_left _ _) (Or.inl v2)
  · exact key _ (Sym2.mem_mk_right _ _) (Or.inr v4)
  · exact key _ (Sym2.mem_mk_left _ _) (Or.inr v4)

/-! ### The rows of the types of keys 1-4 -/

/-- A row face of a cluster: if the internal face `r` has the path vertices `k + 1`, `k` at consecutive
positions, it is the face across the edge `k` of `f`. -/
theorem row_face_nbr {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (r : Fin c.T.faces.length)
    (i i' : Fin (c.T.faces.get r).length) (hi : i'.val = i.val + 1)
    (k k' : Fin c.T.path.length) (hk : k'.val = k.val + 1)
    (h1 : (c.T.faces.get r).get i = c.T.path.get k') (h2 : (c.T.faces.get r).get i' = c.T.path.get k) :
    H.ρ.face (c.dart r) = H.ρ.nbr c.d₀ k := by
  have hx : H.ρ.fdart (c.dart r) i = (H.ρ.fdart c.d₀ k).symm := by
    apply SimpleGraph.Dart.ext _ _ (Prod.ext ?_ ?_)
    · change H.ρ.fvert (c.dart r) i = (H.ρ.fdart c.d₀ k).snd
      rw [c.dart_vert r i, h1, c.path_eq k', H.ρ.snd_fdart, hk]
    · change (H.ρ.fdart (c.dart r) i).snd = H.ρ.fvert c.d₀ k
      rw [H.ρ.snd_fdart, ← hi, c.dart_vert r i', h2, c.path_eq k]
  rw [← H.ρ.face_fdart (c.dart r) i, hx]
  rfl

theorem row_len {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (r : Fin c.T.faces.length)
    (i i' : Fin (c.T.faces.get r).length) (hi : i'.val = i.val + 1)
    (k k' : Fin c.T.path.length) (hk : k'.val = k.val + 1)
    (h1 : (c.T.faces.get r).get i = c.T.path.get k') (h2 : (c.T.faces.get r).get i' = c.T.path.get k) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ k) = (c.T.faces.get r).length := by
  rw [← row_face_nbr c r i i' hi k k' hk h1 h2]
  exact c.dart_len r

theorem faceSet_single {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (h1 : c.T.faces.length = 1)
    (g : H.ρ.Face) (hg : g ∈ c.faceSet) : g = H.ρ.face (c.dart ⟨0, by omega⟩) := by
  obtain ⟨m, rfl⟩ := (c.mem_faceSet_iff g).1 hg
  have hm : m = ⟨0, by omega⟩ := Fin.ext (by have := m.2; omega)
  rw [hm]

theorem rows_k1 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 1 m) :
    c.T.path.length = 2 ∧ H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 3 ∧ ∀ g ∈ c.faceSet, g = H.ρ.nbr c.d₀ 0 := by
  have hfl : c.T.faces.length = 1 := by rw [hT]; cases m <;> rfl
  have hs := faceSet_single c hfl
  obtain ⟨T, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩ := c
  change T = Tree.tdxKeyT 1 m at hT
  cases m
  · rw [show Tree.tdxKeyT 1 false = hk01 from rfl] at hT
    subst hT
    have h0 := row_face_nbr ⟨hk01, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
        (⟨0, by decide⟩ : Fin (hk01).faces.length)
        (⟨1, by decide⟩ : Fin ((hk01).faces.get ⟨0, by decide⟩).length)
        (⟨2, by decide⟩ : Fin ((hk01).faces.get ⟨0, by decide⟩).length) rfl
        (⟨0, by decide⟩ : Fin (hk01).path.length) (⟨1, by decide⟩ : Fin (hk01).path.length)
        rfl rfl rfl
    have hl := row_len ⟨hk01, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
        (⟨0, by decide⟩ : Fin (hk01).faces.length)
        (⟨1, by decide⟩ : Fin ((hk01).faces.get ⟨0, by decide⟩).length)
        (⟨2, by decide⟩ : Fin ((hk01).faces.get ⟨0, by decide⟩).length) rfl
        (⟨0, by decide⟩ : Fin (hk01).path.length) (⟨1, by decide⟩ : Fin (hk01).path.length)
        rfl rfl rfl
    exact ⟨rfl, hl, fun g hg => (hs g hg).trans h0⟩
  · rw [show Tree.tdxKeyT 1 true = hk01.mirror from rfl] at hT
    subst hT
    have h0 := row_face_nbr ⟨hk01.mirror, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
        (⟨0, by decide⟩ : Fin (hk01.mirror).faces.length)
        (⟨0, by decide⟩ : Fin ((hk01.mirror).faces.get ⟨0, by decide⟩).length)
        (⟨1, by decide⟩ : Fin ((hk01.mirror).faces.get ⟨0, by decide⟩).length) rfl
        (⟨0, by decide⟩ : Fin (hk01.mirror).path.length) (⟨1, by decide⟩ : Fin (hk01.mirror).path.length)
        rfl rfl rfl
    have hl := row_len ⟨hk01.mirror, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
        (⟨0, by decide⟩ : Fin (hk01.mirror).faces.length)
        (⟨0, by decide⟩ : Fin ((hk01.mirror).faces.get ⟨0, by decide⟩).length)
        (⟨1, by decide⟩ : Fin ((hk01.mirror).faces.get ⟨0, by decide⟩).length) rfl
        (⟨0, by decide⟩ : Fin (hk01.mirror).path.length) (⟨1, by decide⟩ : Fin (hk01.mirror).path.length)
        rfl rfl rfl
    exact ⟨rfl, hl, fun g hg => (hs g hg).trans h0⟩

theorem rows_k3 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 3 m) :
    c.T.path.length = 2 ∧ H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 5 ∧ ∀ g ∈ c.faceSet, g = H.ρ.nbr c.d₀ 0 := by
  have hfl : c.T.faces.length = 1 := by rw [hT]; cases m <;> rfl
  have hs := faceSet_single c hfl
  obtain ⟨T, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩ := c
  change T = Tree.tdxKeyT 3 m at hT
  cases m
  · rw [show Tree.tdxKeyT 3 false = hk03 from rfl] at hT
    subst hT
    have h0 := row_face_nbr ⟨hk03, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
        (⟨0, by decide⟩ : Fin (hk03).faces.length)
        (⟨3, by decide⟩ : Fin ((hk03).faces.get ⟨0, by decide⟩).length)
        (⟨4, by decide⟩ : Fin ((hk03).faces.get ⟨0, by decide⟩).length) rfl
        (⟨0, by decide⟩ : Fin (hk03).path.length) (⟨1, by decide⟩ : Fin (hk03).path.length)
        rfl rfl rfl
    have hl := row_len ⟨hk03, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
        (⟨0, by decide⟩ : Fin (hk03).faces.length)
        (⟨3, by decide⟩ : Fin ((hk03).faces.get ⟨0, by decide⟩).length)
        (⟨4, by decide⟩ : Fin ((hk03).faces.get ⟨0, by decide⟩).length) rfl
        (⟨0, by decide⟩ : Fin (hk03).path.length) (⟨1, by decide⟩ : Fin (hk03).path.length)
        rfl rfl rfl
    exact ⟨rfl, hl, fun g hg => (hs g hg).trans h0⟩
  · rw [show Tree.tdxKeyT 3 true = hk03.mirror from rfl] at hT
    subst hT
    have h0 := row_face_nbr ⟨hk03.mirror, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
        (⟨0, by decide⟩ : Fin (hk03.mirror).faces.length)
        (⟨0, by decide⟩ : Fin ((hk03.mirror).faces.get ⟨0, by decide⟩).length)
        (⟨1, by decide⟩ : Fin ((hk03.mirror).faces.get ⟨0, by decide⟩).length) rfl
        (⟨0, by decide⟩ : Fin (hk03.mirror).path.length) (⟨1, by decide⟩ : Fin (hk03.mirror).path.length)
        rfl rfl rfl
    have hl := row_len ⟨hk03.mirror, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
        (⟨0, by decide⟩ : Fin (hk03.mirror).faces.length)
        (⟨0, by decide⟩ : Fin ((hk03.mirror).faces.get ⟨0, by decide⟩).length)
        (⟨1, by decide⟩ : Fin ((hk03.mirror).faces.get ⟨0, by decide⟩).length) rfl
        (⟨0, by decide⟩ : Fin (hk03.mirror).path.length) (⟨1, by decide⟩ : Fin (hk03.mirror).path.length)
        rfl rfl rfl
    exact ⟨rfl, hl, fun g hg => (hs g hg).trans h0⟩

theorem rows_k2f {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hT : c.T = Tree.tdxKeyT 2 false) :
    c.T.path.length = 3 ∧ H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 3 ∧ H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 5 := by
  obtain ⟨T, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩ := c
  change T = Tree.tdxKeyT 2 false at hT
  rw [show Tree.tdxKeyT 2 false = hk02 from rfl] at hT
  subst hT
  exact ⟨rfl,
    row_len ⟨hk02, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
        (⟨0, by decide⟩ : Fin (hk02).faces.length)
        (⟨1, by decide⟩ : Fin ((hk02).faces.get ⟨0, by decide⟩).length)
        (⟨2, by decide⟩ : Fin ((hk02).faces.get ⟨0, by decide⟩).length) rfl
        (⟨0, by decide⟩ : Fin (hk02).path.length) (⟨1, by decide⟩ : Fin (hk02).path.length)
        rfl rfl rfl,
    row_len ⟨hk02, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
        (⟨1, by decide⟩ : Fin (hk02).faces.length)
        (⟨3, by decide⟩ : Fin ((hk02).faces.get ⟨1, by decide⟩).length)
        (⟨4, by decide⟩ : Fin ((hk02).faces.get ⟨1, by decide⟩).length) rfl
        (⟨1, by decide⟩ : Fin (hk02).path.length) (⟨2, by decide⟩ : Fin (hk02).path.length)
        rfl rfl rfl⟩

theorem rows_k2t {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (hT : c.T = Tree.tdxKeyT 2 true) :
    c.T.path.length = 3 ∧ H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 5 ∧ H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 3 := by
  obtain ⟨T, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩ := c
  change T = Tree.tdxKeyT 2 true at hT
  rw [show Tree.tdxKeyT 2 true = hk02.mirror from rfl] at hT
  subst hT
  exact ⟨rfl,
    row_len ⟨hk02.mirror, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
        (⟨1, by decide⟩ : Fin (hk02.mirror).faces.length)
        (⟨0, by decide⟩ : Fin ((hk02.mirror).faces.get ⟨1, by decide⟩).length)
        (⟨1, by decide⟩ : Fin ((hk02.mirror).faces.get ⟨1, by decide⟩).length) rfl
        (⟨0, by decide⟩ : Fin (hk02.mirror).path.length) (⟨1, by decide⟩ : Fin (hk02.mirror).path.length)
        rfl rfl rfl,
    row_len ⟨hk02.mirror, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
        (⟨0, by decide⟩ : Fin (hk02.mirror).faces.length)
        (⟨0, by decide⟩ : Fin ((hk02.mirror).faces.get ⟨0, by decide⟩).length)
        (⟨1, by decide⟩ : Fin ((hk02.mirror).faces.get ⟨0, by decide⟩).length) rfl
        (⟨1, by decide⟩ : Fin (hk02.mirror).path.length) (⟨2, by decide⟩ : Fin (hk02.mirror).path.length)
        rfl rfl rfl⟩

theorem rows_k4 {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (m : Bool)
    (hT : c.T = Tree.tdxKeyT 4 m) :
    c.T.path.length = 4 ∧ H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 3 ∧ H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 5 ∧
      H.ρ.faceLen (H.ρ.nbr c.d₀ 2) = 3 := by
  obtain ⟨T, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩ := c
  change T = Tree.tdxKeyT 4 m at hT
  cases m
  · rw [show Tree.tdxKeyT 4 false = hk04 from rfl] at hT
    subst hT
    exact ⟨rfl,
      row_len ⟨hk04, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
        (⟨0, by decide⟩ : Fin (hk04).faces.length)
        (⟨1, by decide⟩ : Fin ((hk04).faces.get ⟨0, by decide⟩).length)
        (⟨2, by decide⟩ : Fin ((hk04).faces.get ⟨0, by decide⟩).length) rfl
        (⟨0, by decide⟩ : Fin (hk04).path.length) (⟨1, by decide⟩ : Fin (hk04).path.length)
        rfl rfl rfl,
      row_len ⟨hk04, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
        (⟨1, by decide⟩ : Fin (hk04).faces.length)
        (⟨3, by decide⟩ : Fin ((hk04).faces.get ⟨1, by decide⟩).length)
        (⟨4, by decide⟩ : Fin ((hk04).faces.get ⟨1, by decide⟩).length) rfl
        (⟨1, by decide⟩ : Fin (hk04).path.length) (⟨2, by decide⟩ : Fin (hk04).path.length)
        rfl rfl rfl,
      row_len ⟨hk04, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
        (⟨2, by decide⟩ : Fin (hk04).faces.length)
        (⟨1, by decide⟩ : Fin ((hk04).faces.get ⟨2, by decide⟩).length)
        (⟨2, by decide⟩ : Fin ((hk04).faces.get ⟨2, by decide⟩).length) rfl
        (⟨2, by decide⟩ : Fin (hk04).path.length) (⟨3, by decide⟩ : Fin (hk04).path.length)
        rfl rfl rfl⟩
  · rw [show Tree.tdxKeyT 4 true = hk04.mirror from rfl] at hT
    subst hT
    exact ⟨rfl,
      row_len ⟨hk04.mirror, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
        (⟨2, by decide⟩ : Fin (hk04.mirror).faces.length)
        (⟨0, by decide⟩ : Fin ((hk04.mirror).faces.get ⟨2, by decide⟩).length)
        (⟨1, by decide⟩ : Fin ((hk04.mirror).faces.get ⟨2, by decide⟩).length) rfl
        (⟨0, by decide⟩ : Fin (hk04.mirror).path.length) (⟨1, by decide⟩ : Fin (hk04.mirror).path.length)
        rfl rfl rfl,
      row_len ⟨hk04.mirror, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
        (⟨1, by decide⟩ : Fin (hk04.mirror).faces.length)
        (⟨0, by decide⟩ : Fin ((hk04.mirror).faces.get ⟨1, by decide⟩).length)
        (⟨1, by decide⟩ : Fin ((hk04.mirror).faces.get ⟨1, by decide⟩).length) rfl
        (⟨1, by decide⟩ : Fin (hk04.mirror).path.length) (⟨2, by decide⟩ : Fin (hk04.mirror).path.length)
        rfl rfl rfl,
      row_len ⟨hk04.mirror, mem, d₀, face_d₀, φ, inj, path_eq, dart, dart_face_ne, dart_len, dart_vert⟩
        (⟨0, by decide⟩ : Fin (hk04.mirror).faces.length)
        (⟨0, by decide⟩ : Fin ((hk04.mirror).faces.get ⟨0, by decide⟩).length)
        (⟨1, by decide⟩ : Fin ((hk04.mirror).faces.get ⟨0, by decide⟩).length) rfl
        (⟨2, by decide⟩ : Fin (hk04.mirror).path.length) (⟨3, by decide⟩ : Fin (hk04.mirror).path.length)
        rfl rfl rfl⟩

/-! ### The `(5,3)` cluster and the maximality of `Π_f` -/

theorem face_dart_mem' {H : HK.HKData G} {f : H.ρ.Face} (c : Cluster H f) (m : ℕ)
    (hm : m < c.T.faces.length) : H.ρ.face (c.dart ⟨m, hm⟩) ∈ c.faceSet :=
  Cluster.face_dart_mem_faceSet c ⟨m, hm⟩

/-- A 5-face and a 3-face adjacent to `f` across its consecutive edges `0` and `1` form a cluster of the type
`(5,3)` (the mirror of `(3,5)`). -/
theorem exists_cluster_five_three (H : HK.HKData G) (d₀ : G.Dart)
    (h5 : H.ρ.faceLen (H.ρ.nbr d₀ 0) = 5) (h3 : H.ρ.faceLen (H.ρ.nbr d₀ 1) = 3) :
    ∃ c : Cluster H (H.ρ.face d₀), H.ρ.nbr d₀ 0 ∈ c.faceSet ∧ H.ρ.nbr d₀ 1 ∈ c.faceSet := by
  obtain ⟨dF, hdF⟩ : ∃ dF : G.Dart, dF = (H.ρ.fdart d₀ 0).symm := ⟨_, rfl⟩
  obtain ⟨dm, hdm⟩ : ∃ dm : G.Dart, dm = (H.ρ.fdart d₀ 1).symm := ⟨_, rfl⟩
  have hfF : H.ρ.nbr d₀ 0 = H.ρ.face dF := by rw [hdF]; rfl
  have hfm : H.ρ.nbr d₀ 1 = H.ρ.face dm := by rw [hdm]; rfl
  have hlenF : H.ρ.faceLen (H.ρ.face dF) = 5 := by rw [← hfF]; exact h5
  have hlen : H.ρ.faceLen (H.ρ.face dm) = 3 := by rw [← hfm]; exact h3
  have g0 : H.ρ.fvert dF 0 = H.ρ.fvert d₀ 1 := by rw [hdF]; exact H.ρ.fvert_symm_zero d₀ 0
  have g1 : H.ρ.fvert dF 1 = H.ρ.fvert d₀ 0 := by rw [hdF]; exact H.ρ.fvert_symm_one d₀ 0
  have h0 : H.ρ.fvert dm 0 = H.ρ.fvert d₀ 2 := by rw [hdm]; exact H.ρ.fvert_symm_zero d₀ 1
  have h1 : H.ρ.fvert dm 1 = H.ρ.fvert d₀ 1 := by rw [hdm]; exact H.ρ.fvert_symm_one d₀ 1
  have hf3 : 3 ≤ H.ρ.faceLen (H.ρ.face d₀) := H.three_le_faceLen _
  have hA01 : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 1 :=
    ne_fvert (H := H) d₀ _ rfl (by omega) (by omega) (by norm_num)
  have hA02 : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 2 :=
    ne_fvert (H := H) d₀ _ rfl (by omega) (by omega) (by norm_num)
  have hA12 : H.ρ.fvert d₀ 1 ≠ H.ρ.fvert d₀ 2 :=
    ne_fvert (H := H) d₀ _ rfl (by omega) (by omega) (by norm_num)
  have hneF : H.ρ.face d₀ ≠ H.ρ.face dF := by
    have h := H.face_ne_face_symm (H.ρ.fdart d₀ 0)
    rw [H.ρ.face_fdart] at h
    rw [hdF]
    exact h
  have hne : H.ρ.face d₀ ≠ H.ρ.face dm := by
    have h := H.face_ne_face_symm (H.ρ.fdart d₀ 1)
    rw [H.ρ.face_fdart] at h
    rw [hdm]
    exact h
  -- the apex: the last vertex of the 5-face is the third vertex of the 3-face
  have hapex : H.ρ.fvert dF 4 = H.ρ.fvert dm 2 := by
    have e1 : H.ρ.fvert dF 4 = (H.ρ.spoke d₀ 1).snd := by
      rw [hdF]
      show (H.ρ.fdart (H.ρ.fdart d₀ 0).symm 4).fst = _
      rw [fdart_symm_last H d₀ 0 4 h5]
      rfl
    have e2 : H.ρ.fvert dm 2 = (H.ρ.spoke d₀ 1).snd := by
      rw [hdm]
      exact H.ρ.fvert_symm_two d₀ 1
    rw [e1, e2]
  -- the common vertices of `f` and the two faces are the ends of the edges
  have hcv0 : ∀ x, x ∈ H.ρ.faceVerts (H.ρ.face d₀) → x ∈ H.ρ.faceVerts (H.ρ.face dF) →
      x = H.ρ.fvert d₀ 0 ∨ x = H.ρ.fvert d₀ 1 := by
    intro x hx hx'
    have hn : H.ρ.face (H.ρ.fdart d₀ 0) ∉ H.exc ∨ H.ρ.face (H.ρ.fdart d₀ 0).symm ∉ H.exc := by
      right
      rw [← hdF]
      exact H.normal_of_faceLen_le (by rw [hlenF]; norm_num)
    have hx1 : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart d₀ 0)) := by
      rw [H.ρ.face_fdart]; exact hx
    have hx2 : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart d₀ 0).symm) := by
      rw [← hdF]; exact hx'
    rcases H.common_vertex_two_faces (H.ρ.fdart d₀ 0) hn hx1 hx2 with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; exact H.ρ.snd_fdart d₀ 0)
  have hcv1 : ∀ x, x ∈ H.ρ.faceVerts (H.ρ.face d₀) → x ∈ H.ρ.faceVerts (H.ρ.face dm) →
      x = H.ρ.fvert d₀ 1 ∨ x = H.ρ.fvert d₀ 2 := by
    intro x hx hx'
    have hn : H.ρ.face (H.ρ.fdart d₀ 1) ∉ H.exc ∨ H.ρ.face (H.ρ.fdart d₀ 1).symm ∉ H.exc := by
      right
      rw [← hdm]
      exact H.normal_of_faceLen_le (by rw [hlen]; norm_num)
    have hx1 : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart d₀ 1)) := by
      rw [H.ρ.face_fdart]; exact hx
    have hx2 : x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart d₀ 1).symm) := by
      rw [← hdm]; exact hx'
    rcases H.common_vertex_two_faces (H.ρ.fdart d₀ 1) hn hx1 hx2 with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]; exact H.ρ.snd_fdart d₀ 1)
  -- the three vertices off `f`
  have hz_notf : H.ρ.fvert dm 2 ∉ H.ρ.faceVerts (H.ρ.face d₀) := by
    intro hz
    rcases hcv1 _ hz (H.ρ.fvert_mem_faceVerts_ex dm 2) with h | h
    · exact ne_fvert (H := H) dm 3 hlen (by norm_num) (by norm_num) (by norm_num) (h.trans h1.symm)
    · exact ne_fvert (H := H) dm 3 hlen (by norm_num) (by norm_num) (by norm_num) (h.trans h0.symm)
  have hb2_notf : H.ρ.fvert dF 2 ∉ H.ρ.faceVerts (H.ρ.face d₀) := by
    intro hb
    rcases hcv0 _ hb (H.ρ.fvert_mem_faceVerts_ex dF 2) with h | h
    · exact ne_fvert (H := H) dF 5 hlenF (by norm_num) (by norm_num) (by norm_num) (h.trans g1.symm)
    · exact ne_fvert (H := H) dF 5 hlenF (by norm_num) (by norm_num) (by norm_num) (h.trans g0.symm)
  have hb3_notf : H.ρ.fvert dF 3 ∉ H.ρ.faceVerts (H.ρ.face d₀) := by
    intro hb
    rcases hcv0 _ hb (H.ρ.fvert_mem_faceVerts_ex dF 3) with h | h
    · exact ne_fvert (H := H) dF 5 hlenF (by norm_num) (by norm_num) (by norm_num) (h.trans g1.symm)
    · exact ne_fvert (H := H) dF 5 hlenF (by norm_num) (by norm_num) (by norm_num) (h.trans g0.symm)
  have ez0 : H.ρ.fvert dm 2 ≠ H.ρ.fvert d₀ 0 :=
    ne_of_not_mem hz_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 0)
  have ez1 : H.ρ.fvert dm 2 ≠ H.ρ.fvert d₀ 1 :=
    ne_of_not_mem hz_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 1)
  have ez2 : H.ρ.fvert dm 2 ≠ H.ρ.fvert d₀ 2 :=
    ne_of_not_mem hz_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 2)
  have eb20 : H.ρ.fvert dF 2 ≠ H.ρ.fvert d₀ 0 :=
    ne_of_not_mem hb2_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 0)
  have eb21 : H.ρ.fvert dF 2 ≠ H.ρ.fvert d₀ 1 :=
    ne_of_not_mem hb2_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 1)
  have eb22 : H.ρ.fvert dF 2 ≠ H.ρ.fvert d₀ 2 :=
    ne_of_not_mem hb2_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 2)
  have eb30 : H.ρ.fvert dF 3 ≠ H.ρ.fvert d₀ 0 :=
    ne_of_not_mem hb3_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 0)
  have eb31 : H.ρ.fvert dF 3 ≠ H.ρ.fvert d₀ 1 :=
    ne_of_not_mem hb3_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 1)
  have eb32 : H.ρ.fvert dF 3 ≠ H.ρ.fvert d₀ 2 :=
    ne_of_not_mem hb3_notf (H.ρ.fvert_mem_faceVerts_ex d₀ 2)
  have ezb2 : H.ρ.fvert dm 2 ≠ H.ρ.fvert dF 2 := fun h =>
    ne_fvert (H := H) dF 5 hlenF (by norm_num) (by norm_num) (by norm_num) (hapex.trans h)
  have ezb3 : H.ρ.fvert dm 2 ≠ H.ρ.fvert dF 3 := fun h =>
    ne_fvert (H := H) dF 5 hlenF (by norm_num) (by norm_num) (by norm_num) (hapex.trans h)
  have eb23 : H.ρ.fvert dF 2 ≠ H.ρ.fvert dF 3 :=
    ne_fvert (H := H) dF 5 hlenF (by norm_num) (by norm_num) (by norm_num)
  refine ⟨{ T := hk02.mirror
            mem := List.mem_append.2 (Or.inr (List.mem_map.2 ⟨hk02, by simp [typeList], rfl⟩))
            d₀ := d₀
            face_d₀ := rfl
            φ := ![H.ρ.fvert d₀ 2, H.ρ.fvert d₀ 1, H.ρ.fvert d₀ 0, H.ρ.fvert dm 2,
              H.ρ.fvert dF 2, H.ρ.fvert dF 3]
            inj := ?_
            path_eq := ?_
            dart := ![dm, dF]
            dart_face_ne := ?_
            dart_len := ?_
            dart_vert := ?_ }, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd hij hA01
      | exact absurd hij hA01.symm
      | exact absurd hij hA02
      | exact absurd hij hA02.symm
      | exact absurd hij hA12
      | exact absurd hij hA12.symm
      | exact absurd hij ez0
      | exact absurd hij ez0.symm
      | exact absurd hij ez1
      | exact absurd hij ez1.symm
      | exact absurd hij ez2
      | exact absurd hij ez2.symm
      | exact absurd hij eb20
      | exact absurd hij eb20.symm
      | exact absurd hij eb21
      | exact absurd hij eb21.symm
      | exact absurd hij eb22
      | exact absurd hij eb22.symm
      | exact absurd hij eb30
      | exact absurd hij eb30.symm
      | exact absurd hij eb31
      | exact absurd hij eb31.symm
      | exact absurd hij eb32
      | exact absurd hij eb32.symm
      | exact absurd hij ezb2
      | exact absurd hij ezb2.symm
      | exact absurd hij ezb3
      | exact absurd hij ezb3.symm
      | exact absurd hij eb23
      | exact absurd hij eb23.symm
  · intro i
    fin_cases i <;> rfl
  · intro m
    fin_cases m
    · change H.ρ.face dm ≠ H.ρ.face d₀
      exact hne.symm
    · change H.ρ.face dF ≠ H.ρ.face d₀
      exact hneF.symm
  · intro m
    fin_cases m
    · change H.ρ.faceLen (H.ρ.face dm) = _
      rw [hlen]
      rfl
    · change H.ρ.faceLen (H.ρ.face dF) = _
      rw [hlenF]
      rfl
  · intro m i
    fin_cases m
    · fin_cases i
      · change H.ρ.fvert dm 0 = H.ρ.fvert d₀ 2
        exact h0
      · change H.ρ.fvert dm 1 = H.ρ.fvert d₀ 1
        exact h1
      · change H.ρ.fvert dm 2 = H.ρ.fvert dm 2
        rfl
    · fin_cases i
      · change H.ρ.fvert dF 0 = H.ρ.fvert d₀ 1
        exact g0
      · change H.ρ.fvert dF 1 = H.ρ.fvert d₀ 0
        exact g1
      · change H.ρ.fvert dF 2 = H.ρ.fvert dF 2
        rfl
      · change H.ρ.fvert dF 3 = H.ρ.fvert dF 3
        rfl
      · change H.ρ.fvert dF 4 = H.ρ.fvert dm 2
        exact hapex
  · rw [hfF, Cluster.mem_faceSet_iff]
    exact ⟨⟨1, by show 1 < hk02.mirror.faces.length; decide⟩, rfl⟩
  · rw [hfm, Cluster.mem_faceSet_iff]
    exact ⟨⟨0, by show 0 < hk02.mirror.faces.length; decide⟩, rfl⟩

/-- **NL-P by maximality.** A cluster of `Π_f` whose faces are all the face `T` is not contained in a cluster
that has `T` and a second face `X`. -/
theorem nlp_false {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (hc : c ∈ PiF H F) (T X : H.ρ.Face)
    (hTX : T ≠ X) (hcT : ∀ g ∈ c.faceSet, g = T) (e : G.Dart) (he : H.ρ.face e = F)
    (h' : ∃ c' : Cluster H (H.ρ.face e), T ∈ c'.faceSet ∧ X ∈ c'.faceSet) : False := by
  subst he
  obtain ⟨c', h1, h2⟩ := h'
  apply not_ssubset_of_mem_piF hc (c' := c')
  refine Finset.ssubset_iff_subset_ne.2 ⟨fun g hg => ?_, fun h => ?_⟩
  · rw [hcT g hg]
    exact h1
  · rw [← h] at h2
    exact hTX (hcT X h2).symm

/-- The path vertices of a cluster. -/
theorem fvert_mem_pathVerts {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (j : ℕ)
    (hj : j < c.T.path.length) : H.ρ.fvert c.d₀ j ∈ c.pathVerts := by
  have h : c.φ (c.T.path.get ⟨j, hj⟩) = H.ρ.fvert c.d₀ j := c.path_eq ⟨j, hj⟩
  rw [← h]
  exact List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩

end Erdos64.Planar.Top.S12

end

#print axioms Erdos64.Planar.Top.S12.lnk_zero12
#print axioms Erdos64.Planar.Top.S12.sep_core
#print axioms Erdos64.Planar.Top.S12.pn3
#print axioms Erdos64.Planar.Top.S12.exists_cluster_five_three
#print axioms Erdos64.Planar.Top.S12.rows_k4
