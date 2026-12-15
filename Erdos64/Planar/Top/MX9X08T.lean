/-
Erdős Problem 64 for cubic planar graphs: the extension `hk12 ⊂ hk08.mirror` as a cluster (agent MAX9, 2026-12-11).
A cluster of type `hk12` (`(3,6,5)` along `f`) with a 3-face after its path lies in a cluster of type `hk08.mirror`
`(3,6,5,3)` with the same start dart; its face set contains the face set of the first cluster and the 3-face. No
hypothesis `c ∈ Π_f` (`cluster_rel`). Used for the MAX records (3, 1) and (4, 1) in the backward orientation.
-/
module

public import Erdos64.Planar.Top.T54MExt
public import Erdos64.Planar.Top.T54MK10E
public import Erdos64.Planar.Top.T54MK16

/-!
# `hk12 ⊂ hk08.mirror` (a 3-face after the path)

Labels of `hk12`: `F0 = [4,1,0]`, `F1 = [4,7,6,5,2,1]`, `F2 = [5,9,8,3,2]`, path `0,1,2,3`. The 3-face `X` after the
path is read from `E = (fdart f 3)⁻¹ = q → 3`: `q, 3, 8` (`facePerm E = (fdart F2 2)⁻¹ = 3 → 8`). Labels of
`hk08.mirror`: `F0 = [0,1,5]` (`X` from position 0), `F1 = [1,2,6,7,5]`, `F2 = [2,3,8,9,10,6]`, `F3 = [3,4,8]`, path
`4,3,2,1,0` (`0 = q`). The one new vertex `q` lies on `f` outside the path, so it is on none of the three row faces,
hence it is no old vertex.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Max9

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.L72 Erdos64.Planar.Top.T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **`hk12 ⊂ hk08.mirror`, as a cluster**: a cluster of type `hk12` with a 3-face after its path. -/
theorem x08t_cl (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f)
    (h11 : 11 ≤ H.ρ.faceLen f) (hT : c.T = Tree.tdxKeyT 12 false)
    (hX3 : H.ρ.faceLen (H.ρ.nbr c.d₀ 3) = 3) :
    ∃ c' : Cluster H f, c'.T = Tree.tdxKeyT 8 true ∧ c'.d₀ = c.d₀ ∧ c.faceSet ⊆ c'.faceSet ∧
      H.ρ.nbr c.d₀ 3 ∈ c'.faceSet := by
  have hl : c.T.faces.length = 3 := by rw [hT]; decide
  have hpl : c.T.path.length = 4 := by rw [hT]; decide
  have hn10 : c.T.n = 10 := by rw [hT]; decide
  have m0 : 0 < c.T.faces.length := by omega
  have m1 : 1 < c.T.faces.length := by omega
  have m2 : 2 < c.T.faces.length := by omega
  have L0 : (c.T.faces.getD 0 []).length = 3 := by rw [hT]; decide
  have L1 : (c.T.faces.getD 1 []).length = 6 := by rw [hT]; decide
  have L2 : (c.T.faces.getD 2 []).length = 5 := by rw [hT]; decide
  have l0 : H.ρ.faceLen (H.ρ.face (c.dart ⟨0, m0⟩)) = 3 := by rw [L72.face_len_tv c 0 m0, L0]
  have l1 : H.ρ.faceLen (H.ρ.face (c.dart ⟨1, m1⟩)) = 6 := by rw [L72.face_len_tv c 1 m1, L1]
  have l2 : H.ρ.faceLen (H.ρ.face (c.dart ⟨2, m2⟩)) = 5 := by rw [L72.face_len_tv c 2 m2, L2]
  -- the row faces: `F0` on the path edge 0, `F1` on the path edge 1, `F2` on the path edge 2
  have hP0 : H.ρ.fdart (c.dart ⟨0, m0⟩) 1 = (H.ρ.fdart c.d₀ 0).symm :=
    L72.path_dart_symm c 0 m0 1 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hP1 : H.ρ.fdart (c.dart ⟨1, m1⟩) 4 = (H.ρ.fdart c.d₀ 1).symm :=
    L72.path_dart_symm c 1 m1 4 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hP2 : H.ρ.fdart (c.dart ⟨2, m2⟩) 3 = (H.ρ.fdart c.d₀ 2).symm :=
    L72.path_dart_symm c 2 m2 3 2 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hF0 : H.ρ.face (c.dart ⟨0, m0⟩) = H.ρ.face (H.ρ.fdart c.d₀ 0).symm := by
    rw [← hP0, H.ρ.face_fdart]
  have hF1 : H.ρ.face (c.dart ⟨1, m1⟩) = H.ρ.face (H.ρ.fdart c.d₀ 1).symm := by
    rw [← hP1, H.ρ.face_fdart]
  have hF2 : H.ρ.face (c.dart ⟨2, m2⟩) = H.ρ.face (H.ρ.fdart c.d₀ 2).symm := by
    rw [← hP2, H.ρ.face_fdart]
  -- the rotation at the path end 3
  have ra : H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 3) = H.ρ.fdart c.d₀ 3 := by
    have h := k10e_rot_fdart_symm H c.d₀ 2
    rw [← hP2] at h
    exact h
  have rb : H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 2).symm = H.ρ.fdart (c.dart ⟨2, m2⟩) 3 :=
    k10e_rot_fdart_symm H _ 2
  have e0 : H.ρ.rot (H.ρ.fdart c.d₀ 3) = (H.ρ.fdart (c.dart ⟨2, m2⟩) 2).symm := by
    rw [← ra, ← rb, H.ρ.rot_rot_rot H.cubic]
  -- the 3-face `X`, read from `E = q → 3`
  have s0 : H.ρ.facePerm (H.ρ.fdart c.d₀ 3).symm = (H.ρ.fdart (c.dart ⟨2, m2⟩) 2).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, e0]
  have f1 : H.ρ.fdart (H.ρ.fdart c.d₀ 3).symm (0 + 1) = (H.ρ.fdart (c.dart ⟨2, m2⟩) 2).symm := by
    rw [H.ρ.fdart_succ _ 0, H.ρ.fdart_zero (H.ρ.fdart c.d₀ 3).symm, s0]
  have hE3 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ 3).symm) = 3 := hX3
  have hEf : H.ρ.face (H.ρ.fdart c.d₀ 3).symm ≠ f := by
    intro h
    have h' := congrArg H.ρ.faceLen h
    rw [hE3] at h'
    omega
  have v0 : H.ρ.fvert (H.ρ.fdart c.d₀ 3).symm 0 = H.ρ.fvert c.d₀ 4 := H.ρ.fvert_symm_zero _ 3
  have v1 : H.ρ.fvert (H.ρ.fdart c.d₀ 3).symm 1 = H.ρ.fvert c.d₀ 3 := H.ρ.fvert_symm_one _ 3
  have v2 : H.ρ.fvert (H.ρ.fdart c.d₀ 3).symm 2 = H.ρ.fvert (c.dart ⟨2, m2⟩) 2 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart c.d₀ 3).symm (0 + 1)
    rw [f1] at h
    exact h.symm
  have eF2 : H.ρ.fvert (c.dart ⟨2, m2⟩) 3 = H.ρ.fvert c.d₀ 3 := by
    show (H.ρ.fdart (c.dart ⟨2, m2⟩) 3).fst = _
    rw [hP2]
    exact H.ρ.snd_fdart c.d₀ 2
  -- `q` is on none of the row faces
  have hfL : H.ρ.faceLen (H.ρ.face c.d₀) = H.ρ.faceLen f := by rw [c.face_d₀]
  have hmemf : ∀ j, H.ρ.fvert c.d₀ j ∈ H.ρ.faceVerts (H.ρ.face c.d₀) := fun j => H.ρ.fvert_mem_faceVerts_ex _ j
  have hqoff : ∀ k, k ≤ 2 → H.ρ.face (H.ρ.fdart c.d₀ k).symm ∉ H.exc →
      H.ρ.fvert c.d₀ 4 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ k).symm) := by
    intro k hk hn hq
    have hx1 : H.ρ.fvert c.d₀ 4 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ k)) := by
      rw [H.ρ.face_fdart]
      exact hmemf _
    rcases H.common_vertex_two_faces (H.ρ.fdart c.d₀ k) (Or.inr hn) hx1 hq with h | h
    · exact ne_fvert c.d₀ _ hfL (by omega) (by omega) (by omega) h
    · exact ne_fvert c.d₀ _ hfL (by omega) (by omega) (by omega) (h.trans (H.ρ.snd_fdart c.d₀ k))
  have hq0 : ∀ k, H.ρ.fvert (c.dart ⟨0, m0⟩) k ≠ H.ρ.fvert c.d₀ 4 := by
    intro k h
    apply hqoff 0 (by norm_num) (by rw [← hF0]; exact H.normal_of_faceLen_le (by rw [l0]; norm_num))
    rw [← hF0, ← h]
    exact H.ρ.fvert_mem_faceVerts_ex _ _
  have hq1 : ∀ k, H.ρ.fvert (c.dart ⟨1, m1⟩) k ≠ H.ρ.fvert c.d₀ 4 := by
    intro k h
    apply hqoff 1 (by norm_num) (by rw [← hF1]; exact H.normal_of_faceLen_le (by rw [l1]; norm_num))
    rw [← hF1, ← h]
    exact H.ρ.fvert_mem_faceVerts_ex _ _
  have hq2 : ∀ k, H.ρ.fvert (c.dart ⟨2, m2⟩) k ≠ H.ρ.fvert c.d₀ 4 := by
    intro k h
    apply hqoff 2 (by norm_num) (by rw [← hF2]; exact H.normal_of_faceLen_le (by rw [l2]; norm_num))
    rw [← hF2, ← h]
    exact H.ρ.fvert_mem_faceVerts_ex _ _
  -- the new label `0` of `hk08.mirror` at position 0 of `X`
  have hpos0 : ∀ a < (Tree.tdxKeyT 8 true).n, c.T.n ≤ [107, 3, 2, 1, 0, 8, 5, 9, 4, 7, 6].getD a c.T.n →
      [0].getD a 0 = 0 := by
    rw [hT]; decide
  have hno : ∀ a < (Tree.tdxKeyT 8 true).n, c.T.n ≤ [107, 3, 2, 1, 0, 8, 5, 9, 4, 7, 6].getD a c.T.n →
      ∀ v : Fin c.T.n, c.φ v ≠ H.ρ.fvert (H.ρ.fdart c.d₀ 3).symm ([0].getD a 0) := by
    intro a ha hna v
    rw [hpos0 a ha hna, v0]
    obtain ⟨v, hv⟩ := v
    have hv10 : v < 10 := by omega
    interval_cases v
    · rw [← fvert_tv_nat c 0 m0 2 ⟨0, hv⟩ 0 rfl (by rw [hT]; decide)]; exact hq0 2
    · rw [← fvert_tv_nat c 0 m0 1 ⟨1, hv⟩ 1 rfl (by rw [hT]; decide)]; exact hq0 1
    · rw [← fvert_tv_nat c 1 m1 4 ⟨2, hv⟩ 2 rfl (by rw [hT]; decide)]; exact hq1 4
    · rw [← fvert_tv_nat c 2 m2 3 ⟨3, hv⟩ 3 rfl (by rw [hT]; decide)]; exact hq2 3
    · rw [← fvert_tv_nat c 0 m0 0 ⟨4, hv⟩ 4 rfl (by rw [hT]; decide)]; exact hq0 0
    · rw [← fvert_tv_nat c 1 m1 3 ⟨5, hv⟩ 5 rfl (by rw [hT]; decide)]; exact hq1 3
    · rw [← fvert_tv_nat c 1 m1 2 ⟨6, hv⟩ 6 rfl (by rw [hT]; decide)]; exact hq1 2
    · rw [← fvert_tv_nat c 1 m1 1 ⟨7, hv⟩ 7 rfl (by rw [hT]; decide)]; exact hq1 1
    · rw [← fvert_tv_nat c 2 m2 2 ⟨8, hv⟩ 8 rfl (by rw [hT]; decide)]; exact hq2 2
    · rw [← fvert_tv_nat c 2 m2 1 ⟨9, hv⟩ 9 rfl (by rw [hT]; decide)]; exact hq2 1
  have hm0 : ∀ m' < (Tree.tdxKeyT 8 true).faces.length,
      c.T.faces.length ≤ [103, 2, 1, 0].getD m' c.T.faces.length → m' = 0 := by
    rw [hT]; decide
  have hpath : ∀ i < (Tree.tdxKeyT 8 true).path.length,
      phiI c [107, 3, 2, 1, 0, 8, 5, 9, 4, 7, 6]
        (fun l => H.ρ.fvert (H.ρ.fdart c.d₀ 3).symm ([0].getD l 0))
        (pathLab (Tree.tdxKeyT 8 true) i) = H.ρ.fvert c.d₀ i := by
    refine rel_path_end c _ _ _ ?_ (by rw [hT]; decide) (by rw [hT]; decide)
    rw [hpl, show pathLab (Tree.tdxKeyT 8 true) 4 = 0 from by decide, phiI_new c _ _ 0 (by rw [hT]; decide)]
    exact v0
  obtain ⟨c', hT', hd', hfs⟩ := cluster_rel H c (Tree.tdxKeyT 8 true)
    (tdx_keyT_mem_t (by norm_num) (by norm_num))
    [107, 3, 2, 1, 0, 8, 5, 9, 4, 7, 6] [103, 2, 1, 0] [0, 3, 4, 1]
    (fun l => H.ρ.fvert (H.ρ.fdart c.d₀ 3).symm ([0].getD l 0))
    (fun _ => H.ρ.fdart (H.ρ.fdart c.d₀ 3).symm 0) c.d₀ c.face_d₀ (by rw [hT]; decide)
    (injN_face c _ _ 3 hE3 _ _ (fun a ha hna => by rw [hpos0 a ha hna]; norm_num) (by rw [hT]; decide) hno)
    hpath (by rw [hT]; decide +kernel)
    (fun m' _ _ h => hEf (by
      have h' : H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ 3).symm 0) = f := h
      rwa [H.ρ.face_fdart] at h'))
    (fun m' hm' hn => by
      rw [hm0 m' hm' hn]
      show H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ 3).symm 0)) = faceLenOf (Tree.tdxKeyT 8 true) 0
      rw [H.ρ.face_fdart, hE3]
      decide)
    (fun m' hm' hn => by
      rw [hm0 m' hm' hn]
      refine newface_vert c _ _ 3 hE3 _ 0 _ 0 (by rw [hT]; decide) ?_
      intro i hi hold
      have hi3 : i < 3 := by
        have e : faceLenOf (Tree.tdxKeyT 8 true) 0 = 3 := by decide
        omega
      interval_cases i
      · exact absurd hold (by rw [hT]; decide)
      · rw [phiI_of_tv c _ _ _ 2 3 m2 (by rw [hT]; decide)]
        exact v1.trans eF2.symm
      · rw [phiI_of_tv c _ _ _ 2 2 m2 (by rw [hT]; decide)]
        exact v2)
  refine ⟨c', hT', hd', rel_faceSet_sub c c' _ [103, 2, 1, 0] [0, 3, 4, 1] _ hfs (by rw [hT]; decide), ?_⟩
  refine (hfs _).2 ⟨0, by decide, ?_⟩
  rw [dartI_new c _ _ _ 0 (by rw [hT]; decide)]
  show H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ 3).symm 0) = H.ρ.face (H.ρ.fdart c.d₀ 3).symm
  rfl

end Erdos64.Planar.Top.R10F.Max9

end

#print axioms Erdos64.Planar.Top.R10F.Max9.x08t_cl
