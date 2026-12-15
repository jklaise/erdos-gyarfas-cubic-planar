/-
Erdős Problem 64 for cubic planar graphs: the extension `hk12.mirror ⊂ hk08` as a cluster (agent MAX9, 2026-12-11).
A cluster of type `hk12.mirror` (`(5,6,3)` along `f`) with a 3-face before its path lies in a cluster of type `hk08`
`(3,5,6,3)` that starts one dart earlier; its face set contains the face set of the first cluster and the 3-face. No
hypothesis `c ∈ Π_f` (`cluster_rel`). Used for the MAX records (3, 1) and (4, 1) in the forward orientation.
-/
module

public import Erdos64.Planar.Top.T54MExt
public import Erdos64.Planar.Top.T54MK10E
public import Erdos64.Planar.Top.T54MK16

/-!
# `hk12.mirror ⊂ hk08` (a 3-face before the path)

Labels of `hk12.mirror`: `F0 = [0,1,4]`, `F1 = [1,2,5,6,7,4]`, `F2 = [2,3,8,9,5]`, path `3,2,1,0`. The 3-face `X`
before the path is read from `E = (fdart F2 1)⁻¹ = 8 → 3`: `8, 3, p` (`facePerm E` is the dart `3 → p` of `f`,
reversed). Labels of `hk08`: `F0 = [5,1,0]` (`X` from position 0), `F1 = [5,7,6,2,1]`, `F2 = [6,10,9,8,3,2]`,
`F3 = [8,4,3]`, path `0,1,2,3,4` (`0 = p`). The one new vertex `p` lies on `f` outside the path, so it is on none of
the three row faces (the two faces of a path edge meet only in its ends), hence it is no old vertex.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Max9

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.L72 Erdos64.Planar.Top.T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **`hk12.mirror ⊂ hk08`, as a cluster**: a cluster of type `hk12.mirror` with a 3-face before its path. -/
theorem x08_cl (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f)
    (h11 : 11 ≤ H.ρ.faceLen f) (hT : c.T = Tree.tdxKeyT 12 true)
    (hX3 : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) = 3) :
    ∃ c' : Cluster H f, c'.T = Tree.tdxKeyT 8 false ∧ c'.d₀ = H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1) ∧
      c.faceSet ⊆ c'.faceSet ∧ H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) ∈ c'.faceSet := by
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
  -- the row faces: `F2` on the path edge 0, `F1` on the path edge 1, `F0` on the path edge 2
  have hP2 : H.ρ.fdart (c.dart ⟨2, m2⟩) 0 = (H.ρ.fdart c.d₀ 0).symm :=
    L72.path_dart_symm c 2 m2 0 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hP1 : H.ρ.fdart (c.dart ⟨1, m1⟩) 0 = (H.ρ.fdart c.d₀ 1).symm :=
    L72.path_dart_symm c 1 m1 0 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hP0 : H.ρ.fdart (c.dart ⟨0, m0⟩) 0 = (H.ρ.fdart c.d₀ 2).symm :=
    L72.path_dart_symm c 0 m0 0 2 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hF2 : H.ρ.face (c.dart ⟨2, m2⟩) = H.ρ.face (H.ρ.fdart c.d₀ 0).symm := by
    rw [← hP2, H.ρ.face_fdart]
  have hF1 : H.ρ.face (c.dart ⟨1, m1⟩) = H.ρ.face (H.ρ.fdart c.d₀ 1).symm := by
    rw [← hP1, H.ρ.face_fdart]
  have hF0 : H.ρ.face (c.dart ⟨0, m0⟩) = H.ρ.face (H.ρ.fdart c.d₀ 2).symm := by
    rw [← hP0, H.ρ.face_fdart]
  -- the dart of `f` before the path
  have hn1 : 1 ≤ H.ρ.faceLen f := by omega
  have hper : H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1 + 1) = c.d₀ := by
    have h := H.ρ.fdart_add_faceLen c.d₀ 0
    rw [c.face_d₀, H.ρ.fdart_zero, Nat.zero_add] at h
    rw [Nat.sub_add_cancel hn1]
    exact h
  have hD : H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm = c.d₀ := by
    rw [k10e_rot_fdart_symm H, hper]
  have r0 : H.ρ.rot c.d₀ = H.ρ.fdart (c.dart ⟨2, m2⟩) 1 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨2, m2⟩) 0
    rw [hP2, SimpleGraph.Dart.symm_symm] at h
    exact h
  have rr0 : H.ρ.rot (H.ρ.rot c.d₀) = (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    have h : H.ρ.rot (H.ρ.rot (H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm)) =
        H.ρ.rot (H.ρ.rot c.d₀) := by rw [hD]
    rw [H.ρ.rot_rot_rot H.cubic] at h
    exact h.symm
  -- the 3-face `X`, read from `E = 8 → 3`
  have s0 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm = (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← r0, rr0]
  have hEface : H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm = H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) := by
    rw [← H.ρ.face_facePerm (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm, s0]
    rfl
  have hE3 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm) = 3 := by
    rw [hEface]
    exact hX3
  have hEf : H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm ≠ f := by
    intro h
    have h' := congrArg H.ρ.faceLen h
    rw [hE3] at h'
    omega
  have v0 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm 0 = H.ρ.fvert (c.dart ⟨2, m2⟩) 2 :=
    H.ρ.fvert_symm_zero _ 1
  have v1 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm 1 = H.ρ.fvert (c.dart ⟨2, m2⟩) 1 :=
    H.ρ.fvert_symm_one _ 1
  have f1 : H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm (0 + 1) = (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    rw [H.ρ.fdart_succ _ 0, H.ρ.fdart_zero (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm, s0]
  have v2 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm 2 = H.ρ.fvert c.d₀ (H.ρ.faceLen f - 1) := by
    have h := H.ρ.snd_fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm (0 + 1)
    rw [f1] at h
    exact h.symm
  -- `p` is on none of the row faces
  have hfL : H.ρ.faceLen (H.ρ.face c.d₀) = H.ρ.faceLen f := by rw [c.face_d₀]
  have hmemf : ∀ j, H.ρ.fvert c.d₀ j ∈ H.ρ.faceVerts (H.ρ.face c.d₀) := fun j => H.ρ.fvert_mem_faceVerts_ex _ j
  have hpoff : ∀ k, k ≤ 2 → H.ρ.face (H.ρ.fdart c.d₀ k).symm ∉ H.exc →
      H.ρ.fvert c.d₀ (H.ρ.faceLen f - 1) ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ k).symm) := by
    intro k hk hn hq
    have hx1 : H.ρ.fvert c.d₀ (H.ρ.faceLen f - 1) ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ k)) := by
      rw [H.ρ.face_fdart]
      exact hmemf _
    rcases H.common_vertex_two_faces (H.ρ.fdart c.d₀ k) (Or.inr hn) hx1 hq with h | h
    · exact ne_fvert c.d₀ _ hfL (by omega) (by omega) (by omega) h
    · exact ne_fvert c.d₀ _ hfL (by omega) (by omega) (by omega) (h.trans (H.ρ.snd_fdart c.d₀ k))
  have hp0 : ∀ k, H.ρ.fvert (c.dart ⟨0, m0⟩) k ≠ H.ρ.fvert c.d₀ (H.ρ.faceLen f - 1) := by
    intro k h
    apply hpoff 2 (by norm_num) (by rw [← hF0]; exact H.normal_of_faceLen_le (by rw [l0]; norm_num))
    rw [← hF0, ← h]
    exact H.ρ.fvert_mem_faceVerts_ex _ _
  have hp1 : ∀ k, H.ρ.fvert (c.dart ⟨1, m1⟩) k ≠ H.ρ.fvert c.d₀ (H.ρ.faceLen f - 1) := by
    intro k h
    apply hpoff 1 (by norm_num) (by rw [← hF1]; exact H.normal_of_faceLen_le (by rw [l1]; norm_num))
    rw [← hF1, ← h]
    exact H.ρ.fvert_mem_faceVerts_ex _ _
  have hp2 : ∀ k, H.ρ.fvert (c.dart ⟨2, m2⟩) k ≠ H.ρ.fvert c.d₀ (H.ρ.faceLen f - 1) := by
    intro k h
    apply hpoff 0 (by norm_num) (by rw [← hF2]; exact H.normal_of_faceLen_le (by rw [l2]; norm_num))
    rw [← hF2, ← h]
    exact H.ρ.fvert_mem_faceVerts_ex _ _
  -- the new label `0` of `hk08` at position 2 of `X`
  have hpos2 : ∀ a < (Tree.tdxKeyT 8 false).n, c.T.n ≤ [107, 3, 2, 1, 0, 8, 5, 9, 4, 7, 6].getD a c.T.n →
      [2].getD a 0 = 2 := by
    rw [hT]; decide
  have hno : ∀ a < (Tree.tdxKeyT 8 false).n, c.T.n ≤ [107, 3, 2, 1, 0, 8, 5, 9, 4, 7, 6].getD a c.T.n →
      ∀ v : Fin c.T.n, c.φ v ≠ H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm ([2].getD a 0) := by
    intro a ha hna v
    rw [hpos2 a ha hna, v2]
    obtain ⟨v, hv⟩ := v
    have hv10 : v < 10 := by omega
    interval_cases v
    · rw [← fvert_tv_nat c 0 m0 0 ⟨0, hv⟩ 0 rfl (by rw [hT]; decide)]; exact hp0 0
    · rw [← fvert_tv_nat c 0 m0 1 ⟨1, hv⟩ 1 rfl (by rw [hT]; decide)]; exact hp0 1
    · rw [← fvert_tv_nat c 1 m1 1 ⟨2, hv⟩ 2 rfl (by rw [hT]; decide)]; exact hp1 1
    · rw [← fvert_tv_nat c 2 m2 1 ⟨3, hv⟩ 3 rfl (by rw [hT]; decide)]; exact hp2 1
    · rw [← fvert_tv_nat c 0 m0 2 ⟨4, hv⟩ 4 rfl (by rw [hT]; decide)]; exact hp0 2
    · rw [← fvert_tv_nat c 1 m1 2 ⟨5, hv⟩ 5 rfl (by rw [hT]; decide)]; exact hp1 2
    · rw [← fvert_tv_nat c 1 m1 3 ⟨6, hv⟩ 6 rfl (by rw [hT]; decide)]; exact hp1 3
    · rw [← fvert_tv_nat c 1 m1 4 ⟨7, hv⟩ 7 rfl (by rw [hT]; decide)]; exact hp1 4
    · rw [← fvert_tv_nat c 2 m2 2 ⟨8, hv⟩ 8 rfl (by rw [hT]; decide)]; exact hp2 2
    · rw [← fvert_tv_nat c 2 m2 3 ⟨9, hv⟩ 9 rfl (by rw [hT]; decide)]; exact hp2 3
  have hm0 : ∀ m' < (Tree.tdxKeyT 8 false).faces.length,
      c.T.faces.length ≤ [103, 2, 1, 0].getD m' c.T.faces.length → m' = 0 := by
    rw [hT]; decide
  have hpath : ∀ i < (Tree.tdxKeyT 8 false).path.length,
      phiI c [107, 3, 2, 1, 0, 8, 5, 9, 4, 7, 6]
        (fun l => H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm ([2].getD l 0))
        (pathLab (Tree.tdxKeyT 8 false) i) = H.ρ.fvert (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) i := by
    refine rel_path_start c hn1 _ _ _ ?_ (by rw [hT]; decide)
    rw [show pathLab (Tree.tdxKeyT 8 false) 0 = 0 from by decide, phiI_new c _ _ 0 (by rw [hT]; decide)]
    exact v2
  obtain ⟨c', hT', hd', hfs⟩ := cluster_rel H c (Tree.tdxKeyT 8 false)
    (tdx_keyT_mem_f (by norm_num) (by norm_num))
    [107, 3, 2, 1, 0, 8, 5, 9, 4, 7, 6] [103, 2, 1, 0] [0, 2, 2, 2]
    (fun l => H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm ([2].getD l 0))
    (fun _ => H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm 0) (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1))
    (by rw [H.ρ.face_fdart, c.face_d₀]) (by rw [hT]; decide)
    (injN_face c _ _ 3 hE3 _ _ (fun a ha hna => by rw [hpos2 a ha hna]; norm_num) (by rw [hT]; decide) hno)
    hpath (by rw [hT]; decide +kernel)
    (fun m' _ _ h => hEf (by
      have h' : H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm 0) = f := h
      rwa [H.ρ.face_fdart] at h'))
    (fun m' hm' hn => by
      rw [hm0 m' hm' hn]
      show H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm 0)) =
        faceLenOf (Tree.tdxKeyT 8 false) 0
      rw [H.ρ.face_fdart, hE3]
      decide)
    (fun m' hm' hn => by
      rw [hm0 m' hm' hn]
      refine newface_vert c _ _ 3 hE3 _ 0 _ 0 (by rw [hT]; decide) ?_
      intro i hi hold
      have hi3 : i < 3 := by
        have e : faceLenOf (Tree.tdxKeyT 8 false) 0 = 3 := by decide
        omega
      interval_cases i
      · rw [phiI_of_tv c _ _ _ 2 2 m2 (by rw [hT]; decide)]
        exact v0
      · rw [phiI_of_tv c _ _ _ 2 1 m2 (by rw [hT]; decide)]
        exact v1
      · exact absurd hold (by rw [hT]; decide))
  refine ⟨c', hT', hd', rel_faceSet_sub c c' _ [103, 2, 1, 0] [0, 2, 2, 2] _ hfs (by rw [hT]; decide), ?_⟩
  refine (hfs _).2 ⟨0, by decide, ?_⟩
  rw [dartI_new c _ _ _ 0 (by rw [hT]; decide)]
  show H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm 0) = H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)
  rw [H.ρ.face_fdart, hEface]

end Erdos64.Planar.Top.R10F.Max9

end

#print axioms Erdos64.Planar.Top.R10F.Max9.x08_cl
