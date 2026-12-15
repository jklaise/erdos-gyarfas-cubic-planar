/-
Erdős Problem 64 for cubic planar graphs: key 4, no 9-face after the path (mirror), by the extension
`hk04.mirror ⊂ hk13.mirror` (agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MExt
public import Erdos64.Planar.Top.T54MK10E
public import Erdos64.Planar.Top.T54MK16

/-!
# Key 4: the face `Xk` after the path is not a 9-face (mirror)

Labels of `hk04.mirror`: `F0 = [0,1,4]`, `F1 = [1,2,5,6,4]`, `F2 = [2,3,5]`, path `3,2,1,0`. The face `Xk` after
the path runs `q → 0 → 4 → 6`. If `|Xk| = 9`, then the cluster plus `Xk` is a cluster of type `hk13.mirror`, against
`c ∈ Π_f` (`rel_ext_false`). The vertices `1, 2, 3, 5` are not on `Xk`: `1` by the edge `1 0` (faces `F0`, `f`);
`2, 5` lie on `F1` with `4` and are not adjacent to `4` (neighbours `1, 0, 6`); `3` lies on `f` with `0` and is not
adjacent to `0` (neighbours `q, 4, 1`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Key 4, mirror: the face after the path is not a 9-face.** -/
theorem k04t_xk (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (h11 : 11 ≤ H.ρ.faceLen f) (hT : c.T = Tree.tdxKeyT 4 true) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 9 := by
  have hpl : c.T.path.length = 4 := by rw [hT]; decide
  rw [hpl]
  intro hX9
  have hl : c.T.faces.length = 3 := by rw [hT]; decide
  have hn7 : c.T.n = 7 := by rw [hT]; decide
  have m0 : 0 < c.T.faces.length := by omega
  have m1 : 1 < c.T.faces.length := by omega
  have m2 : 2 < c.T.faces.length := by omega
  have L0 : (c.T.faces.getD 0 []).length = 3 := by rw [hT]; decide
  have L1 : (c.T.faces.getD 1 []).length = 5 := by rw [hT]; decide
  have L2 : (c.T.faces.getD 2 []).length = 3 := by rw [hT]; decide
  have l0 : H.ρ.faceLen (H.ρ.face (c.dart ⟨0, m0⟩)) = 3 := by rw [L72.face_len_tv c 0 m0, L0]
  have l1 : H.ρ.faceLen (H.ρ.face (c.dart ⟨1, m1⟩)) = 5 := by rw [L72.face_len_tv c 1 m1, L1]
  -- darts of the type faces
  have hP : H.ρ.fdart (c.dart ⟨0, m0⟩) 0 = (H.ρ.fdart c.d₀ 2).symm :=
    L72.path_dart_symm c 0 m0 0 2 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hQ : H.ρ.fdart (c.dart ⟨1, m1⟩) 4 = (H.ρ.fdart (c.dart ⟨0, m0⟩) 1).symm :=
    L72.tdart_symm c 1 0 m1 m0 4 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hS : H.ρ.fdart (c.dart ⟨2, m2⟩) 0 = (H.ρ.fdart c.d₀ 0).symm :=
    L72.path_dart_symm c 2 m2 0 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have p0 : H.ρ.fdart (c.dart ⟨0, m0⟩) (2 + 1) = H.ρ.fdart (c.dart ⟨0, m0⟩) 0 := by
    have h := H.ρ.fdart_add_faceLen (c.dart ⟨0, m0⟩) 0
    rw [l0] at h
    exact h
  -- the rotations at the type vertices 0 and 4
  have ra : H.ρ.rot (H.ρ.fdart (c.dart ⟨0, m0⟩) 0) = H.ρ.fdart c.d₀ 3 := by
    have h := k10e_rot_fdart_symm H c.d₀ 2
    rw [← hP] at h
    exact h
  have rb : H.ρ.rot (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm = H.ρ.fdart (c.dart ⟨0, m0⟩) 0 := by
    rw [k10e_rot_fdart_symm H, p0]
  have rc : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 4) = H.ρ.fdart (c.dart ⟨0, m0⟩) 2 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨0, m0⟩) 1
    rw [← hQ] at h
    exact h
  have rd : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).symm = H.ρ.fdart (c.dart ⟨1, m1⟩) 4 :=
    k10e_rot_fdart_symm H _ 3
  have e0 : H.ρ.rot (H.ρ.fdart c.d₀ 3) = (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm := by
    rw [← ra, ← rb, H.ρ.rot_rot_rot H.cubic]
  -- the walk along `Xk` from `E = q → 0`
  have s0 : H.ρ.facePerm (H.ρ.fdart c.d₀ 3).symm = (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, e0]
  have s1 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm = (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← rc, ← rd, H.ρ.rot_rot_rot H.cubic]
  have f1 : H.ρ.fdart (H.ρ.fdart c.d₀ 3).symm (0 + 1) = (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm := by
    rw [H.ρ.fdart_succ _ 0, H.ρ.fdart_zero (H.ρ.fdart c.d₀ 3).symm, s0]
  have f2 : H.ρ.fdart (H.ρ.fdart c.d₀ 3).symm (0 + 1 + 1) = (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).symm := by
    rw [H.ρ.fdart_succ _ (0 + 1), f1, s1]
  have hXE : H.ρ.nbr c.d₀ (4 - 1) = H.ρ.face (H.ρ.fdart c.d₀ 3).symm := by
    rw [← H.ρ.face_spoke c.d₀ _]
    show H.ρ.face (H.ρ.rot (H.ρ.fdart c.d₀ 3)) = _
    rw [H.ρ.face_rot]
  have hE9 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ 3).symm) = 9 := by rw [← hXE]; exact hX9
  have hEn : H.ρ.face (H.ρ.fdart c.d₀ 3).symm ∉ H.exc := H.normal_of_faceLen_le (by rw [hE9]; norm_num)
  -- the old vertices on `Xk`
  have v0 : H.ρ.fvert (H.ρ.fdart c.d₀ 3).symm 0 = H.ρ.fvert c.d₀ 4 := H.ρ.fvert_symm_zero _ 3
  have v1 : H.ρ.fvert (H.ρ.fdart c.d₀ 3).symm 1 = H.ρ.fvert (c.dart ⟨0, m0⟩) 0 := by
    rw [H.ρ.fvert_symm_one]
    show H.ρ.fvert c.d₀ 3 = (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).fst
    rw [hP]
    exact (H.ρ.snd_fdart c.d₀ 2).symm
  have v2 : H.ρ.fvert (H.ρ.fdart c.d₀ 3).symm 2 = H.ρ.fvert (c.dart ⟨0, m0⟩) 2 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart c.d₀ 3).symm (0 + 1)
    rw [f1] at h
    exact h.symm
  have v3 : H.ρ.fvert (H.ρ.fdart c.d₀ 3).symm 3 = H.ρ.fvert (c.dart ⟨1, m1⟩) 3 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart c.d₀ 3).symm (0 + 1 + 1)
    rw [f2] at h
    exact h.symm
  have hmemE : ∀ j, H.ρ.fvert (H.ρ.fdart c.d₀ 3).symm j ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 3).symm) :=
    fun j => H.ρ.fvert_mem_faceVerts_ex _ j
  have hEne : ∀ m (hm : m < c.T.faces.length), H.ρ.faceLen (H.ρ.face (c.dart ⟨m, hm⟩)) ≠ 9 →
      H.ρ.face (H.ρ.fdart c.d₀ 3).symm ≠ H.ρ.face (c.dart ⟨m, hm⟩) := by
    intro m hm h9 h
    rw [← h, hE9] at h9
    exact h9 rfl
  have hEf : H.ρ.face (H.ρ.fdart c.d₀ 3).symm ≠ f := by
    intro h
    have h' := congrArg H.ρ.faceLen h
    rw [hE9] at h'
    omega
  -- the type vertex 1 is not on `Xk` (the edge `0 1` lies on `F0` and `f`)
  have off1 : H.ρ.fvert (c.dart ⟨0, m0⟩) 1 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 3).symm) := by
    have h : (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).snd ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 3).symm) :=
      not_mem_of_edge H _ hEn (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).symm
        (by show H.ρ.fvert (c.dart ⟨0, m0⟩) 0 ∈ _; rw [← v1]; exact hmemE 1)
        (by rw [hP, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart, c.face_d₀]; exact hEf)
        (by rw [SimpleGraph.Dart.symm_symm, H.ρ.face_fdart]; exact hEne 0 m0 (by rw [l0]; norm_num))
    rw [H.ρ.snd_fdart] at h
    exact h
  -- the type vertex 4 has the neighbours 1, 0, 6
  have nadj4 : ∀ x, x ≠ H.ρ.fvert (c.dart ⟨1, m1⟩) 5 → x ≠ H.ρ.fvert (c.dart ⟨0, m0⟩) 3 →
      x ≠ H.ρ.fvert (c.dart ⟨1, m1⟩) 3 → ¬ G.Adj x (H.ρ.fvert (c.dart ⟨1, m1⟩) 4) := by
    intro x h0 h1 h2
    have e2 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 4)) = (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).symm := by
      rw [← rd, H.ρ.rot_rot_rot H.cubic]
    refine not_adj_of_star H (H.ρ.fdart (c.dart ⟨1, m1⟩) 4) x ?_ ?_ ?_
    · rw [H.ρ.snd_fdart]
      exact h0
    · rw [rc, H.ρ.snd_fdart]
      exact h1
    · rw [e2]
      exact h2
  have hy4 : H.ρ.fvert (c.dart ⟨1, m1⟩) 4 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 3).symm) := by
    have e : H.ρ.fvert (c.dart ⟨1, m1⟩) 4 = H.ρ.fvert (c.dart ⟨0, m0⟩) 2 := by
      show (H.ρ.fdart (c.dart ⟨1, m1⟩) 4).fst = _
      rw [hQ]
      exact H.ρ.snd_fdart _ 1
    rw [e, ← v2]
    exact hmemE 2
  -- the type vertices 2 and 5 are not on `Xk` (both lie on `F1` with 4, and are not adjacent to 4)
  have off2 : H.ρ.fvert (c.dart ⟨1, m1⟩) 1 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 3).symm) :=
    not_mem_of_nonadj H _ _ (hEne 1 m1 (by rw [l1]; norm_num)) hEn _ _
      (fvert_tv_ne c 1 1 m1 m1 1 4 (by omega) (by omega) (by rw [hT]; decide)) hy4
      (H.ρ.fvert_mem_faceVerts_ex _ _) (H.ρ.fvert_mem_faceVerts_ex _ _)
      (nadj4 _ (fvert_tv_ne c 1 1 m1 m1 1 5 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 1 3 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 1 m1 m1 1 3 (by omega) (by omega) (by rw [hT]; decide)))
  have off5 : H.ρ.fvert (c.dart ⟨1, m1⟩) 2 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 3).symm) :=
    not_mem_of_nonadj H _ _ (hEne 1 m1 (by rw [l1]; norm_num)) hEn _ _
      (fvert_tv_ne c 1 1 m1 m1 2 4 (by omega) (by omega) (by rw [hT]; decide)) hy4
      (H.ρ.fvert_mem_faceVerts_ex _ _) (H.ρ.fvert_mem_faceVerts_ex _ _)
      (nadj4 _ (fvert_tv_ne c 1 1 m1 m1 2 5 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 2 3 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 1 m1 m1 2 3 (by omega) (by omega) (by rw [hT]; decide)))
  -- the type vertex 3 is not on `Xk` (it lies on `f` with 0 and is not adjacent to 0)
  have e3 : H.ρ.fvert (c.dart ⟨2, m2⟩) 1 = H.ρ.fvert c.d₀ 0 := by
    have h := H.ρ.snd_fdart (c.dart ⟨2, m2⟩) 0
    rw [hS] at h
    exact h.symm
  have ez : H.ρ.fvert (c.dart ⟨0, m0⟩) 0 = H.ρ.fvert c.d₀ 3 := by
    show (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).fst = _
    rw [hP]
    exact H.ρ.snd_fdart c.d₀ 2
  have hfL : H.ρ.faceLen (H.ρ.face c.d₀) = H.ρ.faceLen f := by rw [c.face_d₀]
  have hmemf : ∀ j, H.ρ.fvert c.d₀ j ∈ H.ρ.faceVerts f := by
    intro j
    have h := H.ρ.fvert_mem_faceVerts_ex c.d₀ j
    rwa [c.face_d₀] at h
  have off3 : H.ρ.fvert (c.dart ⟨2, m2⟩) 1 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 3).symm) := by
    rw [e3]
    refine not_mem_of_nonadj H _ f hEf hEn _ (H.ρ.fvert c.d₀ 3) ?_ ?_ ?_ ?_ ?_
    · exact ne_fvert c.d₀ _ hfL (by omega) (by omega) (by norm_num)
    · rw [← ez, ← v1]
      exact hmemE 1
    · exact hmemf _
    · exact hmemf _
    · refine not_adj_of_star H (H.ρ.fdart c.d₀ 3) _ ?_ ?_ ?_
      · rw [H.ρ.snd_fdart]
        exact ne_fvert c.d₀ _ hfL (by omega) (by omega) (by norm_num)
      · rw [e0]
        show H.ρ.fvert c.d₀ 0 ≠ H.ρ.fvert (c.dart ⟨0, m0⟩) 2
        rw [← e3]
        exact fvert_tv_ne c 2 0 m2 m0 1 2 (by omega) (by omega) (by rw [hT]; decide)
      · rw [e0, rb, H.ρ.snd_fdart, ← e3]
        exact fvert_tv_ne c 2 0 m2 m0 1 (0 + 1) (by omega) (by omega) (by rw [hT]; decide)
  -- the extension to `hk13.mirror`
  have hpos : ∀ a < (Tree.tdxKeyT 13 true).n,
      c.T.n ≤ [107, 0, 1, 2, 3, 4, 6, 107, 107, 107, 107, 107, 5].getD a c.T.n →
      ([0, 0, 0, 0, 0, 0, 0, 4, 5, 6, 7, 8, 0].getD a 0 = 0 ∨ 4 ≤ [0, 0, 0, 0, 0, 0, 0, 4, 5, 6, 7, 8, 0].getD a 0) ∧
        [0, 0, 0, 0, 0, 0, 0, 4, 5, 6, 7, 8, 0].getD a 0 < 9 := by
    rw [hT]; decide
  have hno : ∀ a < (Tree.tdxKeyT 13 true).n,
      c.T.n ≤ [107, 0, 1, 2, 3, 4, 6, 107, 107, 107, 107, 107, 5].getD a c.T.n → ∀ v : Fin c.T.n,
        c.φ v ≠ H.ρ.fvert (H.ρ.fdart c.d₀ 3).symm ([0, 0, 0, 0, 0, 0, 0, 4, 5, 6, 7, 8, 0].getD a 0) := by
    intro a ha hna v
    obtain ⟨h04, h9⟩ := hpos a ha hna
    obtain ⟨v, hv⟩ := v
    have hv7 : v < 7 := by omega
    have hpE : ∀ j, 1 ≤ j → j < 4 → ∀ k, H.ρ.fvert (H.ρ.fdart c.d₀ 3).symm j = k →
        k ≠ H.ρ.fvert (H.ρ.fdart c.d₀ 3).symm ([0, 0, 0, 0, 0, 0, 0, 4, 5, 6, 7, 8, 0].getD a 0) := by
      intro j hj1 hj4 k hk
      rw [← hk]
      exact ne_fvert _ 9 hE9 (by omega) h9 (by omega)
    have hoff : ∀ k, k ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 3).symm) →
        k ≠ H.ρ.fvert (H.ρ.fdart c.d₀ 3).symm ([0, 0, 0, 0, 0, 0, 0, 4, 5, 6, 7, 8, 0].getD a 0) :=
      fun k hk h => hk (by rw [h]; exact hmemE _)
    interval_cases v
    · exact hpE 1 le_rfl (by norm_num) _ (v1.trans (fvert_tv_nat c 0 m0 0 ⟨0, hv⟩ 0 rfl (by rw [hT]; decide)))
    · exact hoff _ (by rw [← fvert_tv_nat c 0 m0 1 ⟨1, hv⟩ 1 rfl (by rw [hT]; decide)]; exact off1)
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 1 ⟨2, hv⟩ 2 rfl (by rw [hT]; decide)]; exact off2)
    · exact hoff _ (by rw [← fvert_tv_nat c 2 m2 1 ⟨3, hv⟩ 3 rfl (by rw [hT]; decide)]; exact off3)
    · exact hpE 2 (by norm_num) (by norm_num) _
        (v2.trans (fvert_tv_nat c 0 m0 2 ⟨4, hv⟩ 4 rfl (by rw [hT]; decide)))
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 2 ⟨5, hv⟩ 5 rfl (by rw [hT]; decide)]; exact off5)
    · exact hpE 3 (by norm_num) (by norm_num) _
        (v3.trans (fvert_tv_nat c 1 m1 3 ⟨6, hv⟩ 6 rfl (by rw [hT]; decide)))
  have hm0 : ∀ m' < (Tree.tdxKeyT 13 true).faces.length,
      c.T.faces.length ≤ [103, 0, 1, 2].getD m' c.T.faces.length → m' = 0 := by
    rw [hT]; decide
  refine rel_ext_false H c hc (Tree.tdxKeyT 13 true) (tdx_keyT_mem_t (by norm_num) (by norm_num))
    [107, 0, 1, 2, 3, 4, 6, 107, 107, 107, 107, 107, 5] [103, 0, 1, 2] [0, 0, 0, 0]
    (fun l => H.ρ.fvert (H.ρ.fdart c.d₀ 3).symm ([0, 0, 0, 0, 0, 0, 0, 4, 5, 6, 7, 8, 0].getD l 0))
    (fun _ => H.ρ.fdart (H.ρ.fdart c.d₀ 3).symm 0) c.d₀ c.face_d₀ (by rw [hT]; decide)
    (injN_face c _ _ 9 hE9 _ _ (fun a ha hna => (hpos a ha hna).2) (by rw [hT]; decide) hno)
    (rel_path_end c _ _ _ ?_ (by rw [hT]; decide) (by rw [hT]; decide)) (by rw [hT]; decide +kernel)
    (fun m' _ _ h => hEf (by
      have h' : H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ 3).symm 0) = f := h
      rwa [H.ρ.face_fdart] at h'))
    (fun m' hm' hn => by
      rw [hm0 m' hm' hn]
      show H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ 3).symm 0)) = faceLenOf (Tree.tdxKeyT 13 true) 0
      rw [H.ρ.face_fdart, hE9]
      decide)
    (fun m' hm' hn => by
      rw [hm0 m' hm' hn]
      refine newface_vert c _ _ 9 hE9 _ 0 _ 0 (by rw [hT]; decide) ?_
      intro i hi hold
      have hi9 : i < 9 := by
        have e : faceLenOf (Tree.tdxKeyT 13 true) 0 = 9 := by decide
        omega
      interval_cases i
      · exact absurd hold (by rw [hT]; decide)
      · rw [phiI_of_tv c _ _ _ 0 0 m0 (by rw [hT]; decide)]
        exact v1
      · rw [phiI_of_tv c _ _ _ 0 2 m0 (by rw [hT]; decide)]
        exact v2
      · rw [phiI_of_tv c _ _ _ 1 3 m1 (by rw [hT]; decide)]
        exact v3
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide))
    (by rw [hT]; decide) 0 (by decide) (by rw [hT]; decide)
    (not_mem_faceSet_len c (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ 3).symm 0))
      (by rw [H.ρ.face_fdart, hE9, hT]; decide))
  -- the last path vertex of `hk13.mirror` is the vertex of `f` after the path
  rw [hpl, show pathLab (Tree.tdxKeyT 13 true) 4 = 0 from by decide, phiI_new c _ _ 0 (by rw [hT]; decide)]
  exact v0

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.k04t_xk
