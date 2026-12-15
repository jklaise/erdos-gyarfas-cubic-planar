/-
Erdős Problem 64 for cubic planar graphs: key 11 (plain), the face before the path is neither a 9-face (extension
`hk11 ⊂ hk19`) nor a 6-face (extension `hk11 ⊂ hk05`) (agent MAX9, 2026-12-11). The proof of T54M's `k04f_x0`
(`T54MX04.lean`, `hk04 ⊂ hk13`) for the type `hk11`.
-/
module

public import Erdos64.Planar.Top.T54MExt
public import Erdos64.Planar.Top.T54MK10E
public import Erdos64.Planar.Top.T54MK16

/-!
# Key 11: the face `X0` before the path is not a 9-face and not a 6-face (plain)

Labels of `hk11`: `F0 = [3,1,0]`, `F1 = [3,6,5,4,2,1]`, path `0,1,2`. The face `X0` before the path runs
`6 → 3 → 0 → p` (`E = (fdart F1 0)⁻¹`, then `(fdart F0 2)⁻¹`, then the dart of `f` before the path, reversed).
If `|X0| = 9`, then `X0` plus the cluster is a cluster of type `hk19` `(9,3,6)`; if `|X0| = 6`, of type `hk05`
`(6,3,6)`; both against `c ∈ Π_f` (`rel_ext_false`). The vertices `1, 2, 4, 5` are not on `X0`: `1` by the edge
`1 0` (faces `F0`, `f`); `5, 4, 2` (positions 2, 3, 4 of `F1`) lie on `F1` with `3` and are not adjacent to `3`
(neighbours `6, 0, 1`). For the 6-face, `X0 ≠ F1` because `X0` holds the reverse of the dart `3 → 6` of `F1`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Max9

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.L72 Erdos64.Planar.Top.T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Key 11, plain: the face before the path is not a 9-face** (`hk11 ⊂ hk19`). -/
theorem k11f_x0 (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (h11 : 11 ≤ H.ρ.faceLen f) (hT : c.T = Tree.tdxKeyT 11 false) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) ≠ 9 := by
  intro hX9
  have hl : c.T.faces.length = 2 := by rw [hT]; decide
  have hpl : c.T.path.length = 3 := by rw [hT]; decide
  have hn7 : c.T.n = 7 := by rw [hT]; decide
  have m0 : 0 < c.T.faces.length := by omega
  have m1 : 1 < c.T.faces.length := by omega
  have L0 : (c.T.faces.getD 0 []).length = 3 := by rw [hT]; decide
  have L1 : (c.T.faces.getD 1 []).length = 6 := by rw [hT]; decide
  have l0 : H.ρ.faceLen (H.ρ.face (c.dart ⟨0, m0⟩)) = 3 := by rw [L72.face_len_tv c 0 m0, L0]
  have l1 : H.ρ.faceLen (H.ρ.face (c.dart ⟨1, m1⟩)) = 6 := by rw [L72.face_len_tv c 1 m1, L1]
  -- darts of the type faces
  have hP : H.ρ.fdart (c.dart ⟨0, m0⟩) 1 = (H.ρ.fdart c.d₀ 0).symm :=
    L72.path_dart_symm c 0 m0 1 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hQ : H.ρ.fdart (c.dart ⟨1, m1⟩) 5 = (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).symm :=
    L72.tdart_symm c 1 0 m1 m0 5 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have p0 : H.ρ.fdart (c.dart ⟨0, m0⟩) (2 + 1) = H.ρ.fdart (c.dart ⟨0, m0⟩) 0 := by
    have h := H.ρ.fdart_add_faceLen (c.dart ⟨0, m0⟩) 0
    rw [l0] at h
    exact h
  have p1 : H.ρ.fdart (c.dart ⟨1, m1⟩) (5 + 1) = H.ρ.fdart (c.dart ⟨1, m1⟩) 0 := by
    have h := H.ρ.fdart_add_faceLen (c.dart ⟨1, m1⟩) 0
    rw [l1] at h
    exact h
  -- the dart of `f` before the path
  have hn1 : 1 ≤ H.ρ.faceLen f := by omega
  have hper : H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1 + 1) = c.d₀ := by
    have h := H.ρ.fdart_add_faceLen c.d₀ 0
    rw [c.face_d₀, H.ρ.fdart_zero, Nat.zero_add] at h
    rw [Nat.sub_add_cancel hn1]
    exact h
  have hD : H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm = c.d₀ := by
    rw [k10e_rot_fdart_symm H, hper]
  -- the rotations at the type vertices 0 and 3
  have r0 : H.ρ.rot c.d₀ = H.ρ.fdart (c.dart ⟨0, m0⟩) 2 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨0, m0⟩) 1
    rw [hP, SimpleGraph.Dart.symm_symm] at h
    exact h
  have r3a : H.ρ.rot (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm = H.ρ.fdart (c.dart ⟨0, m0⟩) 0 := by
    rw [k10e_rot_fdart_symm H, p0]
  have r3b : H.ρ.rot (H.ρ.fdart (c.dart ⟨0, m0⟩) 0) = H.ρ.fdart (c.dart ⟨1, m1⟩) 0 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨1, m1⟩) 5
    rw [hQ, SimpleGraph.Dart.symm_symm, p1] at h
    exact h
  have rr0 : H.ρ.rot (H.ρ.rot c.d₀) = (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    have h : H.ρ.rot (H.ρ.rot (H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm)) =
        H.ρ.rot (H.ρ.rot c.d₀) := by rw [hD]
    rw [H.ρ.rot_rot_rot H.cubic] at h
    exact h.symm
  -- the walk along `X0` from `E = 6 → 3`
  have s1 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm = (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← r3b, ← r3a, H.ρ.rot_rot_rot H.cubic]
  have s0 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm =
      (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← r0, rr0]
  have f1 : H.ρ.fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm (0 + 1) = (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm := by
    rw [H.ρ.fdart_succ _ 0, H.ρ.fdart_zero (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm, s1]
  have f2 : H.ρ.fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm (0 + 1 + 1) =
      (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    rw [H.ρ.fdart_succ _ (0 + 1), f1, s0]
  have hXE : H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) = H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm := by
    rw [← H.ρ.face_spoke c.d₀ _]
    show H.ρ.face (H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1))) = _
    rw [H.ρ.face_rot, ← f2, H.ρ.face_fdart]
  have hE9 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) = 9 := by rw [← hXE]; exact hX9
  have hEn : H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ∉ H.exc :=
    H.normal_of_faceLen_le (by rw [hE9]; norm_num)
  -- the old vertices on `X0`
  have v0 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 0 = H.ρ.fvert (c.dart ⟨1, m1⟩) 1 :=
    H.ρ.fvert_symm_zero _ 0
  have v1 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 1 = H.ρ.fvert (c.dart ⟨1, m1⟩) 0 :=
    H.ρ.fvert_symm_one _ 0
  have v2 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 2 = H.ρ.fvert (c.dart ⟨0, m0⟩) 2 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm (0 + 1)
    rw [f1] at h
    exact h.symm
  have v3 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 3 = H.ρ.fvert c.d₀ (H.ρ.faceLen f - 1) := by
    have h := H.ρ.snd_fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm (0 + 1 + 1)
    rw [f2] at h
    exact h.symm
  have hmemE : ∀ j, H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm j ∈
      H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) := fun j => H.ρ.fvert_mem_faceVerts_ex _ j
  have hEne : ∀ m (hm : m < c.T.faces.length), H.ρ.faceLen (H.ρ.face (c.dart ⟨m, hm⟩)) ≠ 9 →
      H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ≠ H.ρ.face (c.dart ⟨m, hm⟩) := by
    intro m hm h9 h
    rw [← h, hE9] at h9
    exact h9 rfl
  have hEf : H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ≠ f := by
    intro h
    have h' := congrArg H.ρ.faceLen h
    rw [hE9] at h'
    omega
  -- the type vertex 1 is not on `X0` (the edge `1 0` lies on `F0` and `f`)
  have off1 : H.ρ.fvert (c.dart ⟨0, m0⟩) 1 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) := by
    have hy : (H.ρ.fdart (c.dart ⟨0, m0⟩) 1).snd ∈
        H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) := by
      rw [H.ρ.snd_fdart]
      have h := hmemE 2
      rw [v2] at h
      exact h
    refine not_mem_of_edge H _ hEn (H.ρ.fdart (c.dart ⟨0, m0⟩) 1) hy ?_ ?_
    · rw [H.ρ.face_fdart]
      exact hEne 0 m0 (by rw [l0]; norm_num)
    · rw [hP, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart, c.face_d₀]
      exact hEf
  -- the type vertex 3 has the neighbours 6, 0, 1
  have nadj3 : ∀ x, x ≠ H.ρ.fvert (c.dart ⟨1, m1⟩) 1 → x ≠ H.ρ.fvert (c.dart ⟨0, m0⟩) 2 →
      x ≠ H.ρ.fvert (c.dart ⟨0, m0⟩) 1 → ¬ G.Adj x (H.ρ.fvert (c.dart ⟨1, m1⟩) 0) := by
    intro x h0 h1 h2
    have e1 : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 0) = (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm := by
      rw [← r3b, ← r3a, H.ρ.rot_rot_rot H.cubic]
    have e2 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 0)) = H.ρ.fdart (c.dart ⟨0, m0⟩) 0 := by
      rw [e1, r3a]
    refine not_adj_of_star H (H.ρ.fdart (c.dart ⟨1, m1⟩) 0) x ?_ ?_ ?_
    · rw [H.ρ.snd_fdart]
      exact h0
    · rw [e1]
      exact h1
    · rw [e2, H.ρ.snd_fdart]
      exact h2
  have hy3 : H.ρ.fvert (c.dart ⟨1, m1⟩) 0 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) := by
    rw [← v1]
    exact hmemE 1
  -- the type vertices 5, 4, 2 (positions 2, 3, 4 of `F1`) are not on `X0` (on `F1` with 3, not adjacent to 3)
  have off5 : H.ρ.fvert (c.dart ⟨1, m1⟩) 2 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) :=
    not_mem_of_nonadj H _ _ (hEne 1 m1 (by rw [l1]; norm_num)) hEn _ _
      (fvert_tv_ne c 1 1 m1 m1 2 0 (by omega) (by omega) (by rw [hT]; decide)) hy3
      (H.ρ.fvert_mem_faceVerts_ex _ _) (H.ρ.fvert_mem_faceVerts_ex _ _)
      (nadj3 _ (fvert_tv_ne c 1 1 m1 m1 2 1 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 2 2 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 2 1 (by omega) (by omega) (by rw [hT]; decide)))
  have off4 : H.ρ.fvert (c.dart ⟨1, m1⟩) 3 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) :=
    not_mem_of_nonadj H _ _ (hEne 1 m1 (by rw [l1]; norm_num)) hEn _ _
      (fvert_tv_ne c 1 1 m1 m1 3 0 (by omega) (by omega) (by rw [hT]; decide)) hy3
      (H.ρ.fvert_mem_faceVerts_ex _ _) (H.ρ.fvert_mem_faceVerts_ex _ _)
      (nadj3 _ (fvert_tv_ne c 1 1 m1 m1 3 1 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 3 2 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 3 1 (by omega) (by omega) (by rw [hT]; decide)))
  have off2 : H.ρ.fvert (c.dart ⟨1, m1⟩) 4 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) :=
    not_mem_of_nonadj H _ _ (hEne 1 m1 (by rw [l1]; norm_num)) hEn _ _
      (fvert_tv_ne c 1 1 m1 m1 4 0 (by omega) (by omega) (by rw [hT]; decide)) hy3
      (H.ρ.fvert_mem_faceVerts_ex _ _) (H.ρ.fvert_mem_faceVerts_ex _ _)
      (nadj3 _ (fvert_tv_ne c 1 1 m1 m1 4 1 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 4 2 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 4 1 (by omega) (by omega) (by rw [hT]; decide)))
  -- the extension to `hk19`
  have hpos : ∀ a < (Tree.tdxKeyT 19 false).n,
      c.T.n ≤ [107, 0, 1, 2, 3, 6, 107, 107, 107, 107, 107, 4, 5].getD a c.T.n →
      3 ≤ [3, 0, 0, 0, 0, 0, 8, 7, 6, 5, 4, 0, 0].getD a 0 ∧ [3, 0, 0, 0, 0, 0, 8, 7, 6, 5, 4, 0, 0].getD a 0 < 9 := by
    rw [hT]; decide
  have hno : ∀ a < (Tree.tdxKeyT 19 false).n,
      c.T.n ≤ [107, 0, 1, 2, 3, 6, 107, 107, 107, 107, 107, 4, 5].getD a c.T.n → ∀ v : Fin c.T.n,
        c.φ v ≠ H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ([3, 0, 0, 0, 0, 0, 8, 7, 6, 5, 4, 0, 0].getD a 0) := by
    intro a ha hna v
    obtain ⟨h3, h9⟩ := hpos a ha hna
    obtain ⟨v, hv⟩ := v
    have hv7 : v < 7 := by omega
    have hpE : ∀ j < 3, ∀ k, H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm j = k →
        k ≠ H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ([3, 0, 0, 0, 0, 0, 8, 7, 6, 5, 4, 0, 0].getD a 0) := by
      intro j hj k hk
      rw [← hk]
      exact ne_fvert _ 9 hE9 (by omega) h9 (by omega)
    have hoff : ∀ k, k ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) →
        k ≠ H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ([3, 0, 0, 0, 0, 0, 8, 7, 6, 5, 4, 0, 0].getD a 0) :=
      fun k hk h => hk (by rw [h]; exact hmemE _)
    interval_cases v
    · exact hpE 2 (by norm_num) _ (v2.trans (fvert_tv_nat c 0 m0 2 ⟨0, hv⟩ 0 rfl (by rw [hT]; decide)))
    · exact hoff _ (by rw [← fvert_tv_nat c 0 m0 1 ⟨1, hv⟩ 1 rfl (by rw [hT]; decide)]; exact off1)
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 4 ⟨2, hv⟩ 2 rfl (by rw [hT]; decide)]; exact off2)
    · exact hpE 1 (by norm_num) _ (v1.trans (fvert_tv_nat c 1 m1 0 ⟨3, hv⟩ 3 rfl (by rw [hT]; decide)))
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 3 ⟨4, hv⟩ 4 rfl (by rw [hT]; decide)]; exact off4)
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 2 ⟨5, hv⟩ 5 rfl (by rw [hT]; decide)]; exact off5)
    · exact hpE 0 (by norm_num) _ (v0.trans (fvert_tv_nat c 1 m1 1 ⟨6, hv⟩ 6 rfl (by rw [hT]; decide)))
  have hm0 : ∀ m' < (Tree.tdxKeyT 19 false).faces.length,
      c.T.faces.length ≤ [103, 0, 1].getD m' c.T.faces.length → m' = 0 := by
    rw [hT]; decide
  refine rel_ext_false H c hc (Tree.tdxKeyT 19 false) (tdx_keyT_mem_f (by norm_num) (by norm_num))
    [107, 0, 1, 2, 3, 6, 107, 107, 107, 107, 107, 4, 5] [103, 0, 1] [0, 0, 0]
    (fun l => H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ([3, 0, 0, 0, 0, 0, 8, 7, 6, 5, 4, 0, 0].getD l 0))
    (fun _ => H.ρ.fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 4) (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1))
    (by rw [H.ρ.face_fdart, c.face_d₀]) (by rw [hT]; decide)
    (injN_face c _ _ 9 hE9 _ _ (fun a ha hna => (hpos a ha hna).2) (by rw [hT]; decide) hno)
    (rel_path_start c hn1 _ _ _ ?_ (by rw [hT]; decide)) (by rw [hT]; decide +kernel)
    (fun m' _ _ h => hEf (by
      have h' : H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 4) = f := h
      rwa [H.ρ.face_fdart] at h'))
    (fun m' hm' hn => by
      rw [hm0 m' hm' hn]
      show H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 4)) =
        faceLenOf (Tree.tdxKeyT 19 false) 0
      rw [H.ρ.face_fdart, hE9]
      decide)
    (fun m' hm' hn => by
      rw [hm0 m' hm' hn]
      refine newface_vert c _ _ 9 hE9 _ 4 _ 0 (by rw [hT]; decide) ?_
      intro i hi hold
      have hi9 : i < 9 := by
        have e : faceLenOf (Tree.tdxKeyT 19 false) 0 = 9 := by decide
        omega
      interval_cases i
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · rw [phiI_of_tv c _ _ _ 1 1 m1 (by rw [hT]; decide)]
        exact v0
      · rw [phiI_of_tv c _ _ _ 1 0 m1 (by rw [hT]; decide)]
        exact v1
      · rw [phiI_of_tv c _ _ _ 0 2 m0 (by rw [hT]; decide)]
        exact v2
      · exact absurd hold (by rw [hT]; decide))
    (by rw [hT]; decide) 0 (by decide) (by rw [hT]; decide)
    (not_mem_faceSet_len c (H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 4))
      (by rw [H.ρ.face_fdart, hE9, hT]; decide))
  -- the first path vertex of `hk19` is the vertex of `f` before the path
  rw [show pathLab (Tree.tdxKeyT 19 false) 0 = 0 from by decide, phiI_new c _ _ 0 (by rw [hT]; decide)]
  exact v3

/-- **Key 11, plain: the face before the path is not a 6-face** (`hk11 ⊂ hk05`). -/
theorem k11f_x0s (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (h11 : 11 ≤ H.ρ.faceLen f) (hT : c.T = Tree.tdxKeyT 11 false) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) ≠ 6 := by
  intro hX6
  have hl : c.T.faces.length = 2 := by rw [hT]; decide
  have hpl : c.T.path.length = 3 := by rw [hT]; decide
  have hn7 : c.T.n = 7 := by rw [hT]; decide
  have m0 : 0 < c.T.faces.length := by omega
  have m1 : 1 < c.T.faces.length := by omega
  have L0 : (c.T.faces.getD 0 []).length = 3 := by rw [hT]; decide
  have L1 : (c.T.faces.getD 1 []).length = 6 := by rw [hT]; decide
  have l0 : H.ρ.faceLen (H.ρ.face (c.dart ⟨0, m0⟩)) = 3 := by rw [L72.face_len_tv c 0 m0, L0]
  have l1 : H.ρ.faceLen (H.ρ.face (c.dart ⟨1, m1⟩)) = 6 := by rw [L72.face_len_tv c 1 m1, L1]
  -- darts of the type faces
  have hP : H.ρ.fdart (c.dart ⟨0, m0⟩) 1 = (H.ρ.fdart c.d₀ 0).symm :=
    L72.path_dart_symm c 0 m0 1 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hQ : H.ρ.fdart (c.dart ⟨1, m1⟩) 5 = (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).symm :=
    L72.tdart_symm c 1 0 m1 m0 5 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have p0 : H.ρ.fdart (c.dart ⟨0, m0⟩) (2 + 1) = H.ρ.fdart (c.dart ⟨0, m0⟩) 0 := by
    have h := H.ρ.fdart_add_faceLen (c.dart ⟨0, m0⟩) 0
    rw [l0] at h
    exact h
  have p1 : H.ρ.fdart (c.dart ⟨1, m1⟩) (5 + 1) = H.ρ.fdart (c.dart ⟨1, m1⟩) 0 := by
    have h := H.ρ.fdart_add_faceLen (c.dart ⟨1, m1⟩) 0
    rw [l1] at h
    exact h
  -- the dart of `f` before the path
  have hn1 : 1 ≤ H.ρ.faceLen f := by omega
  have hper : H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1 + 1) = c.d₀ := by
    have h := H.ρ.fdart_add_faceLen c.d₀ 0
    rw [c.face_d₀, H.ρ.fdart_zero, Nat.zero_add] at h
    rw [Nat.sub_add_cancel hn1]
    exact h
  have hD : H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm = c.d₀ := by
    rw [k10e_rot_fdart_symm H, hper]
  -- the rotations at the type vertices 0 and 3
  have r0 : H.ρ.rot c.d₀ = H.ρ.fdart (c.dart ⟨0, m0⟩) 2 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨0, m0⟩) 1
    rw [hP, SimpleGraph.Dart.symm_symm] at h
    exact h
  have r3a : H.ρ.rot (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm = H.ρ.fdart (c.dart ⟨0, m0⟩) 0 := by
    rw [k10e_rot_fdart_symm H, p0]
  have r3b : H.ρ.rot (H.ρ.fdart (c.dart ⟨0, m0⟩) 0) = H.ρ.fdart (c.dart ⟨1, m1⟩) 0 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨1, m1⟩) 5
    rw [hQ, SimpleGraph.Dart.symm_symm, p1] at h
    exact h
  have rr0 : H.ρ.rot (H.ρ.rot c.d₀) = (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    have h : H.ρ.rot (H.ρ.rot (H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm)) =
        H.ρ.rot (H.ρ.rot c.d₀) := by rw [hD]
    rw [H.ρ.rot_rot_rot H.cubic] at h
    exact h.symm
  -- the walk along `X0` from `E = 6 → 3`
  have s1 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm = (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← r3b, ← r3a, H.ρ.rot_rot_rot H.cubic]
  have s0 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm =
      (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← r0, rr0]
  have f1 : H.ρ.fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm (0 + 1) = (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm := by
    rw [H.ρ.fdart_succ _ 0, H.ρ.fdart_zero (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm, s1]
  have f2 : H.ρ.fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm (0 + 1 + 1) =
      (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    rw [H.ρ.fdart_succ _ (0 + 1), f1, s0]
  have hXE : H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) = H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm := by
    rw [← H.ρ.face_spoke c.d₀ _]
    show H.ρ.face (H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1))) = _
    rw [H.ρ.face_rot, ← f2, H.ρ.face_fdart]
  have hE6 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) = 6 := by rw [← hXE]; exact hX6
  have hEn : H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ∉ H.exc :=
    H.normal_of_faceLen_le (by rw [hE6]; norm_num)
  -- the old vertices on `X0`
  have v0 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 0 = H.ρ.fvert (c.dart ⟨1, m1⟩) 1 :=
    H.ρ.fvert_symm_zero _ 0
  have v1 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 1 = H.ρ.fvert (c.dart ⟨1, m1⟩) 0 :=
    H.ρ.fvert_symm_one _ 0
  have v2 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 2 = H.ρ.fvert (c.dart ⟨0, m0⟩) 2 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm (0 + 1)
    rw [f1] at h
    exact h.symm
  have v3 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 3 = H.ρ.fvert c.d₀ (H.ρ.faceLen f - 1) := by
    have h := H.ρ.snd_fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm (0 + 1 + 1)
    rw [f2] at h
    exact h.symm
  have hmemE : ∀ j, H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm j ∈
      H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) := fun j => H.ρ.fvert_mem_faceVerts_ex _ j
  -- `X0` is neither `F0` (length) nor `F1` (it holds the reverse of the dart `3 → 6` of `F1`)
  have hEF0 : H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ≠ H.ρ.face (c.dart ⟨0, m0⟩) := by
    intro h
    have h' := congrArg H.ρ.faceLen h
    rw [hE6, l0] at h'
    omega
  have hEF1 : H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ≠ H.ρ.face (c.dart ⟨1, m1⟩) := by
    intro h
    have h' := H.face_ne_face_symm (H.ρ.fdart (c.dart ⟨1, m1⟩) 0)
    rw [H.ρ.face_fdart] at h'
    exact h' h.symm
  have hEf : H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ≠ f := by
    intro h
    have h' := congrArg H.ρ.faceLen h
    rw [hE6] at h'
    omega
  -- the type vertex 1 is not on `X0` (the edge `1 0` lies on `F0` and `f`)
  have off1 : H.ρ.fvert (c.dart ⟨0, m0⟩) 1 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) := by
    have hy : (H.ρ.fdart (c.dart ⟨0, m0⟩) 1).snd ∈
        H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) := by
      rw [H.ρ.snd_fdart]
      have h := hmemE 2
      rw [v2] at h
      exact h
    refine not_mem_of_edge H _ hEn (H.ρ.fdart (c.dart ⟨0, m0⟩) 1) hy ?_ ?_
    · rw [H.ρ.face_fdart]
      exact hEF0
    · rw [hP, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart, c.face_d₀]
      exact hEf
  -- the type vertex 3 has the neighbours 6, 0, 1
  have nadj3 : ∀ x, x ≠ H.ρ.fvert (c.dart ⟨1, m1⟩) 1 → x ≠ H.ρ.fvert (c.dart ⟨0, m0⟩) 2 →
      x ≠ H.ρ.fvert (c.dart ⟨0, m0⟩) 1 → ¬ G.Adj x (H.ρ.fvert (c.dart ⟨1, m1⟩) 0) := by
    intro x h0 h1 h2
    have e1 : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 0) = (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm := by
      rw [← r3b, ← r3a, H.ρ.rot_rot_rot H.cubic]
    have e2 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 0)) = H.ρ.fdart (c.dart ⟨0, m0⟩) 0 := by
      rw [e1, r3a]
    refine not_adj_of_star H (H.ρ.fdart (c.dart ⟨1, m1⟩) 0) x ?_ ?_ ?_
    · rw [H.ρ.snd_fdart]
      exact h0
    · rw [e1]
      exact h1
    · rw [e2, H.ρ.snd_fdart]
      exact h2
  have hy3 : H.ρ.fvert (c.dart ⟨1, m1⟩) 0 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) := by
    rw [← v1]
    exact hmemE 1
  -- the type vertices 5, 4, 2 (positions 2, 3, 4 of `F1`) are not on `X0` (on `F1` with 3, not adjacent to 3)
  have off5 : H.ρ.fvert (c.dart ⟨1, m1⟩) 2 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) :=
    not_mem_of_nonadj H _ _ hEF1 hEn _ _
      (fvert_tv_ne c 1 1 m1 m1 2 0 (by omega) (by omega) (by rw [hT]; decide)) hy3
      (H.ρ.fvert_mem_faceVerts_ex _ _) (H.ρ.fvert_mem_faceVerts_ex _ _)
      (nadj3 _ (fvert_tv_ne c 1 1 m1 m1 2 1 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 2 2 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 2 1 (by omega) (by omega) (by rw [hT]; decide)))
  have off4 : H.ρ.fvert (c.dart ⟨1, m1⟩) 3 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) :=
    not_mem_of_nonadj H _ _ hEF1 hEn _ _
      (fvert_tv_ne c 1 1 m1 m1 3 0 (by omega) (by omega) (by rw [hT]; decide)) hy3
      (H.ρ.fvert_mem_faceVerts_ex _ _) (H.ρ.fvert_mem_faceVerts_ex _ _)
      (nadj3 _ (fvert_tv_ne c 1 1 m1 m1 3 1 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 3 2 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 3 1 (by omega) (by omega) (by rw [hT]; decide)))
  have off2 : H.ρ.fvert (c.dart ⟨1, m1⟩) 4 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) :=
    not_mem_of_nonadj H _ _ hEF1 hEn _ _
      (fvert_tv_ne c 1 1 m1 m1 4 0 (by omega) (by omega) (by rw [hT]; decide)) hy3
      (H.ρ.fvert_mem_faceVerts_ex _ _) (H.ρ.fvert_mem_faceVerts_ex _ _)
      (nadj3 _ (fvert_tv_ne c 1 1 m1 m1 4 1 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 4 2 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 4 1 (by omega) (by omega) (by rw [hT]; decide)))
  -- the extension to `hk05`
  have hpos : ∀ a < (Tree.tdxKeyT 5 false).n,
      c.T.n ≤ [107, 0, 1, 2, 3, 6, 107, 107, 4, 5].getD a c.T.n →
      3 ≤ [3, 0, 0, 0, 0, 0, 5, 4, 0, 0].getD a 0 ∧ [3, 0, 0, 0, 0, 0, 5, 4, 0, 0].getD a 0 < 6 := by
    rw [hT]; decide
  have hno : ∀ a < (Tree.tdxKeyT 5 false).n,
      c.T.n ≤ [107, 0, 1, 2, 3, 6, 107, 107, 4, 5].getD a c.T.n → ∀ v : Fin c.T.n,
        c.φ v ≠ H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ([3, 0, 0, 0, 0, 0, 5, 4, 0, 0].getD a 0) := by
    intro a ha hna v
    obtain ⟨h3, h6⟩ := hpos a ha hna
    obtain ⟨v, hv⟩ := v
    have hv7 : v < 7 := by omega
    have hpE : ∀ j < 3, ∀ k, H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm j = k →
        k ≠ H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ([3, 0, 0, 0, 0, 0, 5, 4, 0, 0].getD a 0) := by
      intro j hj k hk
      rw [← hk]
      exact ne_fvert _ 6 hE6 (by omega) h6 (by omega)
    have hoff : ∀ k, k ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm) →
        k ≠ H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ([3, 0, 0, 0, 0, 0, 5, 4, 0, 0].getD a 0) :=
      fun k hk h => hk (by rw [h]; exact hmemE _)
    interval_cases v
    · exact hpE 2 (by norm_num) _ (v2.trans (fvert_tv_nat c 0 m0 2 ⟨0, hv⟩ 0 rfl (by rw [hT]; decide)))
    · exact hoff _ (by rw [← fvert_tv_nat c 0 m0 1 ⟨1, hv⟩ 1 rfl (by rw [hT]; decide)]; exact off1)
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 4 ⟨2, hv⟩ 2 rfl (by rw [hT]; decide)]; exact off2)
    · exact hpE 1 (by norm_num) _ (v1.trans (fvert_tv_nat c 1 m1 0 ⟨3, hv⟩ 3 rfl (by rw [hT]; decide)))
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 3 ⟨4, hv⟩ 4 rfl (by rw [hT]; decide)]; exact off4)
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 2 ⟨5, hv⟩ 5 rfl (by rw [hT]; decide)]; exact off5)
    · exact hpE 0 (by norm_num) _ (v0.trans (fvert_tv_nat c 1 m1 1 ⟨6, hv⟩ 6 rfl (by rw [hT]; decide)))
  have hm0 : ∀ m' < (Tree.tdxKeyT 5 false).faces.length,
      c.T.faces.length ≤ [103, 0, 1].getD m' c.T.faces.length → m' = 0 := by
    rw [hT]; decide
  -- the new face is not a face of `c`
  have hnewF : H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 4) ∉ c.faceSet := by
    rw [H.ρ.face_fdart]
    intro hm
    obtain ⟨⟨m, hm'⟩, he⟩ := (Cluster.mem_faceSet_iff c _).1 hm
    have hm2 : m < 2 := by omega
    interval_cases m
    · exact hEF0 he.symm
    · exact hEF1 he.symm
  refine rel_ext_false H c hc (Tree.tdxKeyT 5 false) (tdx_keyT_mem_f (by norm_num) (by norm_num))
    [107, 0, 1, 2, 3, 6, 107, 107, 4, 5] [103, 0, 1] [0, 0, 0]
    (fun l => H.ρ.fvert (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm ([3, 0, 0, 0, 0, 0, 5, 4, 0, 0].getD l 0))
    (fun _ => H.ρ.fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 4) (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1))
    (by rw [H.ρ.face_fdart, c.face_d₀]) (by rw [hT]; decide)
    (injN_face c _ _ 6 hE6 _ _ (fun a ha hna => (hpos a ha hna).2) (by rw [hT]; decide) hno)
    (rel_path_start c hn1 _ _ _ ?_ (by rw [hT]; decide)) (by rw [hT]; decide +kernel)
    (fun m' _ _ h => hEf (by
      have h' : H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 4) = f := h
      rwa [H.ρ.face_fdart] at h'))
    (fun m' hm' hn => by
      rw [hm0 m' hm' hn]
      show H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm 4)) =
        faceLenOf (Tree.tdxKeyT 5 false) 0
      rw [H.ρ.face_fdart, hE6]
      decide)
    (fun m' hm' hn => by
      rw [hm0 m' hm' hn]
      refine newface_vert c _ _ 6 hE6 _ 4 _ 0 (by rw [hT]; decide) ?_
      intro i hi hold
      have hi6 : i < 6 := by
        have e : faceLenOf (Tree.tdxKeyT 5 false) 0 = 6 := by decide
        omega
      interval_cases i
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · rw [phiI_of_tv c _ _ _ 1 1 m1 (by rw [hT]; decide)]
        exact v0
      · rw [phiI_of_tv c _ _ _ 1 0 m1 (by rw [hT]; decide)]
        exact v1
      · rw [phiI_of_tv c _ _ _ 0 2 m0 (by rw [hT]; decide)]
        exact v2
      · exact absurd hold (by rw [hT]; decide))
    (by rw [hT]; decide) 0 (by decide) (by rw [hT]; decide) hnewF
  -- the first path vertex of `hk05` is the vertex of `f` before the path
  rw [show pathLab (Tree.tdxKeyT 5 false) 0 = 0 from by decide, phiI_new c _ _ 0 (by rw [hT]; decide)]
  exact v3

end Erdos64.Planar.Top.R10F.Max9

end

#print axioms Erdos64.Planar.Top.R10F.Max9.k11f_x0
#print axioms Erdos64.Planar.Top.R10F.Max9.k11f_x0s
