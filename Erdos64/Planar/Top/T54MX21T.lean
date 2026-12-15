/-
Erdős Problem 64 for cubic planar graphs: key 21, no 9-face after the path (mirror), by the extension
`hk21.mirror ⊂ hk28.mirror` (agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MExt
public import Erdos64.Planar.Top.T54MK10E
public import Erdos64.Planar.Top.T54MK16

/-!
# Key 21: the face `Xk` after the path is not a 9-face (mirror)

Labels of `hk21.mirror`: `F0 = [0,1,3]`, `F1 = [1,2,4,5,3]`, `F2 = [4,6,5]`, path `2,1,0`. The face `Xk` after the
path runs `q → 0 → 3 → 5 → 6` (the dart of `f` after the path, reversed, then `(F0 2)⁻¹, (F1 3)⁻¹, (F2 1)⁻¹`). If
`|Xk| = 9`, then the cluster plus `Xk` is a cluster of type `hk28.mirror` (`Xk` is its 9-row, `q` its last path
vertex), against `c ∈ Π_f` (`rel_ext_false`). The vertices `1, 2, 4` are not on `Xk` (`not_mem_of_edge` at the edge
`1 0`, `not_mem_of_nonadj` with the vertex 3, whose neighbours are `0, 1, 5`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Key 21, mirror: the face after the path is not a 9-face.** -/
theorem k21t_xk (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (h11 : 11 ≤ H.ρ.faceLen f) (hT : c.T = Tree.tdxKeyT 21 true) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 9 := by
  have hpl : c.T.path.length = 3 := by rw [hT]; decide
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
  have hP : H.ρ.fdart (c.dart ⟨0, m0⟩) 0 = (H.ρ.fdart c.d₀ 1).symm :=
    L72.path_dart_symm c 0 m0 0 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hQ : H.ρ.fdart (c.dart ⟨1, m1⟩) 4 = (H.ρ.fdart (c.dart ⟨0, m0⟩) 1).symm :=
    L72.tdart_symm c 1 0 m1 m0 4 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hR : H.ρ.fdart (c.dart ⟨2, m2⟩) 2 = (H.ρ.fdart (c.dart ⟨1, m1⟩) 2).symm :=
    L72.tdart_symm c 2 1 m2 m1 2 2 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have p0 : H.ρ.fdart (c.dart ⟨0, m0⟩) (2 + 1) = H.ρ.fdart (c.dart ⟨0, m0⟩) 0 := by
    have h := H.ρ.fdart_add_faceLen (c.dart ⟨0, m0⟩) 0
    rw [l0] at h
    exact h
  -- the rotations at the type vertices 0, 3, 5
  have ra : H.ρ.rot (H.ρ.fdart (c.dart ⟨0, m0⟩) 0) = H.ρ.fdart c.d₀ 2 := by
    have h := k10e_rot_fdart_symm H c.d₀ 1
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
  have re : H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 2) = H.ρ.fdart (c.dart ⟨1, m1⟩) 3 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨1, m1⟩) 2
    rw [← hR] at h
    exact h
  have rf : H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm = H.ρ.fdart (c.dart ⟨2, m2⟩) 2 :=
    k10e_rot_fdart_symm H _ 1
  -- the walk along `Xk` from `E = q → 0`
  have s0 : H.ρ.facePerm (H.ρ.fdart c.d₀ 2).symm = (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← ra, ← rb, H.ρ.rot_rot_rot H.cubic]
  have s1 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm = (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← rc, ← rd, H.ρ.rot_rot_rot H.cubic]
  have s2 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).symm = (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← re, ← rf, H.ρ.rot_rot_rot H.cubic]
  have f1 : H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1) = (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm := by
    rw [H.ρ.fdart_succ _ 0, H.ρ.fdart_zero (H.ρ.fdart c.d₀ 2).symm, s0]
  have f2 : H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1 + 1) = (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).symm := by
    rw [H.ρ.fdart_succ _ (0 + 1), f1, s1]
  have f3 : H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1 + 1 + 1) = (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm := by
    rw [H.ρ.fdart_succ _ (0 + 1 + 1), f2, s2]
  have hXE : H.ρ.nbr c.d₀ (3 - 1) = H.ρ.face (H.ρ.fdart c.d₀ 2).symm := by
    rw [← H.ρ.face_spoke c.d₀ _]
    show H.ρ.face (H.ρ.rot (H.ρ.fdart c.d₀ 2)) = _
    rw [H.ρ.face_rot]
  have hE9 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) = 9 := by rw [← hXE]; exact hX9
  have hEn : H.ρ.face (H.ρ.fdart c.d₀ 2).symm ∉ H.exc := H.normal_of_faceLen_le (by rw [hE9]; norm_num)
  -- the old vertices on `Xk`
  have v0 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 0 = H.ρ.fvert c.d₀ 3 := H.ρ.fvert_symm_zero _ 2
  have v1 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 1 = H.ρ.fvert (c.dart ⟨0, m0⟩) 0 := by
    rw [H.ρ.fvert_symm_one]
    show H.ρ.fvert c.d₀ 2 = (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).fst
    rw [hP]
    exact (H.ρ.snd_fdart c.d₀ 1).symm
  have v2 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 2 = H.ρ.fvert (c.dart ⟨0, m0⟩) 2 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1)
    rw [f1] at h
    exact h.symm
  have v3 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 3 = H.ρ.fvert (c.dart ⟨1, m1⟩) 3 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1 + 1)
    rw [f2] at h
    exact h.symm
  have v4 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 4 = H.ρ.fvert (c.dart ⟨2, m2⟩) 1 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1 + 1 + 1)
    rw [f3] at h
    exact h.symm
  have hmemE : ∀ j, H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm j ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) :=
    fun j => H.ρ.fvert_mem_faceVerts_ex _ j
  have hEne : ∀ m (hm : m < c.T.faces.length), H.ρ.faceLen (H.ρ.face (c.dart ⟨m, hm⟩)) ≠ 9 →
      H.ρ.face (H.ρ.fdart c.d₀ 2).symm ≠ H.ρ.face (c.dart ⟨m, hm⟩) := by
    intro m hm h9 h
    rw [← h, hE9] at h9
    exact h9 rfl
  have hEf : H.ρ.face (H.ρ.fdart c.d₀ 2).symm ≠ f := by
    intro h
    have h' := congrArg H.ρ.faceLen h
    rw [hE9] at h'
    omega
  -- the type vertex 1 is not on `Xk` (the edge `0 1` lies on `F0` and `f`)
  have off1 : H.ρ.fvert (c.dart ⟨0, m0⟩) 1 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) := by
    have h : (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).snd ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) :=
      not_mem_of_edge H _ hEn (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).symm
        (by show H.ρ.fvert (c.dart ⟨0, m0⟩) 0 ∈ _; rw [← v1]; exact hmemE 1)
        (by rw [hP, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart, c.face_d₀]; exact hEf)
        (by rw [SimpleGraph.Dart.symm_symm, H.ρ.face_fdart]; exact hEne 0 m0 (by rw [l0]; norm_num))
    rw [H.ρ.snd_fdart] at h
    exact h
  -- the type vertex 3 has the neighbours 1, 0, 5
  have nadj3 : ∀ x, x ≠ H.ρ.fvert (c.dart ⟨1, m1⟩) 5 → x ≠ H.ρ.fvert (c.dart ⟨0, m0⟩) 3 →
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
  have hy3 : H.ρ.fvert (c.dart ⟨1, m1⟩) 4 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) := by
    have e : H.ρ.fvert (c.dart ⟨1, m1⟩) 4 = H.ρ.fvert (c.dart ⟨0, m0⟩) 2 := by
      show (H.ρ.fdart (c.dart ⟨1, m1⟩) 4).fst = _
      rw [hQ]
      exact H.ρ.snd_fdart _ 1
    rw [e, ← v2]
    exact hmemE 2
  -- the type vertices 2 and 4 are not on `Xk` (both lie on `F1` with 3, and are not adjacent to 3)
  have off2 : H.ρ.fvert (c.dart ⟨1, m1⟩) 1 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) :=
    not_mem_of_nonadj H _ _ (hEne 1 m1 (by rw [l1]; norm_num)) hEn _ _
      (fvert_tv_ne c 1 1 m1 m1 1 4 (by omega) (by omega) (by rw [hT]; decide)) hy3
      (H.ρ.fvert_mem_faceVerts_ex _ _) (H.ρ.fvert_mem_faceVerts_ex _ _)
      (nadj3 _ (fvert_tv_ne c 1 1 m1 m1 1 5 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 1 3 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 1 m1 m1 1 3 (by omega) (by omega) (by rw [hT]; decide)))
  have off4 : H.ρ.fvert (c.dart ⟨1, m1⟩) 2 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) :=
    not_mem_of_nonadj H _ _ (hEne 1 m1 (by rw [l1]; norm_num)) hEn _ _
      (fvert_tv_ne c 1 1 m1 m1 2 4 (by omega) (by omega) (by rw [hT]; decide)) hy3
      (H.ρ.fvert_mem_faceVerts_ex _ _) (H.ρ.fvert_mem_faceVerts_ex _ _)
      (nadj3 _ (fvert_tv_ne c 1 1 m1 m1 2 5 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 2 3 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 1 m1 m1 2 3 (by omega) (by omega) (by rw [hT]; decide)))
  -- the extension to `hk28.mirror`
  have hpos : ∀ a < (Tree.tdxKeyT 28 true).n, c.T.n ≤ [107, 0, 1, 2, 3, 5, 6, 107, 107, 107, 107, 4].getD a c.T.n →
      ([0, 0, 0, 0, 0, 0, 0, 5, 6, 7, 8, 0].getD a 0 = 0 ∨ 5 ≤ [0, 0, 0, 0, 0, 0, 0, 5, 6, 7, 8, 0].getD a 0) ∧
        [0, 0, 0, 0, 0, 0, 0, 5, 6, 7, 8, 0].getD a 0 < 9 := by
    rw [hT]; decide
  have hno : ∀ a < (Tree.tdxKeyT 28 true).n,
      c.T.n ≤ [107, 0, 1, 2, 3, 5, 6, 107, 107, 107, 107, 4].getD a c.T.n → ∀ v : Fin c.T.n,
        c.φ v ≠ H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm ([0, 0, 0, 0, 0, 0, 0, 5, 6, 7, 8, 0].getD a 0) := by
    intro a ha hna v
    obtain ⟨h05, h9⟩ := hpos a ha hna
    obtain ⟨v, hv⟩ := v
    have hv7 : v < 7 := by omega
    have hpE : ∀ j, 1 ≤ j → j < 5 → ∀ k, H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm j = k →
        k ≠ H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm ([0, 0, 0, 0, 0, 0, 0, 5, 6, 7, 8, 0].getD a 0) := by
      intro j hj1 hj5 k hk
      rw [← hk]
      exact ne_fvert _ 9 hE9 (by omega) h9 (by omega)
    have hoff : ∀ k, k ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) →
        k ≠ H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm ([0, 0, 0, 0, 0, 0, 0, 5, 6, 7, 8, 0].getD a 0) :=
      fun k hk h => hk (by rw [h]; exact hmemE _)
    interval_cases v
    · exact hpE 1 le_rfl (by norm_num) _ (v1.trans (fvert_tv_nat c 0 m0 0 ⟨0, hv⟩ 0 rfl (by rw [hT]; decide)))
    · exact hoff _ (by rw [← fvert_tv_nat c 0 m0 1 ⟨1, hv⟩ 1 rfl (by rw [hT]; decide)]; exact off1)
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 1 ⟨2, hv⟩ 2 rfl (by rw [hT]; decide)]; exact off2)
    · exact hpE 2 (by norm_num) (by norm_num) _
        (v2.trans (fvert_tv_nat c 0 m0 2 ⟨3, hv⟩ 3 rfl (by rw [hT]; decide)))
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 2 ⟨4, hv⟩ 4 rfl (by rw [hT]; decide)]; exact off4)
    · exact hpE 3 (by norm_num) (by norm_num) _
        (v3.trans (fvert_tv_nat c 1 m1 3 ⟨5, hv⟩ 5 rfl (by rw [hT]; decide)))
    · exact hpE 4 (by norm_num) (by norm_num) _
        (v4.trans (fvert_tv_nat c 2 m2 1 ⟨6, hv⟩ 6 rfl (by rw [hT]; decide)))
  have hm0 : ∀ m' < (Tree.tdxKeyT 28 true).faces.length,
      c.T.faces.length ≤ [103, 0, 1, 2].getD m' c.T.faces.length → m' = 0 := by
    rw [hT]; decide
  refine rel_ext_false H c hc (Tree.tdxKeyT 28 true) (tdx_keyT_mem_t (by norm_num) (by norm_num))
    [107, 0, 1, 2, 3, 5, 6, 107, 107, 107, 107, 4] [103, 0, 1, 2] [0, 0, 0, 0]
    (fun l => H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm ([0, 0, 0, 0, 0, 0, 0, 5, 6, 7, 8, 0].getD l 0))
    (fun _ => H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 0) c.d₀ c.face_d₀ (by rw [hT]; decide)
    (injN_face c _ _ 9 hE9 _ _ (fun a ha hna => (hpos a ha hna).2) (by rw [hT]; decide) hno)
    (rel_path_end c _ _ _ ?_ (by rw [hT]; decide) (by rw [hT]; decide)) (by rw [hT]; decide +kernel)
    (fun m' _ _ h => hEf (by
      have h' : H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 0) = f := h
      rwa [H.ρ.face_fdart] at h'))
    (fun m' hm' hn => by
      rw [hm0 m' hm' hn]
      show H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 0)) = faceLenOf (Tree.tdxKeyT 28 true) 0
      rw [H.ρ.face_fdart, hE9]
      decide)
    (fun m' hm' hn => by
      rw [hm0 m' hm' hn]
      refine newface_vert c _ _ 9 hE9 _ 0 _ 0 (by rw [hT]; decide) ?_
      intro i hi hold
      have hi9 : i < 9 := by
        have e : faceLenOf (Tree.tdxKeyT 28 true) 0 = 9 := by decide
        omega
      interval_cases i
      · exact absurd hold (by rw [hT]; decide)
      · rw [phiI_of_tv c _ _ _ 0 0 m0 (by rw [hT]; decide)]
        exact v1
      · rw [phiI_of_tv c _ _ _ 0 2 m0 (by rw [hT]; decide)]
        exact v2
      · rw [phiI_of_tv c _ _ _ 1 3 m1 (by rw [hT]; decide)]
        exact v3
      · rw [phiI_of_tv c _ _ _ 2 1 m2 (by rw [hT]; decide)]
        exact v4
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide))
    (by rw [hT]; decide) 0 (by decide) (by rw [hT]; decide)
    (not_mem_faceSet_len c (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 0))
      (by rw [H.ρ.face_fdart, hE9, hT]; decide))
  -- the last path vertex of `hk28.mirror` is the vertex of `f` after the path
  rw [hpl, show pathLab (Tree.tdxKeyT 28 true) 3 = 0 from by decide, phiI_new c _ _ 0 (by rw [hT]; decide)]
  exact v0

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.k21t_xk
