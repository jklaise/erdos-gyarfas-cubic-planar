/-
Erdős Problem 64 for cubic planar graphs: key 21, no 9-face before the path (plain), by the extension `hk21 ⊂ hk28`
(agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MExt
public import Erdos64.Planar.Top.T54MK10E
public import Erdos64.Planar.Top.T54MK16

/-!
# Key 21: the face `X0` before the path is not a 9-face (plain)

Labels of `hk21`: `F0 = [3,1,0]`, `F1 = [3,5,4,2,1]`, `F2 = [5,6,4]`, path `0,1,2`. The face `X0` before the path
runs `6 → 5 → 3 → 0 → p` (the darts `(F2 0)⁻¹, (F1 0)⁻¹, (F0 2)⁻¹` and the dart of `f` before the path, reversed).
If `|X0| = 9`, then `X0` plus the cluster is a cluster of type `hk28` (`X0` is its 9-row, `p` its first path vertex
and `X0` has 4 more new vertices), whose face set is `F(c) ∪ {X0}`: this contradicts `c ∈ Π_f` (`rel_ext_false`).
The new vertices are not vertices of `c`: the old vertices on `X0` sit at other positions, and `1, 2, 4` are not on
`X0` (`not_mem_of_edge` at the edge `1 0`, `not_mem_of_nonadj` with the vertex 3, whose neighbours are `0, 1, 5`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Key 21, plain: the face before the path is not a 9-face.** -/
theorem k21f_x0 (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (h11 : 11 ≤ H.ρ.faceLen f) (hT : c.T = Tree.tdxKeyT 21 false) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) ≠ 9 := by
  intro hX9
  have hl : c.T.faces.length = 3 := by rw [hT]; decide
  have hpl : c.T.path.length = 3 := by rw [hT]; decide
  have hn7 : c.T.n = 7 := by rw [hT]; decide
  have m0 : 0 < c.T.faces.length := by omega
  have m1 : 1 < c.T.faces.length := by omega
  have m2 : 2 < c.T.faces.length := by omega
  have L0 : (c.T.faces.getD 0 []).length = 3 := by rw [hT]; decide
  have L1 : (c.T.faces.getD 1 []).length = 5 := by rw [hT]; decide
  have L2 : (c.T.faces.getD 2 []).length = 3 := by rw [hT]; decide
  have l0 : H.ρ.faceLen (H.ρ.face (c.dart ⟨0, m0⟩)) = 3 := by rw [L72.face_len_tv c 0 m0, L0]
  have l1 : H.ρ.faceLen (H.ρ.face (c.dart ⟨1, m1⟩)) = 5 := by rw [L72.face_len_tv c 1 m1, L1]
  have l2 : H.ρ.faceLen (H.ρ.face (c.dart ⟨2, m2⟩)) = 3 := by rw [L72.face_len_tv c 2 m2, L2]
  -- darts of the type faces
  have hP : H.ρ.fdart (c.dart ⟨0, m0⟩) 1 = (H.ρ.fdart c.d₀ 0).symm :=
    L72.path_dart_symm c 0 m0 1 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hQ : H.ρ.fdart (c.dart ⟨1, m1⟩) 4 = (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).symm :=
    L72.tdart_symm c 1 0 m1 m0 4 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hR : H.ρ.fdart (c.dart ⟨2, m2⟩) 2 = (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm :=
    L72.tdart_symm c 2 1 m2 m1 2 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have p0 : H.ρ.fdart (c.dart ⟨0, m0⟩) (2 + 1) = H.ρ.fdart (c.dart ⟨0, m0⟩) 0 := by
    have h := H.ρ.fdart_add_faceLen (c.dart ⟨0, m0⟩) 0
    rw [l0] at h
    exact h
  have p1 : H.ρ.fdart (c.dart ⟨1, m1⟩) (4 + 1) = H.ρ.fdart (c.dart ⟨1, m1⟩) 0 := by
    have h := H.ρ.fdart_add_faceLen (c.dart ⟨1, m1⟩) 0
    rw [l1] at h
    exact h
  have p2 : H.ρ.fdart (c.dart ⟨2, m2⟩) (2 + 1) = H.ρ.fdart (c.dart ⟨2, m2⟩) 0 := by
    have h := H.ρ.fdart_add_faceLen (c.dart ⟨2, m2⟩) 0
    rw [l2] at h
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
  -- the rotations at the type vertices 0, 3, 5
  have r0 : H.ρ.rot c.d₀ = H.ρ.fdart (c.dart ⟨0, m0⟩) 2 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨0, m0⟩) 1
    rw [hP, SimpleGraph.Dart.symm_symm] at h
    exact h
  have r3a : H.ρ.rot (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm = H.ρ.fdart (c.dart ⟨0, m0⟩) 0 := by
    rw [k10e_rot_fdart_symm H, p0]
  have r3b : H.ρ.rot (H.ρ.fdart (c.dart ⟨0, m0⟩) 0) = H.ρ.fdart (c.dart ⟨1, m1⟩) 0 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨1, m1⟩) 4
    rw [hQ, SimpleGraph.Dart.symm_symm, p1] at h
    exact h
  have r5a : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm = H.ρ.fdart (c.dart ⟨1, m1⟩) 1 :=
    k10e_rot_fdart_symm H _ 0
  have r5b : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 1) = H.ρ.fdart (c.dart ⟨2, m2⟩) 0 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨2, m2⟩) 2
    rw [hR, SimpleGraph.Dart.symm_symm, p2] at h
    exact h
  -- the walk along `X0` from `E = 6 → 5`
  have s2 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm = (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← r5b, ← r5a, H.ρ.rot_rot_rot H.cubic]
  have s1 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm = (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← r3b, ← r3a, H.ρ.rot_rot_rot H.cubic]
  have s0 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm =
      (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← r0]
    have h : H.ρ.rot (H.ρ.rot (H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm)) =
        H.ρ.rot (H.ρ.rot c.d₀) := by rw [hD]
    rw [H.ρ.rot_rot_rot H.cubic] at h
    exact h.symm
  have f1 : H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm (0 + 1) = (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm := by
    rw [H.ρ.fdart_succ _ 0, H.ρ.fdart_zero (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm, s2]
  have f2 : H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm (0 + 1 + 1) =
      (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm := by
    rw [H.ρ.fdart_succ _ (0 + 1), f1, s1]
  have f3 : H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm (0 + 1 + 1 + 1) =
      (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    rw [H.ρ.fdart_succ _ (0 + 1 + 1), f2, s0]
  have hXE : H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) = H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm := by
    rw [← H.ρ.face_spoke c.d₀ _]
    show H.ρ.face (H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1))) = _
    rw [H.ρ.face_rot, ← f3, H.ρ.face_fdart]
  have hE9 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) = 9 := by rw [← hXE]; exact hX9
  have hEn : H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm ∉ H.exc :=
    H.normal_of_faceLen_le (by rw [hE9]; norm_num)
  -- the old vertices on `X0`
  have v0 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 0 = H.ρ.fvert (c.dart ⟨2, m2⟩) 1 :=
    H.ρ.fvert_symm_zero _ 0
  have v1 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 1 = H.ρ.fvert (c.dart ⟨2, m2⟩) 0 :=
    H.ρ.fvert_symm_one _ 0
  have v2 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 2 = H.ρ.fvert (c.dart ⟨1, m1⟩) 0 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm (0 + 1)
    rw [f1] at h
    exact h.symm
  have v3 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 3 = H.ρ.fvert (c.dart ⟨0, m0⟩) 2 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm (0 + 1 + 1)
    rw [f2] at h
    exact h.symm
  have v4 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 4 = H.ρ.fvert c.d₀ (H.ρ.faceLen f - 1) := by
    have h := H.ρ.snd_fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm (0 + 1 + 1 + 1)
    rw [f3] at h
    exact h.symm
  have hmemE : ∀ j, H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm j ∈
      H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) := fun j => H.ρ.fvert_mem_faceVerts_ex _ j
  have hEne : ∀ m (hm : m < c.T.faces.length), H.ρ.faceLen (H.ρ.face (c.dart ⟨m, hm⟩)) ≠ 9 →
      H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm ≠ H.ρ.face (c.dart ⟨m, hm⟩) := by
    intro m hm h9 h
    rw [← h, hE9] at h9
    exact h9 rfl
  have hEf : H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm ≠ f := by
    intro h
    have h' := congrArg H.ρ.faceLen h
    rw [hE9] at h'
    omega
  -- the type vertex 1 is not on `X0` (the edge `1 0` lies on `F0` and `f`)
  have off1 : H.ρ.fvert (c.dart ⟨0, m0⟩) 1 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) := by
    have hy : (H.ρ.fdart (c.dart ⟨0, m0⟩) 1).snd ∈
        H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) := by
      rw [H.ρ.snd_fdart]
      have h := hmemE 3
      rw [v3] at h
      exact h
    refine not_mem_of_edge H _ hEn (H.ρ.fdart (c.dart ⟨0, m0⟩) 1) hy ?_ ?_
    · rw [H.ρ.face_fdart]
      exact hEne 0 m0 (by rw [l0]; norm_num)
    · rw [hP, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart, c.face_d₀]
      exact hEf
  -- the type vertex 3 has the neighbours 5, 0, 1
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
  have hy3 : H.ρ.fvert (c.dart ⟨1, m1⟩) 0 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) := by
    rw [← v2]
    exact hmemE 2
  -- the type vertices 2 and 4 are not on `X0` (both lie on `F1` with 3, and are not adjacent to 3)
  have off2 : H.ρ.fvert (c.dart ⟨1, m1⟩) 3 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) :=
    not_mem_of_nonadj H _ _ (hEne 1 m1 (by rw [l1]; norm_num)) hEn _ _
      (fvert_tv_ne c 1 1 m1 m1 3 0 (by omega) (by omega) (by rw [hT]; decide)) hy3
      (H.ρ.fvert_mem_faceVerts_ex _ _) (H.ρ.fvert_mem_faceVerts_ex _ _)
      (nadj3 _ (fvert_tv_ne c 1 1 m1 m1 3 1 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 3 2 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 3 1 (by omega) (by omega) (by rw [hT]; decide)))
  have off4 : H.ρ.fvert (c.dart ⟨1, m1⟩) 2 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) :=
    not_mem_of_nonadj H _ _ (hEne 1 m1 (by rw [l1]; norm_num)) hEn _ _
      (fvert_tv_ne c 1 1 m1 m1 2 0 (by omega) (by omega) (by rw [hT]; decide)) hy3
      (H.ρ.fvert_mem_faceVerts_ex _ _) (H.ρ.fvert_mem_faceVerts_ex _ _)
      (nadj3 _ (fvert_tv_ne c 1 1 m1 m1 2 1 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 2 2 (by omega) (by omega) (by rw [hT]; decide))
        (fvert_tv_ne c 1 0 m1 m0 2 1 (by omega) (by omega) (by rw [hT]; decide)))
  -- the extension to `hk28`
  have hpos : ∀ a < (Tree.tdxKeyT 28 false).n, c.T.n ≤ [107, 0, 1, 2, 3, 5, 6, 107, 107, 107, 107, 4].getD a c.T.n →
      4 ≤ [4, 0, 0, 0, 0, 0, 0, 8, 7, 6, 5, 0].getD a 0 ∧ [4, 0, 0, 0, 0, 0, 0, 8, 7, 6, 5, 0].getD a 0 < 9 := by
    rw [hT]; decide
  have hno : ∀ a < (Tree.tdxKeyT 28 false).n,
      c.T.n ≤ [107, 0, 1, 2, 3, 5, 6, 107, 107, 107, 107, 4].getD a c.T.n → ∀ v : Fin c.T.n,
        c.φ v ≠ H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm ([4, 0, 0, 0, 0, 0, 0, 8, 7, 6, 5, 0].getD a 0) := by
    intro a ha hna v
    obtain ⟨h4, h9⟩ := hpos a ha hna
    obtain ⟨v, hv⟩ := v
    have hv7 : v < 7 := by omega
    have hpE : ∀ j < 4, ∀ k, H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm j = k →
        k ≠ H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm ([4, 0, 0, 0, 0, 0, 0, 8, 7, 6, 5, 0].getD a 0) := by
      intro j hj k hk
      rw [← hk]
      exact ne_fvert _ 9 hE9 (by omega) h9 (by omega)
    have hoff : ∀ k, k ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) →
        k ≠ H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm ([4, 0, 0, 0, 0, 0, 0, 8, 7, 6, 5, 0].getD a 0) :=
      fun k hk h => hk (by rw [h]; exact hmemE _)
    interval_cases v
    · exact hpE 3 (by norm_num) _ (v3.trans (fvert_tv_nat c 0 m0 2 ⟨0, hv⟩ 0 rfl (by rw [hT]; decide)))
    · exact hoff _ (by rw [← fvert_tv_nat c 0 m0 1 ⟨1, hv⟩ 1 rfl (by rw [hT]; decide)]; exact off1)
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 3 ⟨2, hv⟩ 2 rfl (by rw [hT]; decide)]; exact off2)
    · exact hpE 2 (by norm_num) _ (v2.trans (fvert_tv_nat c 1 m1 0 ⟨3, hv⟩ 3 rfl (by rw [hT]; decide)))
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 2 ⟨4, hv⟩ 4 rfl (by rw [hT]; decide)]; exact off4)
    · exact hpE 1 (by norm_num) _ (v1.trans (fvert_tv_nat c 2 m2 0 ⟨5, hv⟩ 5 rfl (by rw [hT]; decide)))
    · exact hpE 0 (by norm_num) _ (v0.trans (fvert_tv_nat c 2 m2 1 ⟨6, hv⟩ 6 rfl (by rw [hT]; decide)))
  have hm0 : ∀ m' < (Tree.tdxKeyT 28 false).faces.length,
      c.T.faces.length ≤ [103, 0, 1, 2].getD m' c.T.faces.length → m' = 0 := by
    rw [hT]; decide
  refine rel_ext_false H c hc (Tree.tdxKeyT 28 false) (tdx_keyT_mem_f (by norm_num) (by norm_num))
    [107, 0, 1, 2, 3, 5, 6, 107, 107, 107, 107, 4] [103, 0, 1, 2] [0, 0, 0, 0]
    (fun l => H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm ([4, 0, 0, 0, 0, 0, 0, 8, 7, 6, 5, 0].getD l 0))
    (fun _ => H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 5) (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1))
    (by rw [H.ρ.face_fdart, c.face_d₀]) (by rw [hT]; decide)
    (injN_face c _ _ 9 hE9 _ _ (fun a ha hna => (hpos a ha hna).2) (by rw [hT]; decide) hno)
    (rel_path_start c hn1 _ _ _ ?_ (by rw [hT]; decide)) (by rw [hT]; decide +kernel)
    (fun m' _ _ h => hEf (by
      have h' : H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 5) = f := h
      rwa [H.ρ.face_fdart] at h'))
    (fun m' hm' hn => by
      rw [hm0 m' hm' hn]
      show H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 5)) =
        faceLenOf (Tree.tdxKeyT 28 false) 0
      rw [H.ρ.face_fdart, hE9]
      decide)
    (fun m' hm' hn => by
      rw [hm0 m' hm' hn]
      refine newface_vert c _ _ 9 hE9 _ 5 _ 0 (by rw [hT]; decide) ?_
      intro i hi hold
      have hi9 : i < 9 := by
        have e : faceLenOf (Tree.tdxKeyT 28 false) 0 = 9 := by decide
        omega
      interval_cases i
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · rw [phiI_of_tv c _ _ _ 2 1 m2 (by rw [hT]; decide)]
        exact v0
      · rw [phiI_of_tv c _ _ _ 2 0 m2 (by rw [hT]; decide)]
        exact v1
      · rw [phiI_of_tv c _ _ _ 1 0 m1 (by rw [hT]; decide)]
        exact v2
      · rw [phiI_of_tv c _ _ _ 0 2 m0 (by rw [hT]; decide)]
        exact v3
      · exact absurd hold (by rw [hT]; decide))
    (by rw [hT]; decide) 0 (by decide) (by rw [hT]; decide)
    (not_mem_faceSet_len c (H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 5))
      (by rw [H.ρ.face_fdart, hE9, hT]; decide))
  -- the first path vertex of `hk28` is the vertex of `f` before the path
  rw [show pathLab (Tree.tdxKeyT 28 false) 0 = 0 from by decide, phiI_new c _ _ 0 (by rw [hT]; decide)]
  exact v4

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.k21f_x0
