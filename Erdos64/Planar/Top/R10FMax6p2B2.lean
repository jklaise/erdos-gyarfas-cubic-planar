/-
Erdős Problem 64 for cubic planar graphs: key 21, mirror orientation, no 9-face before the path, by the extension
`hk21.mirror ⊂ hk33` (agent R10F, 2026-12-10; second version of `R10FMax6p2B`, which lacked the path length for
`omega`). Geometric part of the MAX record (class 6, pattern `[(2, 9)]`) in the
backward orientation. Method and helper lemmas: T54M's `k21f_x0` (`T54MX21.lean`) and `rel_ext_false`.
-/
module

public import Erdos64.Planar.Top.T54MExt
public import Erdos64.Planar.Top.T54MK10E
public import Erdos64.Planar.Top.T54MK16

/-!
# Key 21 (mirror): the face `X0` before the path is not a 9-face

Labels of `hk21.mirror`: `F0 = [0,1,3]`, `F1 = [1,2,4,5,3]`, `F2 = [4,6,5]`, path `2,1,0`. The face `X0` before the path
runs `6 → 4 → 2 → p` (the darts `(F2 0)⁻¹`, `(F1 1)⁻¹` and the dart of `f` before the path, reversed). If `|X0| = 9`,
then the cluster plus `X0` is a cluster of type `hk33` (labels `F0 = [10,9,8,7,6,5,4,1,0]`, `F1 = [4,12,11,2,1]`,
`F2 = [11,3,2]`, `F3 = [4,5,12]`, path `0,1,2,3`; `X0` is its 9-row, `p` its first path vertex), against `c ∈ Π_f`
(`rel_ext_false`). The old vertices `0, 1, 3, 5` are not on `X0`: `1` and `5` by an edge on two other faces, `0` by
non-adjacency with `2` on `f`, `3` by non-adjacency with `4` on `F1`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Max17

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.L72 Erdos64.Planar.Top.T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Key 21, mirror: the face before the path is not a 9-face.** -/
theorem r10f_k21t_x0 (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (h11 : 11 ≤ H.ρ.faceLen f) (hT : c.T = Tree.tdxKeyT 21 true) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) ≠ 9 := by
  intro hX9
  have hpl : c.T.path.length = 3 := by rw [hT]; decide
  have hl : c.T.faces.length = 3 := by rw [hT]; decide
  have hn7 : c.T.n = 7 := by rw [hT]; decide
  have m0 : 0 < c.T.faces.length := by omega
  have m1 : 1 < c.T.faces.length := by omega
  have m2 : 2 < c.T.faces.length := by omega
  have L0 : (c.T.faces.getD 0 []).length = 3 := by rw [hT]; decide
  have L1 : (c.T.faces.getD 1 []).length = 5 := by rw [hT]; decide
  have L2 : (c.T.faces.getD 2 []).length = 3 := by rw [hT]; decide
  have l1 : H.ρ.faceLen (H.ρ.face (c.dart ⟨1, m1⟩)) = 5 := by rw [L72.face_len_tv c 1 m1, L1]
  have l2 : H.ρ.faceLen (H.ρ.face (c.dart ⟨2, m2⟩)) = 3 := by rw [L72.face_len_tv c 2 m2, L2]
  -- darts of the type faces
  have hP : H.ρ.fdart (c.dart ⟨1, m1⟩) 0 = (H.ρ.fdart c.d₀ 0).symm :=
    L72.path_dart_symm c 1 m1 0 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hP0 : H.ρ.fdart (c.dart ⟨0, m0⟩) 0 = (H.ρ.fdart c.d₀ 1).symm :=
    L72.path_dart_symm c 0 m0 0 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hR : H.ρ.fdart (c.dart ⟨1, m1⟩) 2 = (H.ρ.fdart (c.dart ⟨2, m2⟩) 2).symm :=
    L72.tdart_symm c 1 2 m1 m2 2 2 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have p2 : H.ρ.fdart (c.dart ⟨2, m2⟩) (2 + 1) = H.ρ.fdart (c.dart ⟨2, m2⟩) 0 := by
    have h := H.ρ.fdart_add_faceLen (c.dart ⟨2, m2⟩) 0
    rw [l2] at h
    exact h
  have hn1 : 1 ≤ H.ρ.faceLen f := by omega
  have hper : H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1 + 1) = c.d₀ := by
    have h := H.ρ.fdart_add_faceLen c.d₀ 0
    rw [c.face_d₀, H.ρ.fdart_zero, Nat.zero_add] at h
    rw [Nat.sub_add_cancel hn1]
    exact h
  have hD : H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm = c.d₀ := by
    rw [k10e_rot_fdart_symm H, hper]
  -- the rotations at the vertices 4 and 2
  have rU : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm = H.ρ.fdart (c.dart ⟨1, m1⟩) 2 :=
    k10e_rot_fdart_symm H (c.dart ⟨1, m1⟩) 1
  have rV : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 2) = H.ρ.fdart (c.dart ⟨2, m2⟩) 0 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨2, m2⟩) 2
    rw [← hR, p2] at h
    exact h
  have ex : H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 0) = (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm := by
    rw [← rV, ← rU, H.ρ.rot_rot_rot H.cubic]
  have ex2 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 0)) = H.ρ.fdart (c.dart ⟨1, m1⟩) 2 := by
    rw [ex, rU]
  have rG : H.ρ.rot (H.ρ.fdart c.d₀ 0) = H.ρ.fdart (c.dart ⟨1, m1⟩) 1 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨1, m1⟩) 0
    rw [hP, SimpleGraph.Dart.symm_symm] at h
    exact h
  have ey : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 1) = (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    have h : H.ρ.rot (H.ρ.rot (H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm)) =
        H.ρ.rot (H.ρ.rot c.d₀) := by rw [hD]
    rw [H.ρ.rot_rot_rot H.cubic] at h
    rw [← rG, h, H.ρ.fdart_zero]
  have rDD : H.ρ.rot (H.ρ.rot (H.ρ.fdart c.d₀ 0)) = (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    rw [rG, ey]
  -- the walk along `X0` from `E = 6 → 4`
  have s0 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm = (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ex]
  have s1 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm =
      (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ey]
  have f1 : H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm (0 + 1) = (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm := by
    rw [H.ρ.fdart_succ _ 0, H.ρ.fdart_zero (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm, s0]
  have f2 : H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm (0 + 1 + 1) =
      (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    rw [H.ρ.fdart_succ _ (0 + 1), f1, s1]
  have hXE : H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) = H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm := by
    rw [← H.ρ.face_spoke c.d₀ _]
    show H.ρ.face (H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1))) = _
    rw [H.ρ.face_rot, ← f2, H.ρ.face_fdart]
  have hE9 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) = 9 := by rw [← hXE]; exact hX9
  have hEn : H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm ∉ H.exc :=
    H.normal_of_faceLen_le (by rw [hE9]; norm_num)
  -- the old vertices on `X0`
  have v0 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 0 = H.ρ.fvert (c.dart ⟨2, m2⟩) 1 :=
    H.ρ.fvert_symm_zero _ 0
  have v1 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 1 = H.ρ.fvert (c.dart ⟨2, m2⟩) 0 :=
    H.ρ.fvert_symm_one _ 0
  have v2 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 2 = H.ρ.fvert (c.dart ⟨1, m1⟩) 1 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm (0 + 1)
    rw [f1] at h
    exact h.symm
  have v3 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 3 = H.ρ.fvert c.d₀ (H.ρ.faceLen f - 1) := by
    have h := H.ρ.snd_fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm (0 + 1 + 1)
    rw [f2] at h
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
  -- vertex identities
  have eF0 : H.ρ.fvert (c.dart ⟨0, m0⟩) 0 = H.ρ.fvert c.d₀ 2 := by
    show (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).fst = _
    rw [hP0]
    exact H.ρ.snd_fdart c.d₀ 1
  have eF1b : H.ρ.fvert (c.dart ⟨1, m1⟩) 1 = H.ρ.fvert c.d₀ 0 := by
    have h := H.ρ.snd_fdart (c.dart ⟨1, m1⟩) 0
    rw [hP] at h
    exact h.symm
  have e4 : H.ρ.fvert (c.dart ⟨1, m1⟩) 2 = H.ρ.fvert (c.dart ⟨2, m2⟩) 0 :=
    (fvert_tv_nat c 1 m1 2 ⟨4, by omega⟩ 4 rfl (by rw [hT]; decide)).trans
      (fvert_tv_nat c 2 m2 0 ⟨4, by omega⟩ 4 rfl (by rw [hT]; decide)).symm
  have hy2 : H.ρ.fvert c.d₀ 0 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) := by
    rw [← eF1b, ← v2]
    exact hmemE 2
  have hy4 : H.ρ.fvert (c.dart ⟨2, m2⟩) 0 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) := by
    rw [← v1]
    exact hmemE 1
  have hf0 : ∀ j, H.ρ.fvert c.d₀ j ∈ H.ρ.faceVerts f := by
    intro j
    have h := H.ρ.fvert_mem_faceVerts_ex c.d₀ j
    rw [c.face_d₀] at h
    exact h
  have hnef : ∀ i j, i < H.ρ.faceLen f → j < H.ρ.faceLen f → i ≠ j → H.ρ.fvert c.d₀ i ≠ H.ρ.fvert c.d₀ j := by
    intro i j hi hj hij
    exact ne_fvert c.d₀ (H.ρ.faceLen f) (by rw [c.face_d₀]) hi hj hij
  -- the vertex 1 is not on `X0` (the edge `1 2` lies on `f` and `F1`)
  have off1 : H.ρ.fvert (c.dart ⟨1, m1⟩) 0 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) := by
    have h : ((H.ρ.fdart c.d₀ 0).symm).fst ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) :=
      not_mem_of_edge H _ hEn (H.ρ.fdart c.d₀ 0).symm hy2
        (by rw [← hP, H.ρ.face_fdart]; exact hEne 1 m1 (by rw [l1]; norm_num))
        (by rw [SimpleGraph.Dart.symm_symm, H.ρ.face_fdart, c.face_d₀]; exact hEf)
    show (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).fst ∉ _
    rw [hP]
    exact h
  -- the vertex 5 is not on `X0` (the edge `5 4` lies on `F1` and `F2`)
  have off5 : H.ρ.fvert (c.dart ⟨1, m1⟩) 3 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) := by
    have h := not_mem_of_edge H _ hEn (H.ρ.fdart (c.dart ⟨1, m1⟩) 2).symm
      (by show H.ρ.fvert (c.dart ⟨1, m1⟩) 2 ∈ _; rw [e4]; exact hy4)
      (by rw [hR, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart]; exact hEne 2 m2 (by rw [l2]; norm_num))
      (by rw [SimpleGraph.Dart.symm_symm, H.ρ.face_fdart]; exact hEne 1 m1 (by rw [l1]; norm_num))
    change (H.ρ.fdart (c.dart ⟨1, m1⟩) 2).snd ∉ _ at h
    rw [H.ρ.snd_fdart] at h
    exact h
  -- the vertex 0 is not on `X0` (on `f` with 2, not adjacent to 2)
  have off0 : H.ρ.fvert c.d₀ 2 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) := by
    refine not_mem_of_nonadj H _ f hEf hEn _ _ (hnef 2 0 (by omega) (by omega) (by decide)) hy2 (hf0 2) (hf0 0) ?_
    refine not_adj_of_star H (H.ρ.fdart c.d₀ 0) _ ?_ ?_ ?_
    · rw [H.ρ.snd_fdart]
      exact hnef 2 (0 + 1) (by omega) (by omega) (by decide)
    · rw [rG, H.ρ.snd_fdart, ← eF0]
      exact fvert_tv_ne c 0 1 m0 m1 0 (1 + 1) (by omega) (by omega) (by rw [hT]; decide)
    · rw [rDD]
      exact hnef 2 (H.ρ.faceLen f - 1) (by omega) (by omega) (by omega)
  -- the vertex 3 is not on `X0` (on `F1` with 4, not adjacent to 4)
  have off3 : H.ρ.fvert (c.dart ⟨1, m1⟩) 4 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) := by
    refine not_mem_of_nonadj H _ _ (hEne 1 m1 (by rw [l1]; norm_num)) hEn _ _
      (fvert_tv_ne c 1 2 m1 m2 4 0 (by omega) (by omega) (by rw [hT]; decide)) hy4
      (H.ρ.fvert_mem_faceVerts_ex _ _) (by rw [← e4]; exact H.ρ.fvert_mem_faceVerts_ex _ _) ?_
    refine not_adj_of_star H (H.ρ.fdart (c.dart ⟨2, m2⟩) 0) _ ?_ ?_ ?_
    · rw [H.ρ.snd_fdart]
      exact fvert_tv_ne c 1 2 m1 m2 4 (0 + 1) (by omega) (by omega) (by rw [hT]; decide)
    · rw [ex]
      exact fvert_tv_ne c 1 1 m1 m1 4 1 (by omega) (by omega) (by rw [hT]; decide)
    · rw [ex2, H.ρ.snd_fdart]
      exact fvert_tv_ne c 1 1 m1 m1 4 (2 + 1) (by omega) (by omega) (by rw [hT]; decide)
  -- the extension to `hk33`
  have hpos : ∀ a < (Tree.tdxKeyT 33 false).n,
      c.T.n ≤ [107, 2, 1, 0, 4, 6, 107, 107, 107, 107, 107, 3, 5].getD a c.T.n →
      3 ≤ [3, 0, 0, 0, 0, 0, 8, 7, 6, 5, 4, 0, 0].getD a 0 ∧ [3, 0, 0, 0, 0, 0, 8, 7, 6, 5, 4, 0, 0].getD a 0 < 9 := by
    rw [hT]; decide
  have hno : ∀ a < (Tree.tdxKeyT 33 false).n,
      c.T.n ≤ [107, 2, 1, 0, 4, 6, 107, 107, 107, 107, 107, 3, 5].getD a c.T.n → ∀ v : Fin c.T.n,
        c.φ v ≠ H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm ([3, 0, 0, 0, 0, 0, 8, 7, 6, 5, 4, 0, 0].getD a 0) := by
    intro a ha hna v
    obtain ⟨h3, h9⟩ := hpos a ha hna
    obtain ⟨v, hv⟩ := v
    have hv7 : v < 7 := by omega
    have hpE : ∀ j < 3, ∀ k, H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm j = k →
        k ≠ H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm ([3, 0, 0, 0, 0, 0, 8, 7, 6, 5, 4, 0, 0].getD a 0) := by
      intro j hj k hk
      rw [← hk]
      exact ne_fvert _ 9 hE9 (by omega) h9 (by omega)
    have hoff : ∀ k, k ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) →
        k ≠ H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm ([3, 0, 0, 0, 0, 0, 8, 7, 6, 5, 4, 0, 0].getD a 0) :=
      fun k hk h => hk (by rw [h]; exact hmemE _)
    interval_cases v
    · exact hoff _ (by rw [← fvert_tv_nat c 0 m0 0 ⟨0, hv⟩ 0 rfl (by rw [hT]; decide), eF0]; exact off0)
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 0 ⟨1, hv⟩ 1 rfl (by rw [hT]; decide)]; exact off1)
    · exact hpE 2 (by norm_num) _ (v2.trans (fvert_tv_nat c 1 m1 1 ⟨2, hv⟩ 2 rfl (by rw [hT]; decide)))
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 4 ⟨3, hv⟩ 3 rfl (by rw [hT]; decide)]; exact off3)
    · exact hpE 1 (by norm_num) _ (v1.trans (fvert_tv_nat c 2 m2 0 ⟨4, hv⟩ 4 rfl (by rw [hT]; decide)))
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 3 ⟨5, hv⟩ 5 rfl (by rw [hT]; decide)]; exact off5)
    · exact hpE 0 (by norm_num) _ (v0.trans (fvert_tv_nat c 2 m2 1 ⟨6, hv⟩ 6 rfl (by rw [hT]; decide)))
  have hm0 : ∀ m' < (Tree.tdxKeyT 33 false).faces.length,
      c.T.faces.length ≤ [103, 1, 0, 2].getD m' c.T.faces.length → m' = 0 := by
    rw [hT]; decide
  refine rel_ext_false H c hc (Tree.tdxKeyT 33 false) (tdx_keyT_mem_f (by norm_num) (by norm_num))
    [107, 2, 1, 0, 4, 6, 107, 107, 107, 107, 107, 3, 5] [103, 1, 0, 2] [0, 2, 2, 0]
    (fun l => H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm ([3, 0, 0, 0, 0, 0, 8, 7, 6, 5, 4, 0, 0].getD l 0))
    (fun _ => H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 4) (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1))
    (by rw [H.ρ.face_fdart, c.face_d₀]) (by rw [hT]; decide)
    (injN_face c _ _ 9 hE9 _ _ (fun a ha hna => (hpos a ha hna).2) (by rw [hT]; decide) hno)
    (rel_path_start c hn1 _ _ _ ?_ (by rw [hT]; decide)) (by rw [hT]; decide +kernel)
    (fun m' _ _ h => hEf (by
      have h' : H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 4) = f := h
      rwa [H.ρ.face_fdart] at h'))
    (fun m' hm' hn => by
      rw [hm0 m' hm' hn]
      show H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 4)) =
        faceLenOf (Tree.tdxKeyT 33 false) 0
      rw [H.ρ.face_fdart, hE9]
      decide)
    (fun m' hm' hn => by
      rw [hm0 m' hm' hn]
      refine newface_vert c _ _ 9 hE9 _ 4 _ 0 (by rw [hT]; decide) ?_
      intro i hi hold
      have hi9 : i < 9 := by
        have e : faceLenOf (Tree.tdxKeyT 33 false) 0 = 9 := by decide
        omega
      interval_cases i
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · rw [phiI_of_tv c _ _ _ 2 1 m2 (by rw [hT]; decide)]
        exact v0
      · rw [phiI_of_tv c _ _ _ 2 0 m2 (by rw [hT]; decide)]
        exact v1
      · rw [phiI_of_tv c _ _ _ 1 1 m1 (by rw [hT]; decide)]
        exact v2
      · exact absurd hold (by rw [hT]; decide))
    (by rw [hT]; decide) 0 (by decide) (by rw [hT]; decide)
    (not_mem_faceSet_len c (H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 4))
      (by rw [H.ρ.face_fdart, hE9, hT]; decide))
  -- the first path vertex of `hk33` is the vertex of `f` before the path
  rw [show pathLab (Tree.tdxKeyT 33 false) 0 = 0 from by decide, phiI_new c _ _ 0 (by rw [hT]; decide)]
  exact v3

end Erdos64.Planar.Top.R10F.Max17

end

#print axioms Erdos64.Planar.Top.R10F.Max17.r10f_k21t_x0
