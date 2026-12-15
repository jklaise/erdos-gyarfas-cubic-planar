/-
Erdős Problem 64 for cubic planar graphs: key 21, no 9-face after the path (plain), by the extension
`hk21 ⊂ hk33.mirror` (agent R10F, 2026-12-10). Geometric part of the MAX record (class 6, pattern `[(2, 9)]`) in the
forward orientation. Method and helper lemmas: T54M's `k21t_xk` (`T54MX21T.lean`) and `rel_ext_false`.
-/
module

public import Erdos64.Planar.Top.T54MExt
public import Erdos64.Planar.Top.T54MK10E
public import Erdos64.Planar.Top.T54MK16

/-!
# Key 21: the face `Xk` after the path is not a 9-face (plain)

Labels of `hk21`: `F0 = [3,1,0]`, `F1 = [3,5,4,2,1]`, `F2 = [5,6,4]`, path `0,1,2`. The face `Xk` after the path runs
`q → 2 → 4 → 6` (the dart of `f` after the path, reversed, then `(F1 2)⁻¹`, `(F2 1)⁻¹`). If `|Xk| = 9`, then the
cluster plus `Xk` is a cluster of type `hk33.mirror` (labels `F0' = [0,1,4,5,6,7,8,9,10]`, `F1' = [1,2,11,12,4]`,
`F2' = [2,3,11]`, `F3' = [12,5,4]`, path `3,2,1,0`; `Xk` is its 9-row, `q` its last path vertex), against
`c ∈ Π_f` (`rel_ext_false`). The old vertices `0, 1, 3, 5` are not on `Xk`: `1` and `5` by an edge on two other
faces (`not_mem_of_edge` at the edges `1 2` and `5 4`), `0` and `3` by non-adjacency (`not_mem_of_nonadj`: `0` with
the vertex `2` on `f`, `3` with the vertex `4` on `F1`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Max17

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.L72 Erdos64.Planar.Top.T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Key 21, plain: the face after the path is not a 9-face.** -/
theorem r10f_k21f_xk (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (h11 : 11 ≤ H.ρ.faceLen f) (hT : c.T = Tree.tdxKeyT 21 false) :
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
  have l1 : H.ρ.faceLen (H.ρ.face (c.dart ⟨1, m1⟩)) = 5 := by rw [L72.face_len_tv c 1 m1, L1]
  have l2 : H.ρ.faceLen (H.ρ.face (c.dart ⟨2, m2⟩)) = 3 := by rw [L72.face_len_tv c 2 m2, L2]
  -- darts of the type faces
  have hP0 : H.ρ.fdart (c.dart ⟨0, m0⟩) 1 = (H.ρ.fdart c.d₀ 0).symm :=
    L72.path_dart_symm c 0 m0 1 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hP1 : H.ρ.fdart (c.dart ⟨1, m1⟩) 3 = (H.ρ.fdart c.d₀ 1).symm :=
    L72.path_dart_symm c 1 m1 3 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hR : H.ρ.fdart (c.dart ⟨2, m2⟩) 2 = (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm :=
    L72.tdart_symm c 2 1 m2 m1 2 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  -- the rotations at the vertices 2 and 4
  have rA : H.ρ.rot (H.ρ.fdart c.d₀ 1).symm = H.ρ.fdart c.d₀ 2 := k10e_rot_fdart_symm H c.d₀ 1
  have rB : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 2).symm = (H.ρ.fdart c.d₀ 1).symm :=
    (k10e_rot_fdart_symm H (c.dart ⟨1, m1⟩) 2).trans hP1
  have rC : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm = H.ρ.fdart (c.dart ⟨1, m1⟩) 2 :=
    k10e_rot_fdart_symm H (c.dart ⟨1, m1⟩) 1
  have rD : H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm = (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm :=
    (k10e_rot_fdart_symm H (c.dart ⟨2, m2⟩) 1).trans hR
  have ea : H.ρ.rot (H.ρ.fdart c.d₀ 2) = (H.ρ.fdart (c.dart ⟨1, m1⟩) 2).symm := by
    rw [← rA, ← rB, H.ρ.rot_rot_rot H.cubic]
  have eb : H.ρ.rot (H.ρ.rot (H.ρ.fdart c.d₀ 2)) = (H.ρ.fdart c.d₀ 1).symm := by
    rw [ea, rB]
  have e1 : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 2) = (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm := by
    rw [← rC, ← rD, H.ρ.rot_rot_rot H.cubic]
  have e2 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 2)) = (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm := by
    rw [e1, rD]
  -- the walk along `Xk` from `E = q → 2`
  have s0 : H.ρ.facePerm (H.ρ.fdart c.d₀ 2).symm = (H.ρ.fdart (c.dart ⟨1, m1⟩) 2).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ea]
  have s1 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨1, m1⟩) 2).symm = (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, e1]
  have f1 : H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1) = (H.ρ.fdart (c.dart ⟨1, m1⟩) 2).symm := by
    rw [H.ρ.fdart_succ _ 0, H.ρ.fdart_zero (H.ρ.fdart c.d₀ 2).symm, s0]
  have f2 : H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1 + 1) = (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm := by
    rw [H.ρ.fdart_succ _ (0 + 1), f1, s1]
  have hXE : H.ρ.nbr c.d₀ (3 - 1) = H.ρ.face (H.ρ.fdart c.d₀ 2).symm := by
    rw [← H.ρ.face_spoke c.d₀ _]
    show H.ρ.face (H.ρ.rot (H.ρ.fdart c.d₀ 2)) = _
    rw [H.ρ.face_rot]
  have hE9 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) = 9 := by rw [← hXE]; exact hX9
  have hEn : H.ρ.face (H.ρ.fdart c.d₀ 2).symm ∉ H.exc := H.normal_of_faceLen_le (by rw [hE9]; norm_num)
  -- the old vertices on `Xk`
  have v0 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 0 = H.ρ.fvert c.d₀ 3 := H.ρ.fvert_symm_zero _ 2
  have v1 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 1 = H.ρ.fvert (c.dart ⟨1, m1⟩) 3 := by
    rw [H.ρ.fvert_symm_one]
    show H.ρ.fvert c.d₀ 2 = (H.ρ.fdart (c.dart ⟨1, m1⟩) 3).fst
    rw [hP1]
    exact (H.ρ.snd_fdart c.d₀ 1).symm
  have v2 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 2 = H.ρ.fvert (c.dart ⟨1, m1⟩) 2 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1)
    rw [f1] at h
    exact h.symm
  have v3 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 3 = H.ρ.fvert (c.dart ⟨2, m2⟩) 1 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1 + 1)
    rw [f2] at h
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
  -- vertex identities
  have eF0 : H.ρ.fvert (c.dart ⟨0, m0⟩) 2 = H.ρ.fvert c.d₀ 0 := by
    have h := H.ρ.snd_fdart (c.dart ⟨0, m0⟩) 1
    rw [hP0] at h
    exact h.symm
  have eF14 : H.ρ.fvert (c.dart ⟨1, m1⟩) 4 = H.ρ.fvert c.d₀ 1 := by
    have h := H.ρ.snd_fdart (c.dart ⟨1, m1⟩) 3
    rw [hP1] at h
    exact h.symm
  have hy2 : H.ρ.fvert c.d₀ 2 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) := by
    have h := hmemE 1
    rw [H.ρ.fvert_symm_one] at h
    exact h
  have hy4 : H.ρ.fvert (c.dart ⟨1, m1⟩) 2 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) := by
    rw [← v2]
    exact hmemE 2
  have hf0 : ∀ j, H.ρ.fvert c.d₀ j ∈ H.ρ.faceVerts f := by
    intro j
    have h := H.ρ.fvert_mem_faceVerts_ex c.d₀ j
    rw [c.face_d₀] at h
    exact h
  have hnef : ∀ i j, i < 11 → j < 11 → i ≠ j → H.ρ.fvert c.d₀ i ≠ H.ρ.fvert c.d₀ j := by
    intro i j hi hj hij
    exact ne_fvert c.d₀ (H.ρ.faceLen f) (by rw [c.face_d₀]) (by omega) (by omega) hij
  -- the vertex 1 is not on `Xk` (the edge `1 2` lies on `f` and `F1`)
  have off1 : H.ρ.fvert (c.dart ⟨1, m1⟩) 4 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) := by
    have h : (H.ρ.fdart c.d₀ 1).fst ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) :=
      not_mem_of_edge H _ hEn (H.ρ.fdart c.d₀ 1)
        (by rw [H.ρ.snd_fdart]; exact hy2)
        (by rw [H.ρ.face_fdart, c.face_d₀]; exact hEf)
        (by rw [← hP1, H.ρ.face_fdart]; exact hEne 1 m1 (by rw [l1]; norm_num))
    rw [eF14]
    exact h
  -- the vertex 5 is not on `Xk` (the edge `5 4` lies on `F1` and `F2`)
  have off5 : H.ρ.fvert (c.dart ⟨1, m1⟩) 1 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) :=
    not_mem_of_edge H _ hEn (H.ρ.fdart (c.dart ⟨1, m1⟩) 1)
      (by rw [H.ρ.snd_fdart]; exact hy4)
      (by rw [H.ρ.face_fdart]; exact hEne 1 m1 (by rw [l1]; norm_num))
      (by rw [← hR, H.ρ.face_fdart]; exact hEne 2 m2 (by rw [l2]; norm_num))
  -- the vertex 0 is not on `Xk` (on `f` with 2, not adjacent to 2)
  have off0 : H.ρ.fvert c.d₀ 0 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) := by
    refine not_mem_of_nonadj H _ f hEf hEn _ _ (hnef 0 2 (by omega) (by omega) (by decide)) hy2 (hf0 0) (hf0 2) ?_
    refine not_adj_of_star H (H.ρ.fdart c.d₀ 2) _ ?_ ?_ ?_
    · rw [H.ρ.snd_fdart]
      exact hnef 0 (2 + 1) (by omega) (by omega) (by decide)
    · rw [ea, ← eF0]
      exact fvert_tv_ne c 0 1 m0 m1 2 2 (by omega) (by omega) (by rw [hT]; decide)
    · rw [eb]
      exact hnef 0 1 (by omega) (by omega) (by decide)
  -- the vertex 3 is not on `Xk` (on `F1` with 4, not adjacent to 4)
  have off3 : H.ρ.fvert (c.dart ⟨1, m1⟩) 0 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) := by
    refine not_mem_of_nonadj H _ _ (hEne 1 m1 (by rw [l1]; norm_num)) hEn _ _
      (fvert_tv_ne c 1 1 m1 m1 0 2 (by omega) (by omega) (by rw [hT]; decide)) hy4
      (H.ρ.fvert_mem_faceVerts_ex _ _) (H.ρ.fvert_mem_faceVerts_ex _ _) ?_
    refine not_adj_of_star H (H.ρ.fdart (c.dart ⟨1, m1⟩) 2) _ ?_ ?_ ?_
    · rw [H.ρ.snd_fdart]
      exact fvert_tv_ne c 1 1 m1 m1 0 (2 + 1) (by omega) (by omega) (by rw [hT]; decide)
    · rw [e1]
      exact fvert_tv_ne c 1 2 m1 m2 0 1 (by omega) (by omega) (by rw [hT]; decide)
    · rw [e2]
      exact fvert_tv_ne c 1 1 m1 m1 0 1 (by omega) (by omega) (by rw [hT]; decide)
  -- the extension to `hk33.mirror`
  have hpos : ∀ a < (Tree.tdxKeyT 33 true).n,
      c.T.n ≤ [107, 2, 1, 0, 4, 6, 107, 107, 107, 107, 107, 3, 5].getD a c.T.n →
      ([0, 0, 0, 0, 0, 0, 4, 5, 6, 7, 8, 0, 0].getD a 0 = 0 ∨ 4 ≤ [0, 0, 0, 0, 0, 0, 4, 5, 6, 7, 8, 0, 0].getD a 0) ∧
        [0, 0, 0, 0, 0, 0, 4, 5, 6, 7, 8, 0, 0].getD a 0 < 9 := by
    rw [hT]; decide
  have hno : ∀ a < (Tree.tdxKeyT 33 true).n,
      c.T.n ≤ [107, 2, 1, 0, 4, 6, 107, 107, 107, 107, 107, 3, 5].getD a c.T.n → ∀ v : Fin c.T.n,
        c.φ v ≠ H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm ([0, 0, 0, 0, 0, 0, 4, 5, 6, 7, 8, 0, 0].getD a 0) := by
    intro a ha hna v
    obtain ⟨h04, h9⟩ := hpos a ha hna
    obtain ⟨v, hv⟩ := v
    have hv7 : v < 7 := by omega
    have hpE : ∀ j, 1 ≤ j → j < 4 → ∀ k, H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm j = k →
        k ≠ H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm ([0, 0, 0, 0, 0, 0, 4, 5, 6, 7, 8, 0, 0].getD a 0) := by
      intro j hj1 hj4 k hk
      rw [← hk]
      exact ne_fvert _ 9 hE9 (by omega) h9 (by omega)
    have hoff : ∀ k, k ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) →
        k ≠ H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm ([0, 0, 0, 0, 0, 0, 4, 5, 6, 7, 8, 0, 0].getD a 0) :=
      fun k hk h => hk (by rw [h]; exact hmemE _)
    interval_cases v
    · exact hoff _ (by rw [← fvert_tv_nat c 0 m0 2 ⟨0, hv⟩ 0 rfl (by rw [hT]; decide), eF0]; exact off0)
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 4 ⟨1, hv⟩ 1 rfl (by rw [hT]; decide)]; exact off1)
    · exact hpE 1 le_rfl (by norm_num) _ (v1.trans (fvert_tv_nat c 1 m1 3 ⟨2, hv⟩ 2 rfl (by rw [hT]; decide)))
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 0 ⟨3, hv⟩ 3 rfl (by rw [hT]; decide)]; exact off3)
    · exact hpE 2 (by norm_num) (by norm_num) _
        (v2.trans (fvert_tv_nat c 1 m1 2 ⟨4, hv⟩ 4 rfl (by rw [hT]; decide)))
    · exact hoff _ (by rw [← fvert_tv_nat c 1 m1 1 ⟨5, hv⟩ 5 rfl (by rw [hT]; decide)]; exact off5)
    · exact hpE 3 (by norm_num) (by norm_num) _
        (v3.trans (fvert_tv_nat c 2 m2 1 ⟨6, hv⟩ 6 rfl (by rw [hT]; decide)))
  have hm0 : ∀ m' < (Tree.tdxKeyT 33 true).faces.length,
      c.T.faces.length ≤ [103, 1, 0, 2].getD m' c.T.faces.length → m' = 0 := by
    rw [hT]; decide
  refine rel_ext_false H c hc (Tree.tdxKeyT 33 true) (tdx_keyT_mem_t (by norm_num) (by norm_num))
    [107, 2, 1, 0, 4, 6, 107, 107, 107, 107, 107, 3, 5] [103, 1, 0, 2] [0, 3, 1, 0]
    (fun l => H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm ([0, 0, 0, 0, 0, 0, 4, 5, 6, 7, 8, 0, 0].getD l 0))
    (fun _ => H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 0) c.d₀ c.face_d₀ (by rw [hT]; decide)
    (injN_face c _ _ 9 hE9 _ _ (fun a ha hna => (hpos a ha hna).2) (by rw [hT]; decide) hno)
    (rel_path_end c _ _ _ ?_ (by rw [hT]; decide) (by rw [hT]; decide)) (by rw [hT]; decide +kernel)
    (fun m' _ _ h => hEf (by
      have h' : H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 0) = f := h
      rwa [H.ρ.face_fdart] at h'))
    (fun m' hm' hn => by
      rw [hm0 m' hm' hn]
      show H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 0)) = faceLenOf (Tree.tdxKeyT 33 true) 0
      rw [H.ρ.face_fdart, hE9]
      decide)
    (fun m' hm' hn => by
      rw [hm0 m' hm' hn]
      refine newface_vert c _ _ 9 hE9 _ 0 _ 0 (by rw [hT]; decide) ?_
      intro i hi hold
      have hi9 : i < 9 := by
        have e : faceLenOf (Tree.tdxKeyT 33 true) 0 = 9 := by decide
        omega
      interval_cases i
      · exact absurd hold (by rw [hT]; decide)
      · rw [phiI_of_tv c _ _ _ 1 3 m1 (by rw [hT]; decide)]
        exact v1
      · rw [phiI_of_tv c _ _ _ 1 2 m1 (by rw [hT]; decide)]
        exact v2
      · rw [phiI_of_tv c _ _ _ 2 1 m2 (by rw [hT]; decide)]
        exact v3
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide)
      · exact absurd hold (by rw [hT]; decide))
    (by rw [hT]; decide) 0 (by decide) (by rw [hT]; decide)
    (not_mem_faceSet_len c (H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 0))
      (by rw [H.ρ.face_fdart, hE9, hT]; decide))
  -- the last path vertex of `hk33.mirror` is the vertex of `f` after the path
  rw [hpl, show pathLab (Tree.tdxKeyT 33 true) 3 = 0 from by decide, phiI_new c _ _ 0 (by rw [hT]; decide)]
  exact v0

end Erdos64.Planar.Top.R10F.Max17

end

#print axioms Erdos64.Planar.Top.R10F.Max17.r10f_k21f_xk
