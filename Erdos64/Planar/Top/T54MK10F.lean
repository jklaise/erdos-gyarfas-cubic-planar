/-
Erdős Problem 64 for cubic planar graphs: key 10, no 9-face before the path (mirror orientation), and key 10 at
`16/3` in both orientations (agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MK10E

/-!
# Key 10: no 9-face before the end 3-row (mirror)

Labels of the mirror of `hk10`: `F0 = [0,1,6,7,8,9]`, `F1 = [1,2,6]`, `F2 = [2,3,10,11,7,6]`, `F3 = [3,4,12,13,10]`,
`F4 = [4,5,12]`, path `5,4,3,2,1,0`. The face `X0` before the path contains `5, 12, 13`, and it is adjacent to `F3`
along `12 13`. The argument is the plain one (`k10f_end9`) with the darts reversed:
* `F2` and `X0` not adjacent: the tree `F3, F2, X0` with `5 + 6 + 9 = 2·2 + 2^4` (`item22_one`);
* adjacent: the common edge is `11 7`; then `X0` and the face `Y` at the type vertex 10 share 11 and 13, so `11 13`
  is an edge (`lemma13`), `Y` is the triangle `11 10 13`, and the vertex 10 has the face lengths `6, 3, 5`
  (`item22_two`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Key 10, mirror: the face before the path is not a 9-face.** -/
theorem k10t_end9 (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (h11 : 11 ≤ H.ρ.faceLen f)
    (hT : c.T = Tree.tdxKeyT 10 true) : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) ≠ 9 := by
  intro hJ9
  have hl : c.T.faces.length = 5 := by rw [hT]; decide
  have hpl : c.T.path.length = 6 := by rw [hT]; decide
  have m0 : 0 < c.T.faces.length := by omega
  have m1 : 1 < c.T.faces.length := by omega
  have m2 : 2 < c.T.faces.length := by omega
  have m3 : 3 < c.T.faces.length := by omega
  have m4 : 4 < c.T.faces.length := by omega
  have L0 : (c.T.faces.getD 0 []).length = 6 := by rw [hT]; decide
  have L1 : (c.T.faces.getD 1 []).length = 3 := by rw [hT]; decide
  have L2 : (c.T.faces.getD 2 []).length = 6 := by rw [hT]; decide
  have L3 : (c.T.faces.getD 3 []).length = 5 := by rw [hT]; decide
  have L4 : (c.T.faces.getD 4 []).length = 3 := by rw [hT]; decide
  have l0 : H.ρ.faceLen (H.ρ.face (c.dart ⟨0, m0⟩)) = 6 := by rw [L72.face_len_tv c 0 m0, L0]
  have l1 : H.ρ.faceLen (H.ρ.face (c.dart ⟨1, m1⟩)) = 3 := by rw [L72.face_len_tv c 1 m1, L1]
  have l2 : H.ρ.faceLen (H.ρ.face (c.dart ⟨2, m2⟩)) = 6 := by rw [L72.face_len_tv c 2 m2, L2]
  have l3 : H.ρ.faceLen (H.ρ.face (c.dart ⟨3, m3⟩)) = 5 := by rw [L72.face_len_tv c 3 m3, L3]
  -- darts of the type faces
  have hF4_0 : H.ρ.fdart (c.dart ⟨4, m4⟩) 0 = (H.ρ.fdart c.d₀ 0).symm :=
    L72.path_dart_symm c 4 m4 0 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hF3_1 : H.ρ.fdart (c.dart ⟨3, m3⟩) 1 = (H.ρ.fdart (c.dart ⟨4, m4⟩) 2).symm :=
    L72.tdart_symm c 3 4 m3 m4 1 2 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hF2_1 : H.ρ.fdart (c.dart ⟨2, m2⟩) 1 = (H.ρ.fdart (c.dart ⟨3, m3⟩) 4).symm :=
    L72.tdart_symm c 2 3 m2 m3 1 4 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hF2_0 : H.ρ.fdart (c.dart ⟨2, m2⟩) 0 = (H.ρ.fdart c.d₀ 2).symm :=
    L72.path_dart_symm c 2 m2 0 2 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hF2_4 : H.ρ.fdart (c.dart ⟨2, m2⟩) 4 = (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm :=
    L72.tdart_symm c 2 0 m2 m0 4 2 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hF2_5 : H.ρ.fdart (c.dart ⟨2, m2⟩) 5 = (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm :=
    L72.tdart_symm c 2 1 m2 m1 5 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  -- the face `X0` before the path
  have hper : H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1 + 1) = c.d₀ := by
    have h := H.ρ.fdart_add_faceLen c.d₀ 0
    rw [c.face_d₀, H.ρ.fdart_zero, Nat.zero_add] at h
    rw [Nat.sub_add_cancel (by omega : 1 ≤ H.ρ.faceLen f)]
    exact h
  have hX0a : H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm = c.d₀ := by
    rw [k10e_rot_fdart_symm H, hper]
  have hF4_1 : H.ρ.rot c.d₀ = H.ρ.fdart (c.dart ⟨4, m4⟩) 1 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨4, m4⟩) 0
    rw [hF4_0, SimpleGraph.Dart.symm_symm, H.ρ.fdart_zero] at h
    exact h
  have hX0b : (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm = H.ρ.rot (H.ρ.rot c.d₀) := by
    have h : H.ρ.rot (H.ρ.rot (H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm)) = H.ρ.rot (H.ρ.rot c.d₀) :=
      congrArg (fun d => H.ρ.rot (H.ρ.rot d)) hX0a
    rw [H.ρ.rot_rot_rot H.cubic] at h
    exact h
  have hX0 : H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) = H.ρ.face (H.ρ.fdart (c.dart ⟨4, m4⟩) 1).symm := by
    rw [← H.ρ.face_spoke c.d₀ _]
    show H.ρ.face (H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1))) = _
    rw [H.ρ.face_rot, hX0b, hF4_1, H.ρ.face_rot]
  have hrot12 : H.ρ.rot (H.ρ.fdart (c.dart ⟨3, m3⟩) 2) = (H.ρ.fdart (c.dart ⟨4, m4⟩) 1).symm := by
    have e1 : H.ρ.rot (H.ρ.fdart (c.dart ⟨4, m4⟩) 1).symm = H.ρ.fdart (c.dart ⟨4, m4⟩) (1 + 1) :=
      k10e_rot_fdart_symm H _ 1
    have e2 : H.ρ.rot (H.ρ.fdart (c.dart ⟨4, m4⟩) (1 + 1)) = H.ρ.fdart (c.dart ⟨3, m3⟩) 2 := by
      have h := k10e_rot_fdart_symm H (c.dart ⟨3, m3⟩) 1
      rw [hF3_1, SimpleGraph.Dart.symm_symm] at h
      exact h
    rw [← e2, ← e1, H.ρ.rot_rot_rot H.cubic]
  have hJ12 : H.ρ.face (H.ρ.fdart (c.dart ⟨3, m3⟩) 2).symm = H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) := by
    rw [hX0, ← hrot12]
    exact (H.ρ.face_rot _).symm
  -- the face `Y` at the type vertex 10
  have hrotA : H.ρ.rot (H.ρ.fdart (c.dart ⟨3, m3⟩) 4) = H.ρ.fdart (c.dart ⟨2, m2⟩) 2 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨2, m2⟩) 1
    rw [hF2_1, SimpleGraph.Dart.symm_symm] at h
    exact h
  have hrotB : H.ρ.rot (H.ρ.fdart (c.dart ⟨3, m3⟩) 3).symm = H.ρ.fdart (c.dart ⟨3, m3⟩) 4 :=
    k10e_rot_fdart_symm H _ 3
  have hrot10 : H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 2) = (H.ρ.fdart (c.dart ⟨3, m3⟩) 3).symm := by
    rw [← hrotA, ← hrotB, H.ρ.rot_rot_rot H.cubic]
  have hrr10 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 2)) = H.ρ.fdart (c.dart ⟨3, m3⟩) 4 := by
    rw [hrot10, hrotB]
  have hY11 : H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 2).symm =
      H.ρ.face (H.ρ.fdart (c.dart ⟨3, m3⟩) 3).symm := by
    rw [← hrot10]
    exact (H.ρ.face_rot _).symm
  have hJY : H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) ≠ H.ρ.face (H.ρ.fdart (c.dart ⟨3, m3⟩) 3).symm := by
    rw [← hJ12]
    intro h
    have e1 : (H.ρ.fdart (c.dart ⟨3, m3⟩) 2).symm =
        H.ρ.rot (H.ρ.rot (H.ρ.fdart (c.dart ⟨3, m3⟩) 3)) := (S12.rot_rot_fdart_succ H _ 2).symm
    have e2 : H.ρ.face (H.ρ.fdart (c.dart ⟨3, m3⟩) 3).symm =
        H.ρ.face (H.ρ.rot (H.ρ.fdart (c.dart ⟨3, m3⟩) 3)) := (H.ρ.face_rot _).symm
    rw [e1, e2] at h
    exact H.ρ.face_rot_rot_ne_face_rot H.cubic (H.ρ.fdart (c.dart ⟨3, m3⟩) 3) (H.faceCycle _) h
  -- adjacency of `F2` and `F3`, and of `X0` and `F3`
  have hadj23 : H.FaceAdj (H.ρ.face (c.dart ⟨2, m2⟩)) (H.ρ.face (c.dart ⟨3, m3⟩)) :=
    faceAdj_of_tdartT c ⟨2, m2⟩ ⟨3, m3⟩ 1 4 hF2_1
  have hadjJ3 : H.FaceAdj (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) (H.ρ.face (c.dart ⟨3, m3⟩)) := by
    rw [← hJ12]
    have h := k10e_faceAdj_dart H (H.ρ.fdart (c.dart ⟨3, m3⟩) 2)
    rw [H.ρ.face_fdart] at h
    exact h
  by_cases hadj : H.FaceAdj (H.ρ.face (c.dart ⟨2, m2⟩)) (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1))
  · -- `F2` and `X0` share an edge of `F2`
    obtain ⟨ed, he2, heJ⟩ := hadj
    obtain ⟨j, hj, rfl⟩ := (H.ρ.mem_faceEdges_iff_exists (c.dart ⟨2, m2⟩) ed).1 he2
    rw [l2] at hj
    have hJj : H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) = H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) j).symm := by
      rcases (H.ρ.mem_faceEdges_iff (H.ρ.fdart (c.dart ⟨2, m2⟩) j)
        (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1))).1 heJ with h | h
      · exfalso
        rw [H.ρ.face_fdart] at h
        have h' := congrArg H.ρ.faceLen h
        rw [hJ9, l2] at h'
        omega
      · exact h
    clear he2 heJ
    interval_cases j
    · -- the edge `2 3` lies on `f`
      rw [hF2_0, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart, c.face_d₀] at hJj
      have h' := congrArg H.ρ.faceLen hJj
      rw [hJ9] at h'
      omega
    · -- the edge `3 10` lies on `F3`
      rw [hF2_1, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart] at hJj
      have h' := congrArg H.ρ.faceLen hJj
      rw [hJ9, l3] at h'
      omega
    · -- the edge `10 11` lies on `Y`
      exact hJY (hJj.trans hY11)
    · -- the edge `11 7`: `X0` and `Y` share the vertices 11 and 13
      have hJ11 : H.ρ.fvert (c.dart ⟨2, m2⟩) 3 ∈ H.ρ.faceVerts (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) := by
        rw [hJj]
        exact H.ρ.snd_mem_faceVerts (H.ρ.fdart (c.dart ⟨2, m2⟩) 3).symm
      have hJ13 : H.ρ.fvert (c.dart ⟨3, m3⟩) 3 ∈ H.ρ.faceVerts (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) := by
        rw [← hJ12]
        have e : H.ρ.fvert (c.dart ⟨3, m3⟩) 3 = (H.ρ.fdart (c.dart ⟨3, m3⟩) 2).symm.fst :=
          (H.ρ.snd_fdart _ 2).symm
        rw [e]
        exact H.ρ.fst_mem_faceVerts (H.ρ.fdart (c.dart ⟨3, m3⟩) 2).symm
      have hY11' : H.ρ.fvert (c.dart ⟨2, m2⟩) 3 ∈
          H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨3, m3⟩) 3).symm) := by
        rw [← hY11]
        have e : H.ρ.fvert (c.dart ⟨2, m2⟩) 3 = (H.ρ.fdart (c.dart ⟨2, m2⟩) 2).symm.fst :=
          (H.ρ.snd_fdart _ 2).symm
        rw [e]
        exact H.ρ.fst_mem_faceVerts (H.ρ.fdart (c.dart ⟨2, m2⟩) 2).symm
      have hY13 : H.ρ.fvert (c.dart ⟨3, m3⟩) 3 ∈
          H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨3, m3⟩) 3).symm) :=
        H.ρ.snd_mem_faceVerts (H.ρ.fdart (c.dart ⟨3, m3⟩) 3).symm
      have hne1113 : H.ρ.fvert (c.dart ⟨2, m2⟩) 3 ≠ H.ρ.fvert (c.dart ⟨3, m3⟩) 3 :=
        fvert_tv_ne c 2 3 m2 m3 3 3 (by omega) (by omega) (by rw [hT]; decide)
      obtain ⟨hA, -, -⟩ := H.lemma13 _ _ hJY
        (Or.inl (H.normal_of_faceLen_le (f := H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) (by omega))) _ _ hne1113
        hJ11 hJ13 hY11' hY13
      -- `Y` is the triangle `11 10 13`
      have hY1 : H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 2).symm (0 + 1) =
          (H.ρ.fdart (c.dart ⟨3, m3⟩) 3).symm := by
        rw [H.ρ.fdart_succ, H.ρ.fdart_zero, H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, hrot10]
      have hY2 : H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 2).symm (0 + 1 + 1) =
          H.ρ.rot (H.ρ.fdart (c.dart ⟨3, m3⟩) 3) := by
        rw [H.ρ.fdart_succ _ (0 + 1), hY1, H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm]
      have hz := Tree.rot_star3 H.ρ H.cubic (H.ρ.fdart (c.dart ⟨3, m3⟩) 3)
        ⟨(H.ρ.fvert (c.dart ⟨3, m3⟩) 3, H.ρ.fvert (c.dart ⟨2, m2⟩) 3), hA.symm⟩ rfl
      have hz3 : (H.ρ.rot (H.ρ.fdart (c.dart ⟨3, m3⟩) 3)).snd = H.ρ.fvert (c.dart ⟨2, m2⟩) 3 := by
        rcases hz with h | h | h
        · exfalso
          have h' : H.ρ.fvert (c.dart ⟨2, m2⟩) 3 = (H.ρ.fdart (c.dart ⟨3, m3⟩) 3).snd :=
            congrArg (fun d : G.Dart => d.snd) h
          have e : (H.ρ.fdart (c.dart ⟨3, m3⟩) 3).snd = H.ρ.fvert (c.dart ⟨3, m3⟩) 4 := H.ρ.snd_fdart _ 3
          exact fvert_tv_ne c 2 3 m2 m3 3 4 (by omega) (by omega) (by rw [hT]; decide) (h'.trans e)
        · exact (congrArg (fun d : G.Dart => d.snd) h).symm
        · exfalso
          have h' : H.ρ.fvert (c.dart ⟨2, m2⟩) 3 =
              (H.ρ.rot (H.ρ.rot (H.ρ.fdart (c.dart ⟨3, m3⟩) 3))).snd :=
            congrArg (fun d : G.Dart => d.snd) h
          have e3 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (c.dart ⟨3, m3⟩) 3)) =
              (H.ρ.fdart (c.dart ⟨3, m3⟩) 2).symm := S12.rot_rot_fdart_succ H _ 2
          rw [e3] at h'
          exact fvert_tv_ne c 2 3 m2 m3 3 2 (by omega) (by omega) (by rw [hT]; decide) h'
      have hv30 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 2).symm 3 =
          H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 2).symm 0 := by
        have e1 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 2).symm 3 =
            (H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 2).symm (0 + 1 + 1)).snd :=
          (H.ρ.snd_fdart _ (0 + 1 + 1)).symm
        have e2 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 2).symm 0 = H.ρ.fvert (c.dart ⟨2, m2⟩) 3 :=
          H.ρ.fvert_symm_zero _ 2
        rw [e1, e2, hY2, hz3]
      have hY3 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 2).symm) = 3 := by
        have h3 := H.three_le_faceLen (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 2).symm)
        by_contra hne
        exact ne_fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 2).symm _ rfl (i := 3) (j := 0) (by omega) (by omega)
          (by norm_num) hv30
      -- the vertex 10 has the face lengths `6, 3, 5`
      have hv := H.item22_two 3 (by norm_num) (by norm_num) (H.ρ.fdart (c.dart ⟨2, m2⟩) 2)
      rw [hrr10, H.ρ.face_rot, hY3, H.ρ.face_fdart, H.ρ.face_fdart, l2, l3] at hv
      exact hv (by norm_num)
    · -- the edge `7 6` lies on `F0`
      rw [hF2_4, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart] at hJj
      have h' := congrArg H.ρ.faceLen hJj
      rw [hJ9, l0] at h'
      omega
    · -- the edge `6 2` lies on `F1`
      rw [hF2_5, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart] at hJj
      have h' := congrArg H.ρ.faceLen hJj
      rw [hJ9, l1] at h'
      omega
  · -- the tree `F3, F2, X0`
    let F : ℕ → H.ρ.Face := fun i => if i = 0 then H.ρ.face (c.dart ⟨3, m3⟩)
      else if i = 1 then H.ρ.face (c.dart ⟨2, m2⟩) else H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)
    have F0 : F 0 = H.ρ.face (c.dart ⟨3, m3⟩) := rfl
    have F1 : F 1 = H.ρ.face (c.dart ⟨2, m2⟩) := rfl
    have F2 : F 2 = H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) := rfl
    have G0 : H.ρ.faceLen (F 0) = 5 := by rw [F0, l3]
    have G1 : H.ρ.faceLen (F 1) = 6 := by rw [F1, l2]
    have G2 : H.ρ.faceLen (F 2) = 9 := by rw [F2, hJ9]
    have hinj : ∀ i ≤ 2, ∀ j ≤ 2, F i = F j → i = j := by
      intro i hi j hj hij
      have h' := congrArg H.ρ.faceLen hij
      interval_cases i <;> interval_cases j <;> omega
    have htree : ∀ i, 1 ≤ i → i ≤ 2 → ∃! j, j < i ∧ H.FaceAdj (F i) (F j) := by
      intro i h1 hi
      interval_cases i
      · refine ⟨0, ⟨by norm_num, ?_⟩, fun j hj => ?_⟩
        · rw [F1, F0]
          exact hadj23
        · have hj0 : j < 1 := hj.1
          omega
      · refine ⟨0, ⟨by norm_num, ?_⟩, fun j hj => ?_⟩
        · rw [F2, F0]
          exact hadjJ3
        · obtain ⟨hj2, hadjj⟩ := hj
          interval_cases j
          · rfl
          · rw [F2, F1] at hadjj
            exact absurd (H.faceAdj_comm hadjj) hadj
    have hs := H.item22_one 2 4 (by norm_num) (by norm_num) F hinj htree
    apply hs
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, G0, G1, G2]
    norm_num

/-- **Key 10, mirror, at the value of Table 5.4**: `chf ≤ 16/3` at every length `≥ 11`. -/
theorem t54m_key10t (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀))
    (hT : c.T = Tree.tdxKeyT 10 true) : chf H c ≤ 16 / 3 :=
  t54m_key10t_cls H d₀ hn c hc hT (k10t_end9 H c hn hT)

/-- **Key 10 at the value of Table 5.4** (both orientations): `chf ≤ 16/3` at every length `≥ 11`. -/
theorem t54m_key10 (H : HK.HKData G) (d₀ : G.Dart) (hn : 11 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (c : Cluster H (H.ρ.face d₀)) (hc : c ∈ PiF H (H.ρ.face d₀)) (b : Bool)
    (hT : c.T = Tree.tdxKeyT 10 b) : chf H c ≤ 16 / 3 := by
  cases b
  · exact t54m_key10f H d₀ hn c hc hT
  · exact t54m_key10t H d₀ hn c hc hT

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.k10t_end9
#print axioms Erdos64.Planar.Top.T54M.t54m_key10t
#print axioms Erdos64.Planar.Top.T54M.t54m_key10
