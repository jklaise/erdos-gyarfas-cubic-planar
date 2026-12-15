/-
Erdős Problem 64 for cubic planar graphs: key 21, the faces before and after the path are not both 10-faces
(plain orientation), by a 16-cycle (agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MExt
public import Erdos64.Planar.Top.T54MK10E
public import Erdos64.Planar.HK.S4.MrowCompose

/-!
# Key 21: no two 10-flanks (plain)

Labels of `hk21`: `F0 = [3,1,0]`, `F1 = [3,5,4,2,1]`, `F2 = [5,6,4]`, path `0,1,2`. The face `X0` before the path
runs `6 → 5 → 3 → 0 → p → … → w → 6`, the face `Xk` after the path runs `q → 2 → 4 → 6 → w → …`. They meet only in
`6` and `w` (`lemma13` at 6). If both are 10-faces, the walk along `X0` with the block `w, 6, 5, 3` replaced by the arc
`w, …, q, 2` of `Xk` and then `1, 3` is a cycle of length `10 + 10 - 4 = 16` (R10D section 5; MROW2's
`HKData.blocks_false`): this contradicts `noU7`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Key 21, plain: if the face before the path is a 10-face, the face after the path is not.** -/
theorem k21f_not1010 (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (h11 : 11 ≤ H.ρ.faceLen f)
    (hT : c.T = Tree.tdxKeyT 21 false) (hX : H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) = 10) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 10 := by
  have hpl : c.T.path.length = 3 := by rw [hT]; decide
  rw [hpl]
  intro hY
  have hl : c.T.faces.length = 3 := by rw [hT]; decide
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
  have hU : H.ρ.fdart (c.dart ⟨1, m1⟩) 3 = (H.ρ.fdart c.d₀ 1).symm :=
    L72.path_dart_symm c 1 m1 3 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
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
  have hn1 : 1 ≤ H.ρ.faceLen f := by omega
  have hper : H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1 + 1) = c.d₀ := by
    have h := H.ρ.fdart_add_faceLen c.d₀ 0
    rw [c.face_d₀, H.ρ.fdart_zero, Nat.zero_add] at h
    rw [Nat.sub_add_cancel hn1]
    exact h
  have hD : H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm = c.d₀ := by
    rw [k10e_rot_fdart_symm H, hper]
  -- the rotations at the type vertices 0, 3, 5, 6, 2, 4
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
  have r6 : H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm = H.ρ.fdart (c.dart ⟨2, m2⟩) 1 :=
    k10e_rot_fdart_symm H _ 0
  have t2a : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 3) = H.ρ.fdart c.d₀ 2 := by
    have h := k10e_rot_fdart_symm H c.d₀ 1
    rw [← hU] at h
    exact h
  have t2b : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 2).symm = H.ρ.fdart (c.dart ⟨1, m1⟩) 3 :=
    k10e_rot_fdart_symm H _ 2
  have t4a : H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 2) = H.ρ.fdart (c.dart ⟨1, m1⟩) 2 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨1, m1⟩) 1
    rw [← hR] at h
    exact h
  have t4b : H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm = H.ρ.fdart (c.dart ⟨2, m2⟩) 2 :=
    k10e_rot_fdart_symm H _ 1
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
  have hE10 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) = 10 := by rw [← hXE]; exact hX
  have hEn : H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm ∉ H.exc :=
    H.normal_of_faceLen_le (by rw [hE10]; norm_num)
  -- the dart of `X0` into 6 (from `w`)
  have p9 : H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm (9 + 1) = (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm := by
    have h := H.ρ.fdart_add_faceLen (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 0
    rw [hE10, H.ρ.fdart_zero] at h
    exact h
  have hw : H.ρ.rot (H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) =
      (H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 9).symm := by
    have h1 : H.ρ.rot (H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 9).symm =
        (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm := by
      rw [k10e_rot_fdart_symm H, p9]
    have h2 : H.ρ.rot (H.ρ.rot (H.ρ.rot (H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 9).symm)) =
        H.ρ.rot (H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) := by rw [h1]
    rw [H.ρ.rot_rot_rot H.cubic] at h2
    exact h2.symm
  -- the walk along `Xk` from `E' = q → 2`
  have u0 : H.ρ.facePerm (H.ρ.fdart c.d₀ 2).symm = (H.ρ.fdart (c.dart ⟨1, m1⟩) 2).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← t2a, ← t2b, H.ρ.rot_rot_rot H.cubic]
  have u1 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨1, m1⟩) 2).symm = (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← t4a, ← t4b, H.ρ.rot_rot_rot H.cubic]
  have u2 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm =
      (H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 9).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← r6, hw]
  have g1 : H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1) = (H.ρ.fdart (c.dart ⟨1, m1⟩) 2).symm := by
    rw [H.ρ.fdart_succ _ 0, H.ρ.fdart_zero (H.ρ.fdart c.d₀ 2).symm, u0]
  have g2 : H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1 + 1) = (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm := by
    rw [H.ρ.fdart_succ _ (0 + 1), g1, u1]
  have g3 : H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1 + 1 + 1) =
      (H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 9).symm := by
    rw [H.ρ.fdart_succ _ (0 + 1 + 1), g2, u2]
  have hYE : H.ρ.nbr c.d₀ (3 - 1) = H.ρ.face (H.ρ.fdart c.d₀ 2).symm := by
    rw [← H.ρ.face_spoke c.d₀ _]
    show H.ρ.face (H.ρ.rot (H.ρ.fdart c.d₀ 2)) = _
    rw [H.ρ.face_rot]
  have hF10 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) = 10 := by rw [← hYE]; exact hY
  have hFn : H.ρ.face (H.ρ.fdart c.d₀ 2).symm ∉ H.exc := H.normal_of_faceLen_le (by rw [hF10]; norm_num)
  -- positions
  have v0 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 0 = H.ρ.fvert (c.dart ⟨2, m2⟩) 1 :=
    H.ρ.fvert_symm_zero _ 0
  have v2 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 2 = H.ρ.fvert (c.dart ⟨1, m1⟩) 0 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm (0 + 1)
    rw [f1] at h
    exact h.symm
  have v3 : H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 3 = H.ρ.fvert (c.dart ⟨0, m0⟩) 2 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm (0 + 1 + 1)
    rw [f2] at h
    exact h.symm
  have w1 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 1 = H.ρ.fvert c.d₀ 2 := H.ρ.fvert_symm_one _ 2
  have w3 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 3 = H.ρ.fvert (c.dart ⟨2, m2⟩) 1 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1 + 1)
    rw [g2] at h
    exact h.symm
  have w4 : H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm 4 = H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 9 := by
    have h := H.ρ.snd_fdart (H.ρ.fdart c.d₀ 2).symm (0 + 1 + 1 + 1)
    rw [g3] at h
    exact h.symm
  have hmemX : ∀ j, H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm j ∈
      H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) := fun j => H.ρ.fvert_mem_faceVerts_ex _ j
  have hmemY : ∀ j, H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm j ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) :=
    fun j => H.ρ.fvert_mem_faceVerts_ex _ j
  have modX : ∀ j, H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm (j + 10) =
      H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm j := fun j => H.ρ.fvert_add_len _ 10 hE10 j
  have modY : ∀ j, H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm (j + 10) = H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm j :=
    fun j => H.ρ.fvert_add_len _ 10 hF10 j
  -- `X0` and `Xk` are distinct and meet only in 6 and `w`
  have hXY : H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm ≠ H.ρ.face (H.ρ.fdart c.d₀ 2).symm := by
    have e : H.ρ.face (H.ρ.fdart c.d₀ 2).symm =
        H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm)) := by
      rw [hw, ← g3, H.ρ.face_fdart]
    rw [e]
    have h := H.ρ.face_rot_rot_ne_face_rot H.cubic (H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm)
      (H.faceCycle _)
    rw [H.ρ.rot_rot_rot H.cubic] at h
    exact h
  have h6Y : H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 0 ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) := by
    rw [v0, ← w3]
    exact hmemY 3
  have hinter : ∀ x, x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) →
      x ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) →
      x = H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 0 ∨
        x = H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 9 := by
    intro x hx hx'
    by_cases h0 : x = H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 0
    · exact Or.inl h0
    obtain ⟨hadj, he1, he2⟩ := H.lemma13 _ _ hXY (Or.inl hEn) x _ h0 hx (hmemX 0) hx' h6Y
    rcases Tree.rot_star3 H.ρ H.cubic (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm
      ⟨((H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm.fst, x), hadj.symm⟩ rfl with h | h | h
    · exfalso
      have hx1 : x = (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm.snd := congrArg (fun e : G.Dart => e.snd) h
      have hed : s(x, H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 0) =
          (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm.edge := by
        rw [hx1]
        exact Sym2.eq_swap
      rw [hed] at he2
      rcases (H.ρ.mem_faceEdges_iff _ _).1 he2 with h' | h'
      · exact hXY h'.symm
      · rw [SimpleGraph.Dart.symm_symm, H.ρ.face_fdart] at h'
        have h'' := congrArg H.ρ.faceLen h'
        rw [hF10, l2] at h''
        omega
    · exfalso
      rw [r6] at h
      have hx1 : x = (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).snd := congrArg (fun e : G.Dart => e.snd) h
      have hed : s(x, H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 0) =
          (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).edge := by
        rw [hx1, v0]
        exact Sym2.eq_swap
      rw [hed] at he1
      rcases (H.ρ.mem_faceEdges_iff _ _).1 he1 with h' | h'
      · rw [H.ρ.face_fdart] at h'
        have h'' := congrArg H.ρ.faceLen h'
        rw [hE10, l2] at h''
        omega
      · apply hXY
        rw [h', ← g2, H.ρ.face_fdart]
    · right
      rw [hw] at h
      exact congrArg (fun e : G.Dart => e.snd) h
  -- the type vertex 1 is off `X0` and off `Xk`; the type vertex 3 is off `Xk`
  have e1 : H.ρ.fvert (c.dart ⟨0, m0⟩) 1 = H.ρ.fvert c.d₀ 1 := by
    show (H.ρ.fdart (c.dart ⟨0, m0⟩) 1).fst = _
    rw [hP]
    exact H.ρ.snd_fdart c.d₀ 0
  have e0 : H.ρ.fvert (c.dart ⟨0, m0⟩) 2 = H.ρ.fvert c.d₀ 0 := by
    have h := H.ρ.snd_fdart (c.dart ⟨0, m0⟩) 1
    rw [hP] at h
    exact h.symm
  have off1X : H.ρ.fvert c.d₀ 1 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) := by
    rw [← e1]
    have hy : (H.ρ.fdart (c.dart ⟨0, m0⟩) 1).snd ∈
        H.ρ.faceVerts (H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm) := by
      rw [H.ρ.snd_fdart]
      have h := hmemX 3
      rw [v3] at h
      exact h
    refine not_mem_of_edge H _ hEn (H.ρ.fdart (c.dart ⟨0, m0⟩) 1) hy ?_ ?_
    · rw [H.ρ.face_fdart]
      intro h
      have h' := congrArg H.ρ.faceLen h
      rw [hE10, l0] at h'
      omega
    · rw [hP, SimpleGraph.Dart.symm_symm, H.ρ.face_fdart, c.face_d₀]
      intro h
      have h' := congrArg H.ρ.faceLen h
      rw [hE10] at h'
      omega
  have off1Y : H.ρ.fvert c.d₀ 1 ∉ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) := by
    refine not_mem_of_edge H _ hFn (H.ρ.fdart c.d₀ 1) ?_ ?_ ?_
    · rw [H.ρ.snd_fdart, ← w1]
      exact hmemY 1
    · rw [H.ρ.face_fdart, c.face_d₀]
      intro h
      have h' := congrArg H.ρ.faceLen h
      rw [hF10] at h'
      omega
    · rw [← hU, H.ρ.face_fdart]
      intro h
      have h' := congrArg H.ρ.faceLen h
      rw [hF10, l1] at h'
      omega
  have off3Y : H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 2 ∉
      H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) := by
    intro h
    rcases hinter _ (hmemX 2) h with h' | h'
    · exact ne_fvert _ 10 hE10 (by norm_num) (by norm_num) (by norm_num) h'
    · exact ne_fvert _ 10 hE10 (by norm_num) (by norm_num) (by norm_num) h'
  -- the block on `X0` from `w`: positions `w, 6, 5, 3`, replaced by the arc `w, …, q, 2` of `Xk` and `1, 3`
  have hDlen : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 9)) = 10 := by
    rw [H.ρ.face_fdart, hE10]
  have hWlen : ((List.range' 0 8).map (H.ρ.fvert (H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 4)) ++
      [H.ρ.fvert c.d₀ 1, H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 2]).length = 10 := by simp
  have harc : ∀ j, H.ρ.fvert (H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 4) j = H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm (j + 4) :=
    fun j => H.ρ.fvert_fdart _ 4 j
  have hbase : ∀ j, H.ρ.fvert (H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 9) j =
      H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm (j + 9) := fun j => H.ρ.fvert_fdart _ 9 j
  have hok : (FaceBlock.mk 0 4 ((List.range' 0 8).map (H.ρ.fvert (H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 4)) ++
      [H.ρ.fvert c.d₀ 1, H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 2])).OK H
      (H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 9) := by
    refine ⟨by norm_num, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · -- a path
      rw [isPath_iff_isChain, List.isChain_append]
      refine ⟨H.ρ.isChain_map_fvert_range' _ 0 8, ?_, ?_⟩
      · rw [List.isChain_cons_cons]
        refine ⟨?_, List.isChain_singleton _⟩
        -- `1` is adjacent to `3` (the dart `1 → 3` of `F1`)
        have h := (H.ρ.fdart (c.dart ⟨1, m1⟩) 4).adj
        have ea : (H.ρ.fdart (c.dart ⟨1, m1⟩) 4).fst = H.ρ.fvert c.d₀ 1 := by
          show (H.ρ.fdart (c.dart ⟨1, m1⟩) (3 + 1)).fst = _
          rw [show H.ρ.fdart (c.dart ⟨1, m1⟩) (3 + 1) = H.ρ.fdart (c.dart ⟨1, m1⟩) 4 from rfl]
          have h2 := H.ρ.snd_fdart (c.dart ⟨1, m1⟩) 3
          rw [hU] at h2
          exact h2.symm
        have eb : (H.ρ.fdart (c.dart ⟨1, m1⟩) 4).snd = H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 2 := by
          rw [H.ρ.snd_fdart, v2]
          have h2 := H.ρ.fvert_add_len (c.dart ⟨1, m1⟩) 5 l1 0
          exact h2
        rw [ea, eb] at h
        exact h
      · intro x hx y hy
        rw [RotationSystem.getLast?_map_range' _ (by norm_num)] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
        rw [← hx, ← hy, harc]
        show G.Adj (H.ρ.fvert (H.ρ.fdart c.d₀ 2).symm (0 + 8 - 1 + 4)) (H.ρ.fvert c.d₀ 1)
        rw [show 0 + 8 - 1 + 4 = 1 + 10 from rfl, modY, w1]
        exact (H.ρ.adj_fvert_succ c.d₀ 1).symm
    · -- no repeated vertex
      rw [List.nodup_append]
      refine ⟨H.ρ.nodup_map_fvert_range' _ (H.faceCycle _) (by rw [H.ρ.face_fdart, hF10]; norm_num), ?_, ?_⟩
      · rw [List.nodup_cons, List.mem_singleton]
        refine ⟨fun h => off1X (by rw [h]; exact hmemX 2), List.nodup_singleton _⟩
      · intro x hx y hy hxy
        rw [RotationSystem.mem_map_fvert_range'] at hx
        obtain ⟨j, -, -, rfl⟩ := hx
        have hjY : H.ρ.fvert (H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 4) j ∈
            H.ρ.faceVerts (H.ρ.face (H.ρ.fdart c.d₀ 2).symm) := by
          rw [harc]
          exact hmemY _
        rw [hxy] at hjY
        rcases List.mem_pair.1 hy with rfl | rfl
        · exact off1Y hjY
        · exact off3Y hjY
    · -- the head
      have hh : ((List.range' 0 8).map (H.ρ.fvert (H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 4)) ++
          [H.ρ.fvert c.d₀ 1, H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 2]).head? =
          some (H.ρ.fvert (H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 4) 0) := by
        simp only [List.head?_append, RotationSystem.head?_map_range' _ (show 0 < 8 by norm_num),
          Option.some_or]
      refine hh.trans (congrArg some ?_)
      rw [harc, hbase]
      exact w4
    · -- the last
      have hl' : ((List.range' 0 8).map (H.ρ.fvert (H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 4)) ++
          [H.ρ.fvert c.d₀ 1, H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 2]).getLast? =
          some (H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 2) := by
        simp
      refine hl'.trans (congrArg some ?_)
      rw [hbase]
      exact (modX 2).symm
    · -- the vertices of the replacement on `X0` lie in the block
      intro x hx hxX
      rw [H.ρ.face_fdart] at hxX
      rcases List.mem_append.1 hx with hx | hx
      · rw [RotationSystem.mem_map_fvert_range'] at hx
        obtain ⟨j, -, hj, rfl⟩ := hx
        rw [harc] at hxX ⊢
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · refine ⟨0, by norm_num, ?_⟩
          rw [hbase]
          exact w4
        · exfalso
          rcases hinter _ hxX (hmemY _) with h' | h'
          · rw [v0, ← w3] at h'
            exact absurd ((fvert_eq_iff_mod H _ _ _).1 h') (by rw [hF10]; omega)
          · rw [← w4] at h'
            exact absurd ((fvert_eq_iff_mod H _ _ _).1 h') (by rw [hF10]; omega)
      · rcases List.mem_pair.1 hx with rfl | rfl
        · exact absurd hxX off1X
        · refine ⟨3, by norm_num, ?_⟩
          rw [hbase]
          exact (modX 2).symm
  refine HK.S3.HKData.blocks_false H (H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 9)
    [FaceBlock.mk 0 4 ((List.range' 0 8).map (H.ρ.fvert (H.ρ.fdart (H.ρ.fdart c.d₀ 2).symm 4)) ++
      [H.ρ.fvert c.d₀ 1, H.ρ.fvert (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm 2])]
    (fun b hb => ?_) ?_ (List.pairwise_singleton _ _) 16 ?_ (by decide)
  · rw [List.mem_singleton] at hb
    rw [hb]
    exact hok
  · rw [hDlen]
    exact ⟨le_refl 0, show (0 : ℕ) + 4 ≤ 10 by norm_num⟩
  · rw [hDlen]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hWlen]
    norm_num

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.k21f_not1010
