/-
Erdős Problem 64 for cubic planar graphs: completeness of the arrangement model at |f| = 17 (agent ARRC,
2026-12-11), module 1: the type geometry behind the rules R-e and R-f of `validArr` for the clusters of keys 21
(class S35C) and 4 (class S353). The face walks are those of T54M's `T54MC21`, `T54MC21T`, `T54MX04` (copied); the
new part is `item22_two` at the type vertices `4` and `6` and the common edge of the two flanks at the common end.
-/
module

public import Erdos64.Planar.Top.T54MC21
public import Erdos64.Planar.Top.T54MC21T
public import Erdos64.Planar.Top.T54MX04

/-!
# Forced arcs and common ends of keys 21 and 4

For a cluster `c` of a face `f`, `X0 = nbr c.d₀ (|f| - 1)` is the face across the edge of `f` before the path and
`Xk = nbr c.d₀ (|P| - 1)` the face across the edge after the path.

* Key 21 (`hk21`: `F0 = [3,1,0]`, `F1 = [3,5,4,2,1]`, `F2 = [5,6,4]`, path `0,1,2`), plain (`k21f_geo`): the vertex
  `4` lies on `F1` (5), `F2` (3) and `Xk`, so `|Xk| + 8 ≠ 6 + 2 ^ m` (R-e, arc R of class 6); the common end `6`
  lies on `F2` (3), `X0`, `Xk`, so `X0` and `Xk` are adjacent and `|X0| + |Xk| + 3 ≠ 6 + 2 ^ m` (R-f).
* Key 21, mirror (`k21t_geo`, `hk21.mirror`: `F0 = [0,1,3]`, `F1 = [1,2,4,5,3]`, `F2 = [4,6,5]`, path `2,1,0`): the
  same with `X0` in the place of `Xk` for the arc.
* Key 4 (`hk04`: `F0 = [4,1,0]`, `F1 = [4,6,5,2,1]`, `F2 = [5,3,2]`, path `0,1,2,3`), plain (`k04f_geo`): the common
  end `6` lies on `F1` (5), `X0`, `Xk`, so `X0` and `Xk` are adjacent and `|X0| + |Xk| + 5 ≠ 6 + 2 ^ m` (R-f).
  Mirror (`k04t_geo`): the relabelling `rel_iso` (same `d₀`, same faces) and `k04f_geo`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.ARRC

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72 Erdos64.Planar.Top.T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Key 21, plain: the arc R and the common end.** -/
theorem k21f_geo (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hT : c.T = Tree.tdxKeyT 21 false) :
    (∀ m, 2 ≤ m → m ≤ 7 → H.ρ.faceLen (H.ρ.nbr c.d₀ 2) + 8 ≠ 6 + 2 ^ m) ∧
    H.FaceAdj (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) (H.ρ.nbr c.d₀ 2) ∧
    (∀ m, 2 ≤ m → m ≤ 7 →
      H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) + H.ρ.faceLen (H.ρ.nbr c.d₀ 2) + 3 ≠ 6 + 2 ^ m) := by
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
    L72.path_dart_symm c 0 m0 1 0 (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
  have hQ : H.ρ.fdart (c.dart ⟨1, m1⟩) 4 = (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).symm :=
    L72.tdart_symm c 1 0 m1 m0 4 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hR : H.ρ.fdart (c.dart ⟨2, m2⟩) 2 = (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm :=
    L72.tdart_symm c 2 1 m2 m1 2 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hU : H.ρ.fdart (c.dart ⟨1, m1⟩) 3 = (H.ρ.fdart c.d₀ 1).symm :=
    L72.path_dart_symm c 1 m1 3 1 (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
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
  have hn1 : 1 ≤ H.ρ.faceLen f := by
    have h := H.ρ.faceLen_pos c.d₀
    rw [c.face_d₀] at h
    omega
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
  -- the walk along `X0` from `6 → 5`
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
  -- the walk along `Xk` from `q → 2`
  have u0 : H.ρ.facePerm (H.ρ.fdart c.d₀ 2).symm = (H.ρ.fdart (c.dart ⟨1, m1⟩) 2).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← t2a, ← t2b, H.ρ.rot_rot_rot H.cubic]
  have u1 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨1, m1⟩) 2).symm = (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← t4a, ← t4b, H.ρ.rot_rot_rot H.cubic]
  have hXk : H.ρ.nbr c.d₀ 2 = H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm := by
    have e1 := H.ρ.face_facePerm (H.ρ.fdart c.d₀ 2).symm
    have e2 := H.ρ.face_facePerm (H.ρ.fdart (c.dart ⟨1, m1⟩) 2).symm
    rw [u0] at e1
    rw [u1] at e2
    show H.ρ.face (H.ρ.fdart c.d₀ 2).symm = _
    rw [← e1, e2]
  -- the vertex 4: faces `Xk`, `F2`, `F1`
  have g1 : ∀ m, 2 ≤ m → m ≤ 7 → H.ρ.faceLen (H.ρ.nbr c.d₀ 2) + 8 ≠ 6 + 2 ^ m := by
    intro m hm2 hm7 hsum
    have h := H.item22_two m hm2 hm7 (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm
    rw [t4b, t4a, H.ρ.face_fdart (c.dart ⟨2, m2⟩) 2, H.ρ.face_fdart (c.dart ⟨1, m1⟩) 2, l2, l1, ← hXk] at h
    omega
  -- the common end 6: faces `X0`, `F2`, `Xk`
  have hrr : H.ρ.rot (H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 1)) = (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm := by
    rw [← r6, H.ρ.rot_rot_rot H.cubic]
  have hadj : H.FaceAdj (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) (H.ρ.nbr c.d₀ 2) := by
    refine ⟨(H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 1)).edge, ?_, ?_⟩
    · have h := H.ρ.edge_mem_faceEdges_symm (H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 1))
      rw [← H.ρ.face_rot, hrr, ← hXE] at h
      exact h
    · have h := H.ρ.edge_mem_faceEdges (H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 1))
      rw [H.ρ.face_rot, ← hXk] at h
      exact h
  refine ⟨g1, hadj, ?_⟩
  intro m hm2 hm7 hsum
  have h := H.item22_two m hm2 hm7 (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm
  rw [r6, H.ρ.face_rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 1), H.ρ.face_fdart (c.dart ⟨2, m2⟩) 1, l2, ← hXE, ← hXk] at h
  omega

/-- **Key 21, mirror: the arc R (at `X0`) and the common end.** -/
theorem k21t_geo (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hT : c.T = Tree.tdxKeyT 21 true) :
    (∀ m, 2 ≤ m → m ≤ 7 → H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) + 8 ≠ 6 + 2 ^ m) ∧
    H.FaceAdj (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) (H.ρ.nbr c.d₀ 2) ∧
    (∀ m, 2 ≤ m → m ≤ 7 →
      H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) + H.ρ.faceLen (H.ρ.nbr c.d₀ 2) + 3 ≠ 6 + 2 ^ m) := by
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
  have hP : H.ρ.fdart (c.dart ⟨0, m0⟩) 0 = (H.ρ.fdart c.d₀ 1).symm :=
    L72.path_dart_symm c 0 m0 0 1 (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
  have hQ : H.ρ.fdart (c.dart ⟨1, m1⟩) 4 = (H.ρ.fdart (c.dart ⟨0, m0⟩) 1).symm :=
    L72.tdart_symm c 1 0 m1 m0 4 1 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hR : H.ρ.fdart (c.dart ⟨2, m2⟩) 2 = (H.ρ.fdart (c.dart ⟨1, m1⟩) 2).symm :=
    L72.tdart_symm c 2 1 m2 m1 2 2 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hV : H.ρ.fdart (c.dart ⟨1, m1⟩) 0 = (H.ρ.fdart c.d₀ 0).symm :=
    L72.path_dart_symm c 1 m1 0 0 (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
  have p0 : H.ρ.fdart (c.dart ⟨0, m0⟩) (2 + 1) = H.ρ.fdart (c.dart ⟨0, m0⟩) 0 := by
    have h := H.ρ.fdart_add_faceLen (c.dart ⟨0, m0⟩) 0
    rw [l0] at h
    exact h
  have p2 : H.ρ.fdart (c.dart ⟨2, m2⟩) (2 + 1) = H.ρ.fdart (c.dart ⟨2, m2⟩) 0 := by
    have h := H.ρ.fdart_add_faceLen (c.dart ⟨2, m2⟩) 0
    rw [l2] at h
    exact h
  have hn1 : 1 ≤ H.ρ.faceLen f := by
    have h := H.ρ.faceLen_pos c.d₀
    rw [c.face_d₀] at h
    omega
  have hper : H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1 + 1) = c.d₀ := by
    have h := H.ρ.fdart_add_faceLen c.d₀ 0
    rw [c.face_d₀, H.ρ.fdart_zero, Nat.zero_add] at h
    rw [Nat.sub_add_cancel hn1]
    exact h
  have hD : H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm = c.d₀ := by
    rw [k10e_rot_fdart_symm H, hper]
  -- the rotations at the type vertices 0, 3, 5 (the face after the path) and 4, 2 (the face before)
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
  have r6 : H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm = H.ρ.fdart (c.dart ⟨2, m2⟩) 1 :=
    k10e_rot_fdart_symm H _ 0
  have q4a : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm = H.ρ.fdart (c.dart ⟨1, m1⟩) 2 :=
    k10e_rot_fdart_symm H _ 1
  have q4b : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 2) = H.ρ.fdart (c.dart ⟨2, m2⟩) 0 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨2, m2⟩) 2
    rw [hR, SimpleGraph.Dart.symm_symm, p2] at h
    exact h
  have q2a : H.ρ.rot c.d₀ = H.ρ.fdart (c.dart ⟨1, m1⟩) 1 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨1, m1⟩) 0
    rw [hV, SimpleGraph.Dart.symm_symm, H.ρ.fdart_zero c.d₀] at h
    exact h
  -- the walk along `Xk` from `q → 0`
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
  have hXk : H.ρ.nbr c.d₀ 2 = H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 1).symm := by
    show H.ρ.face (H.ρ.fdart c.d₀ 2).symm = _
    rw [← f3, H.ρ.face_fdart]
  -- the walk along `X0` from `6 → 4`
  have k1s : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm = (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← q4b, ← q4a, H.ρ.rot_rot_rot H.cubic]
  have k2s : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm = (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← q2a]
    have h : H.ρ.rot (H.ρ.rot (H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm)) =
        H.ρ.rot (H.ρ.rot c.d₀) := by rw [hD]
    rw [H.ρ.rot_rot_rot H.cubic] at h
    exact h.symm
  have k1 : H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm (0 + 1) = (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm := by
    rw [H.ρ.fdart_succ _ 0, H.ρ.fdart_zero (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm, k1s]
  have k2 : H.ρ.fdart (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm (0 + 1 + 1) =
      (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    rw [H.ρ.fdart_succ _ (0 + 1), k1, k2s]
  have hXE : H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) = H.ρ.face (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm := by
    rw [← H.ρ.face_spoke c.d₀ _]
    show H.ρ.face (H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1))) = _
    rw [H.ρ.face_rot, ← k2, H.ρ.face_fdart]
  have hX1 : H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) = H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm := by
    rw [hXE, ← k1, H.ρ.face_fdart]
  -- the vertex 4: faces `X0`, `F1`, `F2`
  have g1 : ∀ m, 2 ≤ m → m ≤ 7 → H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) + 8 ≠ 6 + 2 ^ m := by
    intro m hm2 hm7 hsum
    have h := H.item22_two m hm2 hm7 (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm
    rw [q4a, q4b, H.ρ.face_fdart (c.dart ⟨1, m1⟩) 2, H.ρ.face_fdart (c.dart ⟨2, m2⟩) 0, l1, l2, ← hX1] at h
    omega
  -- the common end 6: faces `X0`, `F2`, `Xk`
  have hrr : H.ρ.rot (H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 1)) = (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm := by
    rw [← r6, H.ρ.rot_rot_rot H.cubic]
  have hadj : H.FaceAdj (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) (H.ρ.nbr c.d₀ 2) := by
    refine ⟨(H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 1)).edge, ?_, ?_⟩
    · have h := H.ρ.edge_mem_faceEdges_symm (H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 1))
      rw [← H.ρ.face_rot, hrr, ← hXE] at h
      exact h
    · have h := H.ρ.edge_mem_faceEdges (H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 1))
      rw [H.ρ.face_rot, ← hXk] at h
      exact h
  refine ⟨g1, hadj, ?_⟩
  intro m hm2 hm7 hsum
  have h := H.item22_two m hm2 hm7 (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm
  rw [r6, H.ρ.face_rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 1), H.ρ.face_fdart (c.dart ⟨2, m2⟩) 1, l2, ← hXE, ← hXk] at h
  omega

/-- **Key 4, plain: the common end.** The faces `X0` (before the path) and `Xk` (after it) share the third edge at
the type vertex `6`, whose third face is `F1` (a 5-face). -/
theorem k04f_geo (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hT : c.T = Tree.tdxKeyT 4 false) :
    H.FaceAdj (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) (H.ρ.nbr c.d₀ 3) ∧
    (∀ m, 2 ≤ m → m ≤ 7 →
      H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) + H.ρ.faceLen (H.ρ.nbr c.d₀ 3) + 5 ≠ 6 + 2 ^ m) := by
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
    L72.path_dart_symm c 0 m0 1 0 (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
  have hQ : H.ρ.fdart (c.dart ⟨1, m1⟩) 4 = (H.ρ.fdart (c.dart ⟨0, m0⟩) 0).symm :=
    L72.tdart_symm c 1 0 m1 m0 4 0 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
  have hS : H.ρ.fdart (c.dart ⟨2, m2⟩) 1 = (H.ρ.fdart c.d₀ 2).symm :=
    L72.path_dart_symm c 2 m2 1 2 (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)
  have hT2 : H.ρ.fdart (c.dart ⟨2, m2⟩) 2 = (H.ρ.fdart (c.dart ⟨1, m1⟩) 2).symm :=
    L72.tdart_symm c 2 1 m2 m1 2 2 (by omega) (by rw [hT]; decide) (by rw [hT]; decide)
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
  have hn1 : 1 ≤ H.ρ.faceLen f := by
    have h := H.ρ.faceLen_pos c.d₀
    rw [c.face_d₀] at h
    omega
  have hper : H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1 + 1) = c.d₀ := by
    have h := H.ρ.fdart_add_faceLen c.d₀ 0
    rw [c.face_d₀, H.ρ.fdart_zero, Nat.zero_add] at h
    rw [Nat.sub_add_cancel hn1]
    exact h
  have hD : H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm = c.d₀ := by
    rw [k10e_rot_fdart_symm H, hper]
  -- the rotations at the type vertices 0 and 4 (the face before the path)
  have r0 : H.ρ.rot c.d₀ = H.ρ.fdart (c.dart ⟨0, m0⟩) 2 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨0, m0⟩) 1
    rw [hP, SimpleGraph.Dart.symm_symm] at h
    exact h
  have r4a : H.ρ.rot (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm = H.ρ.fdart (c.dart ⟨0, m0⟩) 0 := by
    rw [k10e_rot_fdart_symm H, p0]
  have r4b : H.ρ.rot (H.ρ.fdart (c.dart ⟨0, m0⟩) 0) = H.ρ.fdart (c.dart ⟨1, m1⟩) 0 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨1, m1⟩) 4
    rw [hQ, SimpleGraph.Dart.symm_symm, p1] at h
    exact h
  have rr0 : H.ρ.rot (H.ρ.rot c.d₀) = (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm := by
    have h : H.ρ.rot (H.ρ.rot (H.ρ.rot (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm)) =
        H.ρ.rot (H.ρ.rot c.d₀) := by rw [hD]
    rw [H.ρ.rot_rot_rot H.cubic] at h
    exact h.symm
  -- the walk along `X0` from `6 → 4`
  have s1 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm = (H.ρ.fdart (c.dart ⟨0, m0⟩) 2).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← r4b, ← r4a, H.ρ.rot_rot_rot H.cubic]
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
  -- the rotations at the type vertices 3 and 5 (the face after the path)
  have w3a : H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 1) = H.ρ.fdart c.d₀ 3 := by
    have h := k10e_rot_fdart_symm H c.d₀ 2
    rw [← hS] at h
    exact h
  have w3b : H.ρ.rot (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm = H.ρ.fdart (c.dart ⟨2, m2⟩) 1 :=
    k10e_rot_fdart_symm H _ 0
  have w5a : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 2) = H.ρ.fdart (c.dart ⟨2, m2⟩) 0 := by
    have h := k10e_rot_fdart_symm H (c.dart ⟨2, m2⟩) 2
    rw [hT2, SimpleGraph.Dart.symm_symm, p2] at h
    exact h
  have w5b : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm = H.ρ.fdart (c.dart ⟨1, m1⟩) 2 :=
    k10e_rot_fdart_symm H _ 1
  -- the walk along `Xk` from `q → 3`
  have v1 : H.ρ.facePerm (H.ρ.fdart c.d₀ 3).symm = (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← w3a, ← w3b, H.ρ.rot_rot_rot H.cubic]
  have v2 : H.ρ.facePerm (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm = (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm := by
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm, ← w5a, ← w5b, H.ρ.rot_rot_rot H.cubic]
  have hXk : H.ρ.nbr c.d₀ 3 = H.ρ.face (H.ρ.fdart (c.dart ⟨1, m1⟩) 1).symm := by
    have e1 := H.ρ.face_facePerm (H.ρ.fdart c.d₀ 3).symm
    have e2 := H.ρ.face_facePerm (H.ρ.fdart (c.dart ⟨2, m2⟩) 0).symm
    rw [v1] at e1
    rw [v2] at e2
    show H.ρ.face (H.ρ.fdart c.d₀ 3).symm = _
    rw [← e1, e2]
  -- the common end 6: faces `X0`, `F1`, `Xk`
  have r6 : H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm = H.ρ.fdart (c.dart ⟨1, m1⟩) 1 :=
    k10e_rot_fdart_symm H _ 0
  have hrr : H.ρ.rot (H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 1)) = (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm := by
    rw [← r6, H.ρ.rot_rot_rot H.cubic]
  have hadj : H.FaceAdj (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) (H.ρ.nbr c.d₀ 3) := by
    refine ⟨(H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 1)).edge, ?_, ?_⟩
    · have h := H.ρ.edge_mem_faceEdges_symm (H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 1))
      rw [← H.ρ.face_rot, hrr, ← hXE] at h
      exact h
    · have h := H.ρ.edge_mem_faceEdges (H.ρ.rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 1))
      rw [H.ρ.face_rot, ← hXk] at h
      exact h
  refine ⟨hadj, ?_⟩
  intro m hm2 hm7 hsum
  have h := H.item22_two m hm2 hm7 (H.ρ.fdart (c.dart ⟨1, m1⟩) 0).symm
  rw [r6, H.ρ.face_rot (H.ρ.fdart (c.dart ⟨1, m1⟩) 1), H.ρ.face_fdart (c.dart ⟨1, m1⟩) 1, l1, ← hXE, ← hXk] at h
  omega

/-- **Key 4, mirror: the common end** (through the relabelling of `hk04.mirror` as `hk04`: same `d₀`, same faces). -/
theorem k04t_geo (H : HK.HKData G) {f : H.ρ.Face} (c : Cluster H f) (hc : c ∈ PiF H f)
    (hT : c.T = Tree.tdxKeyT 4 true) :
    H.FaceAdj (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) (H.ρ.nbr c.d₀ 3) ∧
    (∀ m, 2 ≤ m → m ≤ 7 →
      H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) + H.ρ.faceLen (H.ρ.nbr c.d₀ 3) + 5 ≠ 6 + 2 ^ m) := by
  obtain ⟨c', hT', hd, -⟩ := rel_iso H c hc (Tree.tdxKeyT 4 false) (tdx_keyT_mem_f (by norm_num) (by norm_num))
    [3, 2, 1, 0, 5, 4, 6] [2, 1, 0] [2, 2, 2]
    (by rw [hT]; decide +kernel) (by rw [hT]; decide +kernel) (by rw [hT]; decide +kernel)
    (by rw [hT]; decide +kernel) (by rw [hT]; decide +kernel) (by rw [hT]; decide +kernel)
  have h := k04f_geo H c' hT'
  rw [hd] at h
  exact h

end Erdos64.Planar.Top.ARRC

end

#print axioms Erdos64.Planar.Top.ARRC.k21f_geo
#print axioms Erdos64.Planar.Top.ARRC.k21t_geo
#print axioms Erdos64.Planar.Top.ARRC.k04f_geo
#print axioms Erdos64.Planar.Top.ARRC.k04t_geo
