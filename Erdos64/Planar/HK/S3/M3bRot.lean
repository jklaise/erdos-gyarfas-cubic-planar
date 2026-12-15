/-
Erdős Problem 64 for cubic planar graphs: darts and vertices of a link into `f` (M-3 (b), agent M3).
-/
module

public import Erdos64.Planar.HK.S3.M3bAttr
public import Erdos64.Planar.HK.S3.ConstructCluster

/-!
# The link at a vertex of `f`: darts and vertices

Let `d` be a dart of `f` and `u = d.fst`. The dart `rot d` goes from `u` to the vertex `v` off `f`. The link
`lnk H (rot d).symm` into `f` at `u` has its sender at the dart `m3bD H d = rot (rot (rot d).symm)` (a dart at `v`).
The closure path runs forward on `f` from `m3bS H d = (rot (rot d)).symm`, the dart of `f` that ends at `u`.

* `m3b_spoke0_snd`: the spoke at the vertex `0` of the sender ends at `u`.
* `m3b_x`: position `3` of the face across the edge `0` of the sender is `x`, the predecessor of `u` on `f`.
* `m3b_y`: position `4` of the face across the last edge of the sender is `y = d.snd`, when that face has length `6`.
* `m3bS_fvert0/1/2`: the path `x, u, y` on `f`.
* `m3b_ne_self`, `m3b_ne_ed`: the sender and the faces across its edges are not `f` when the sender is
  vertex-disjoint from `f`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The dart of the sender of the link into `face d` at `d.fst`. -/
def m3bD (H : HK.HKData G) (d : G.Dart) : G.Dart := H.ρ.rot (H.ρ.rot (H.ρ.rot d).symm)

/-- The start dart of the closure path: the dart of `face d` that ends at `d.fst`. -/
def m3bS (H : HK.HKData G) (d : G.Dart) : G.Dart := (H.ρ.rot (H.ρ.rot d)).symm

section Rot

variable (H : HK.HKData G) (d : G.Dart)

theorem m3b_rot_D : H.ρ.rot (m3bD H d) = (H.ρ.rot d).symm :=
  H.ρ.rot_rot_rot H.cubic _

theorem m3b_spoke0 : H.ρ.spoke (m3bD H d) 0 = (H.ρ.rot d).symm :=
  m3b_rot_D H d

theorem m3b_spoke0_snd : (H.ρ.spoke (m3bD H d) 0).snd = d.fst := by
  rw [m3b_spoke0]
  exact H.ρ.fst_rot d

theorem m3b_fdart_fdart (X : G.Dart) (a b : ℕ) : H.ρ.fdart (H.ρ.fdart X a) b = H.ρ.fdart X (b + a) := by
  unfold RotationSystem.fdart
  rw [Function.iterate_add_apply]

/-- Position `3` of the face across the edge `0` of the sender is `x = (rot (rot d)).snd`. -/
theorem m3b_x : H.ρ.fvert (H.ρ.fdart (m3bD H d) 0).symm 3 = (H.ρ.rot (H.ρ.rot d)).snd := by
  have h1 : H.ρ.fdart (H.ρ.fdart (m3bD H d) 0).symm 1 = (H.ρ.rot d).symm := by
    have e : H.ρ.fdart (H.ρ.fdart (m3bD H d) 0).symm 1 =
        H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart (m3bD H d) 0).symm 0) := H.ρ.fdart_succ _ 0
    rw [e]
    show H.ρ.facePerm (m3bD H d).symm = (H.ρ.rot d).symm
    rw [H.ρ.facePerm_symm_apply]
    exact m3b_rot_D H d
  have h2 : H.ρ.fdart (H.ρ.fdart (m3bD H d) 0).symm 2 = H.ρ.rot (H.ρ.rot d) := by
    have e : H.ρ.fdart (H.ρ.fdart (m3bD H d) 0).symm 2 =
        H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart (m3bD H d) 0).symm 1) := H.ρ.fdart_succ _ 1
    rw [e, h1, H.ρ.facePerm_symm_apply]
  have e3 : H.ρ.fdart (H.ρ.fdart (m3bD H d) 0).symm 3 =
      H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart (m3bD H d) 0).symm 2) := H.ρ.fdart_succ _ 2
  show (H.ρ.fdart (H.ρ.fdart (m3bD H d) 0).symm 3).fst = (H.ρ.rot (H.ρ.rot d)).snd
  rw [e3, H.ρ.fst_facePerm, h2]

/-- Position `4` of the face across the last edge `k` of the sender (length `k + 1`) is `y = d.snd`, when that
face has length `6`. -/
theorem m3b_y {k : ℕ} (hL : H.ρ.faceLen (H.ρ.face (m3bD H d)) = k + 1)
    (h6 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart (m3bD H d) k).symm) = 6) :
    H.ρ.fvert (H.ρ.fdart (m3bD H d) k).symm 4 = d.snd := by
  have h66 : H.ρ.fdart (H.ρ.fdart (m3bD H d) k).symm 6 = (H.ρ.fdart (m3bD H d) k).symm := by
    have h := H.ρ.fdart_faceLen (H.ρ.fdart (m3bD H d) k).symm
    rw [h6] at h
    exact h
  have e1 : H.ρ.fdart (m3bD H d) (k + 1) = m3bD H d := by
    have h := H.ρ.fdart_faceLen (m3bD H d)
    rw [hL] at h
    exact h
  have e2 : H.ρ.fdart (m3bD H d) (k + 1) = H.ρ.facePerm (H.ρ.fdart (m3bD H d) k) :=
    H.ρ.fdart_succ _ k
  have e3 : H.ρ.rot (H.ρ.fdart (m3bD H d) k).symm = m3bD H d := by
    rw [← H.ρ.facePerm_apply, ← e2]
    exact e1
  have hsp : H.ρ.rot (H.ρ.rot d).symm = (H.ρ.fdart (m3bD H d) k).symm := by
    calc H.ρ.rot (H.ρ.rot d).symm = H.ρ.rot (H.ρ.rot (m3bD H d)) := by rw [m3b_rot_D]
      _ = H.ρ.rot (H.ρ.rot (H.ρ.rot (H.ρ.fdart (m3bD H d) k).symm)) := by rw [e3]
      _ = (H.ρ.fdart (m3bD H d) k).symm := H.ρ.rot_rot_rot H.cubic _
  have h5 : H.ρ.fdart (H.ρ.fdart (m3bD H d) k).symm 5 = H.ρ.rot d := by
    apply H.ρ.facePerm.injective
    have e5 : H.ρ.fdart (H.ρ.fdart (m3bD H d) k).symm 6 =
        H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart (m3bD H d) k).symm 5) := H.ρ.fdart_succ _ 5
    rw [← e5, h66, H.ρ.facePerm_apply, hsp]
  have h4 : H.ρ.fdart (H.ρ.fdart (m3bD H d) k).symm 4 = d.symm := by
    apply H.ρ.facePerm.injective
    have e4 : H.ρ.fdart (H.ρ.fdart (m3bD H d) k).symm 5 =
        H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart (m3bD H d) k).symm 4) := H.ρ.fdart_succ _ 4
    rw [← e4, h5, H.ρ.facePerm_symm_apply]
  have h4' := congrArg (fun x : G.Dart => x.fst) h4
  exact h4'

/-! ### The path `x, u, y` on `f` -/

theorem m3bS_face : H.ρ.face (m3bS H d) = H.ρ.face d :=
  H.ρ.face_rot_rot_symm H.cubic d

theorem m3bS_fvert0 : H.ρ.fvert (m3bS H d) 0 = (H.ρ.rot (H.ρ.rot d)).snd := rfl

theorem m3bS_fdart1 : H.ρ.fdart (m3bS H d) 1 = d := by
  have e : H.ρ.fdart (m3bS H d) 1 = H.ρ.facePerm (H.ρ.fdart (m3bS H d) 0) := H.ρ.fdart_succ _ 0
  rw [e]
  show H.ρ.facePerm (H.ρ.rot (H.ρ.rot d)).symm = d
  rw [H.ρ.facePerm_symm_apply]
  exact H.ρ.rot_rot_rot H.cubic d

theorem m3bS_fvert1 : H.ρ.fvert (m3bS H d) 1 = d.fst := by
  show (H.ρ.fdart (m3bS H d) 1).fst = d.fst
  rw [m3bS_fdart1]

theorem m3bS_fvert2 : H.ρ.fvert (m3bS H d) 2 = d.snd := by
  have e : H.ρ.fdart (m3bS H d) 2 = H.ρ.facePerm (H.ρ.fdart (m3bS H d) 1) := H.ρ.fdart_succ _ 1
  show (H.ρ.fdart (m3bS H d) 2).fst = d.snd
  rw [e, H.ρ.fst_facePerm, m3bS_fdart1]

end Rot

/-! ### No face of the closure is `f` -/

theorem m3b_ne_self {H : HK.HKData G} {D : G.Dart} {f : H.ρ.Face}
    (hdisj : Disjoint (H.ρ.faceVerts (H.ρ.face D)) (H.ρ.faceVerts f)) : H.ρ.face D ≠ f := by
  intro h
  have h1 := H.ρ.fst_mem_faceVerts D
  have h2 := H.ρ.fst_mem_faceVerts D
  rw [h] at h2
  exact Finset.disjoint_left.1 hdisj h1 h2

theorem m3b_ne_ed {H : HK.HKData G} {D : G.Dart} {f : H.ρ.Face}
    (hdisj : Disjoint (H.ρ.faceVerts (H.ρ.face D)) (H.ρ.faceVerts f)) (k : ℕ) :
    H.ρ.face (H.ρ.fdart D k).symm ≠ f := by
  intro h
  have h1 : (H.ρ.fdart D k).snd ∈ H.ρ.faceVerts (H.ρ.face D) := by
    have h0 := H.ρ.snd_mem_faceVerts (H.ρ.fdart D k)
    rw [H.ρ.face_fdart] at h0
    exact h0
  have h2 : (H.ρ.fdart D k).snd ∈ H.ρ.faceVerts f := by
    rw [← h]
    exact H.ρ.fst_mem_faceVerts (H.ρ.fdart D k).symm
  exact Finset.disjoint_left.1 hdisj h1 h2

/-! ### The face of length `3`: period -/

theorem m3b_fdart3 (H : HK.HKData G) (D : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face D) = 3) :
    H.ρ.fdart D 3 = D := by
  have h := H.ρ.fdart_faceLen D
  rw [h3] at h
  exact h

theorem m3b_fdart21 (H : HK.HKData G) (D : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face D) = 3) :
    H.ρ.fdart (H.ρ.fdart D 2) 1 = D := by
  have e : H.ρ.fdart (H.ρ.fdart D 2) 1 = H.ρ.fdart D 3 := m3b_fdart_fdart H D 2 1
  rw [e]
  exact m3b_fdart3 H D h3

theorem m3b_fdart22 (H : HK.HKData G) (D : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face D) = 3) :
    H.ρ.fdart (H.ρ.fdart D 2) 2 = H.ρ.fdart D 1 := by
  have e1 : H.ρ.fdart (H.ρ.fdart D 2) 2 = H.ρ.fdart D 4 := m3b_fdart_fdart H D 2 2
  have e2 : H.ρ.fdart (H.ρ.fdart D 3) 1 = H.ρ.fdart D 4 := m3b_fdart_fdart H D 3 1
  rw [e1, ← e2, m3b_fdart3 H D h3]

#print axioms m3b_x
#print axioms m3b_y
#print axioms m3bS_fvert2

end Erdos64.Planar.HK.S3.Tree
