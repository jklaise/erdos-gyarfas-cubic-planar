/-
Erdős Problem 64 for cubic planar graphs: the faces around the configuration S666 (facts H4–H9
of `BLUEPRINT_HK_S2_2026-11-29.md`, Part 0 F4 and the setup S666; track H2b1).
-/
module

public import Erdos64.Planar.HK.S2.Setup666
public import Erdos64.Planar.HK.S2.Base

/-!
# The faces around the configuration S666

Let `H : HK.HKData G` and `d₀` with `Conf H d₀`. Write `f = face d₀`, `f_j = nbr d₀ j`,
`g_j = nbr (ed j) 2` (across the edge `y_j p^j_1`) and `h_j = nbr (ed j) 3` (across the edge
`p^j_1 p^j_2`). The labels of `W` are `x_j = fvert d₀ j`, `y_j = (spoke d₀ j).snd`,
`p^j_k = fvert (ed j) (3 + k)`.

This file proves the identities that name the three faces at each labelled vertex, and the
closure fact: a face containing a labelled vertex is one of the ten faces `Fc`, with the table
`fa`. Indices of `d₀`-quantities are taken as natural numbers; periodicity `· + 3` comes from the
3-face `f`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S2

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Periodicity and the rotation identities -/

theorem fdart_add_three {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) (j : ℕ) :
    H.ρ.fdart d₀ (j + 3) = H.ρ.fdart d₀ j := by
  have h := H.ρ.fdart_add_faceLen d₀ j
  rw [hS.len3] at h
  exact h

theorem ed_add_three {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) (j : ℕ) :
    ed H d₀ (j + 3) = ed H d₀ j := by
  unfold ed
  rw [fdart_add_three hS]

theorem spoke_add_three {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) (j : ℕ) :
    H.ρ.spoke d₀ (j + 3) = H.ρ.spoke d₀ j := by
  unfold RotationSystem.spoke
  rw [fdart_add_three hS]

theorem nbr_add_three {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) (j : ℕ) :
    H.ρ.nbr d₀ (j + 3) = H.ρ.nbr d₀ j := by
  unfold RotationSystem.nbr
  rw [fdart_add_three hS]

/-- The rotation of the dart before `fdart d₀ (j+1)`, twice, is the reverse of `fdart d₀ j`. -/
theorem rot_rot_fdart_succ (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    H.ρ.rot (H.ρ.rot (H.ρ.fdart d₀ (j + 1))) = (H.ρ.fdart d₀ j).symm := by
  have h : H.ρ.rot (H.ρ.fdart d₀ j).symm = H.ρ.fdart d₀ (j + 1) := by
    rw [H.ρ.fdart_succ, RotationSystem.facePerm_apply]
  rw [← h, H.ρ.rot_rot_rot H.cubic]

/-- The face of the reverse of `fdart d₀ j` shifts by one under `rot`. -/
theorem rot_fdart_symm (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    H.ρ.rot (H.ρ.fdart d₀ j).symm = H.ρ.fdart d₀ (j + 1) := by
  rw [H.ρ.fdart_succ, RotationSystem.facePerm_apply]

/-- The second face at `fvert d₀ j` is the neighbour `nbr d₀ j`. -/
theorem face_rot_fdart (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    H.ρ.face (H.ρ.rot (H.ρ.fdart d₀ j)) = H.ρ.nbr d₀ j := by
  rw [RotationSystem.face_rot]
  rfl

/-- The third face at `fvert d₀ j` is `nbr d₀ (j + 2)`. -/
theorem face_rot_rot_fdart {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) (j : ℕ) :
    H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.fdart d₀ j))) = H.ρ.nbr d₀ (j + 2) := by
  have h := rot_rot_fdart_succ H d₀ (j + 2)
  rw [show j + 2 + 1 = j + 3 by omega, fdart_add_three hS] at h
  rw [h]
  rfl

/-! ### The faces at the `y`-vertices `y_j = (spoke d₀ j).snd` -/

/-- The reverse of the spoke at `j` lies on the face `nbr d₀ (j + 2)`. -/
theorem face_spoke_symm_eq {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) (j : ℕ) :
    H.ρ.face (H.ρ.spoke d₀ j).symm = H.ρ.nbr d₀ (j + 2) := by
  have h := face_spoke_symm H d₀ (j + 2)
  rw [show j + 2 + 1 = j + 3 by omega, spoke_add_three hS] at h
  exact h

/-- The rotation of the reverse of the spoke at `j` is the dart `fdart (ed j) 2`. -/
theorem rot_spoke_symm_eq (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    H.ρ.rot (H.ρ.spoke d₀ j).symm = H.ρ.fdart (ed H d₀ j) 2 := by
  have h1 : H.ρ.facePerm (H.ρ.fdart (ed H d₀ j) 1) = H.ρ.fdart (ed H d₀ j) 2 :=
    (H.ρ.fdart_succ _ 1).symm
  rw [fdart_ed_one] at h1
  rw [← h1, RotationSystem.facePerm_apply]

/-- The third face at `y_j` is `g_j`. -/
theorem face_rot_rot_spoke_symm (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d₀ j).symm)) = H.ρ.nbr (ed H d₀ j) 2 := by
  rw [rot_spoke_symm_eq H d₀ j, RotationSystem.face_rot]
  rfl

/-! ### The faces at the `p`-vertices -/

/-- The dart `fdart (ed j) 5` is the reverse of the spoke at `j + 1` (this uses the length `6`
of the face of `ed j`). -/
theorem fdart_ed_five_eq {H : HK.HKData G} {d₀ : G.Dart} (j : ℕ)
    (hlen : H.ρ.faceLen (H.ρ.face (ed H d₀ j)) = 6) :
    H.ρ.fdart (ed H d₀ j) 5 = (H.ρ.spoke d₀ (j + 1)).symm := by
  have h6 : H.ρ.fdart (ed H d₀ j) 6 = ed H d₀ j := by
    have h := H.ρ.fdart_add_faceLen (ed H d₀ j) 0
    rw [hlen, zero_add] at h
    exact h
  apply H.ρ.facePerm.injective
  have hL : H.ρ.facePerm (H.ρ.fdart (ed H d₀ j) 5) = ed H d₀ j := by
    rw [← H.ρ.fdart_succ]
    exact h6
  have hR : H.ρ.facePerm (H.ρ.spoke d₀ (j + 1)).symm = ed H d₀ j := by
    rw [RotationSystem.facePerm_apply, Dart.symm_symm, rot_spoke_succ H d₀ j]
    rfl
  rw [hL, hR]

/-- The face across `p^j_2 y_{j+1}` is `g_{j+1}`. -/
theorem nbr_ed_four {H : HK.HKData G} {d₀ : G.Dart} (j : ℕ)
    (hlen : H.ρ.faceLen (H.ρ.face (ed H d₀ j)) = 6) :
    H.ρ.nbr (ed H d₀ j) 4 = H.ρ.nbr (ed H d₀ (j + 1)) 2 := by
  -- `E = (fdart (ed j) 4).symm` satisfies `rot E = fdart (ed j) 5 = (spoke (j+1)).symm`
  have hrot : H.ρ.rot (H.ρ.fdart (ed H d₀ j) 4).symm = H.ρ.fdart (ed H d₀ j) 5 :=
    rot_fdart_symm H (ed H d₀ j) 4
  rw [fdart_ed_five_eq j hlen] at hrot
  -- `E = rot (rot (spoke (j+1)).symm)`
  have hE : (H.ρ.fdart (ed H d₀ j) 4).symm =
      H.ρ.rot (H.ρ.rot (H.ρ.spoke d₀ (j + 1)).symm) := by
    rw [← hrot, H.ρ.rot_rot_rot H.cubic]
  unfold RotationSystem.nbr
  rw [hE, face_rot_rot_spoke_symm]
  rfl


/-! ### The named faces and the three faces at each labelled vertex -/

/-- `g_j = nbr (ed j) 2`: the face across the edge `y_j p^j_1`, the third face at `y_j`. -/
def gFace (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) : H.ρ.Face := H.ρ.nbr (ed H d₀ j) 2

/-- `h_j = nbr (ed j) 3`: the face across the edge `p^j_1 p^j_2`. -/
def hFace (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) : H.ρ.Face := H.ρ.nbr (ed H d₀ j) 3

/-- The reverse of the spoke at `j` lies on `nbr d₀ j` after one `rot`. -/
theorem face_rot_spoke_symm (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    H.ρ.face (H.ρ.rot (H.ρ.spoke d₀ j).symm) = H.ρ.nbr d₀ j := by
  rw [RotationSystem.face_rot, Dart.symm_symm]
  exact H.ρ.face_spoke d₀ j

/-- The faces at `p^j_1`: `f_j` on `fdart (ed j) 3`, `h_j` after one `rot`, `g_j` after two. -/
theorem face_fdart_ed_three (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    H.ρ.face (H.ρ.fdart (ed H d₀ j) 3) = H.ρ.nbr d₀ j := by
  rw [H.ρ.face_fdart (ed H d₀ j) 3]
  rfl

theorem face_rot_fdart_ed_three (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    H.ρ.face (H.ρ.rot (H.ρ.fdart (ed H d₀ j) 3)) = hFace H d₀ j := by
  rw [RotationSystem.face_rot]
  rfl

theorem face_rot_rot_fdart_ed_three (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.fdart (ed H d₀ j) 3))) = gFace H d₀ j := by
  have h : H.ρ.rot (H.ρ.fdart (ed H d₀ j) 2).symm = H.ρ.fdart (ed H d₀ j) 3 :=
    rot_fdart_symm H (ed H d₀ j) 2
  have h2 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (ed H d₀ j) 3)) = (H.ρ.fdart (ed H d₀ j) 2).symm := by
    rw [← h, H.ρ.rot_rot_rot H.cubic]
  rw [h2]
  rfl

/-- The faces at `p^j_2 = fvert (ed j) 4`: `f_j`, then `g_{j+1}` after one `rot`, `h_j` after
two. -/
theorem face_fdart_ed_four {H : HK.HKData G} {d₀ : G.Dart} (j : ℕ)
    (hlen : H.ρ.faceLen (H.ρ.face (ed H d₀ j)) = 6) :
    H.ρ.face (H.ρ.fdart (ed H d₀ j) 4) = H.ρ.nbr d₀ j ∧
    H.ρ.face (H.ρ.rot (H.ρ.fdart (ed H d₀ j) 4)) = gFace H d₀ (j + 1) ∧
    H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.fdart (ed H d₀ j) 4))) = hFace H d₀ j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [H.ρ.face_fdart (ed H d₀ j) 4]
    rfl
  · rw [RotationSystem.face_rot]
    exact nbr_ed_four (d₀ := d₀) j hlen
  · have h : H.ρ.rot (H.ρ.fdart (ed H d₀ j) 3).symm = H.ρ.fdart (ed H d₀ j) 4 :=
      rot_fdart_symm H (ed H d₀ j) 3
    have h2 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (ed H d₀ j) 4)) = (H.ρ.fdart (ed H d₀ j) 3).symm := by
      rw [← h, H.ρ.rot_rot_rot H.cubic]
    rw [h2]
    rfl

/-- The ten faces of the configuration: `f`, `f_0, f_1, f_2`, `g_0, g_1, g_2`, `h_0, h_1, h_2`. -/
def Fc (H : HK.HKData G) (d₀ : G.Dart) : Fin 10 → H.ρ.Face :=
  ![H.ρ.face d₀, H.ρ.nbr d₀ 0, H.ρ.nbr d₀ 1, H.ρ.nbr d₀ 2,
    gFace H d₀ 0, gFace H d₀ 1, gFace H d₀ 2, hFace H d₀ 0, hFace H d₀ 1, hFace H d₀ 2]

/-- The table of the faces at each labelled vertex `W c` (indices into `Fc`). -/
def fa : Fin 12 → Fin 3 → Fin 10 :=
  ![![0, 1, 3], ![0, 2, 1], ![0, 3, 2], ![3, 1, 4], ![1, 2, 5], ![2, 3, 6],
    ![1, 7, 4], ![1, 7, 5], ![2, 8, 5], ![2, 8, 6], ![3, 9, 6], ![3, 9, 4]]

/-- The named face `g_j` is periodic in `j` (the indices of `ed` are taken mod `3`). -/
theorem gFace_add_three {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) (j : ℕ) :
    gFace H d₀ (j + 3) = gFace H d₀ j := by
  unfold gFace
  rw [ed_add_three hS]

/-- **Closure (H5).** A face containing the labelled vertex `W c` is one of the three faces of
the table `fa c` (at that vertex). -/
theorem faces_at {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) (c : Fin 12)
    (F : H.ρ.Face) (hF : W H d₀ c ∈ H.ρ.faceVerts F) : ∃ k : Fin 3, F = Fc H d₀ (fa c k) := by
  have l2 := face_rot_rot_fdart hS
  have hy := face_spoke_symm_eq (H := H) hS
  have len : ∀ j : ℕ, j < 3 → H.ρ.faceLen (H.ρ.face (ed H d₀ j)) = 6 := by
    intro j hj
    interval_cases j
    · exact hS.len6₀
    · exact hS.len6₁
    · exact hS.len6₂
  fin_cases c
  · -- `x_0`
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart d₀ 0) hF with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h.trans (face_rot_fdart H d₀ 0)⟩
    · exact ⟨2, h.trans (l2 0)⟩
  · -- `x_1`
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart d₀ 1) hF with h | h | h
    · exact ⟨0, h.trans (H.ρ.face_fdart d₀ 1)⟩
    · exact ⟨1, h.trans (face_rot_fdart H d₀ 1)⟩
    · exact ⟨2, h.trans ((l2 1).trans (nbr_add_three hS 0))⟩
  · -- `x_2`
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart d₀ 2) hF with h | h | h
    · exact ⟨0, h.trans (H.ρ.face_fdart d₀ 2)⟩
    · exact ⟨1, h.trans (face_rot_fdart H d₀ 2)⟩
    · exact ⟨2, h.trans ((l2 2).trans (nbr_add_three hS 1))⟩
  · -- `y_0`
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.spoke d₀ 0).symm hF with h | h | h
    · exact ⟨0, h.trans (hy 0)⟩
    · exact ⟨1, h.trans (face_rot_spoke_symm H d₀ 0)⟩
    · exact ⟨2, h.trans (face_rot_rot_spoke_symm H d₀ 0)⟩
  · -- `y_1`
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.spoke d₀ 1).symm hF with h | h | h
    · exact ⟨0, h.trans ((hy 1).trans (nbr_add_three hS 0))⟩
    · exact ⟨1, h.trans (face_rot_spoke_symm H d₀ 1)⟩
    · exact ⟨2, h.trans (face_rot_rot_spoke_symm H d₀ 1)⟩
  · -- `y_2`
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.spoke d₀ 2).symm hF with h | h | h
    · exact ⟨0, h.trans ((hy 2).trans (nbr_add_three hS 1))⟩
    · exact ⟨1, h.trans (face_rot_spoke_symm H d₀ 2)⟩
    · exact ⟨2, h.trans (face_rot_rot_spoke_symm H d₀ 2)⟩
  · -- `p^0_1 = fvert (ed 0) 3`
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart (ed H d₀ 0) 3) hF with h | h | h
    · exact ⟨0, h.trans (face_fdart_ed_three H d₀ 0)⟩
    · exact ⟨1, h.trans (face_rot_fdart_ed_three H d₀ 0)⟩
    · exact ⟨2, h.trans (face_rot_rot_fdart_ed_three H d₀ 0)⟩
  · -- `p^0_2 = fvert (ed 0) 4`
    obtain ⟨e0, e1, e2⟩ := face_fdart_ed_four (d₀ := d₀) 0 (len 0 (by norm_num))
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart (ed H d₀ 0) 4) hF with h | h | h
    · exact ⟨0, h.trans e0⟩
    · exact ⟨2, h.trans e1⟩
    · exact ⟨1, h.trans e2⟩
  · -- `p^1_1 = fvert (ed 1) 3`
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart (ed H d₀ 1) 3) hF with h | h | h
    · exact ⟨0, h.trans (face_fdart_ed_three H d₀ 1)⟩
    · exact ⟨1, h.trans (face_rot_fdart_ed_three H d₀ 1)⟩
    · exact ⟨2, h.trans (face_rot_rot_fdart_ed_three H d₀ 1)⟩
  · -- `p^1_2 = fvert (ed 1) 4`
    obtain ⟨e0, e1, e2⟩ := face_fdart_ed_four (d₀ := d₀) 1 (len 1 (by norm_num))
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart (ed H d₀ 1) 4) hF with h | h | h
    · exact ⟨0, h.trans e0⟩
    · exact ⟨2, h.trans e1⟩
    · exact ⟨1, h.trans e2⟩
  · -- `p^2_1 = fvert (ed 2) 3`
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart (ed H d₀ 2) 3) hF with h | h | h
    · exact ⟨0, h.trans (face_fdart_ed_three H d₀ 2)⟩
    · exact ⟨1, h.trans (face_rot_fdart_ed_three H d₀ 2)⟩
    · exact ⟨2, h.trans (face_rot_rot_fdart_ed_three H d₀ 2)⟩
  · -- `p^2_2 = fvert (ed 2) 4`
    obtain ⟨e0, e1, e2⟩ := face_fdart_ed_four (d₀ := d₀) 2 (len 2 (by norm_num))
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart (ed H d₀ 2) 4) hF with h | h | h
    · exact ⟨0, h.trans e0⟩
    · exact ⟨2, h.trans (e1.trans (gFace_add_three hS 0))⟩
    · exact ⟨1, h.trans e2⟩


/-! ### Rotation of the edge of `ed j` and the walks `Dg j`, `Dh j` -/

/-- `rot (fdart (ed j) 2) = (fdart (ed (j+2)) 4).symm` (the corner at `y_j`). -/
theorem rot_fdart_ed_two {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) (j : ℕ)
    (hlen : H.ρ.faceLen (H.ρ.face (ed H d₀ (j + 2))) = 6) :
    H.ρ.rot (H.ρ.fdart (ed H d₀ j) 2) = (H.ρ.fdart (ed H d₀ (j + 2)) 4).symm := by
  have e5 : H.ρ.rot (H.ρ.fdart (ed H d₀ (j + 2)) 4).symm = H.ρ.fdart (ed H d₀ (j + 2)) 5 :=
    rot_fdart_symm H (ed H d₀ (j + 2)) 4
  have hE : H.ρ.rot (H.ρ.fdart (ed H d₀ (j + 2)) 4).symm = (H.ρ.spoke d₀ j).symm := by
    rw [e5, fdart_ed_five_eq (j + 2) hlen]
    have e3 : H.ρ.spoke d₀ (j + 2 + 1) = H.ρ.spoke d₀ j := spoke_add_three hS j
    rw [e3]
  rw [← rot_spoke_symm_eq H d₀ j, ← hE, H.ρ.rot_rot_rot H.cubic]

/-- The canonical dart of `g_j`: its face walk is `p^j_1, y_j, p^{j-1}_2, …`. -/
def Dg (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) : G.Dart := (H.ρ.fdart (ed H d₀ j) 2).symm

/-- The canonical dart of `h_j`: its face walk is `p^j_2, p^j_1, …`. -/
def Dh (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) : G.Dart := (H.ρ.fdart (ed H d₀ j) 3).symm

theorem face_Dg (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    H.ρ.face (Dg H d₀ j) = gFace H d₀ j := rfl

theorem face_Dh (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    H.ρ.face (Dh H d₀ j) = hFace H d₀ j := rfl

theorem fvert_one_eq (H : HK.HKData G) (D : G.Dart) : H.ρ.fvert D 1 = D.snd := by
  change (H.ρ.facePerm D).fst = D.snd
  exact H.ρ.fst_facePerm D

theorem fvert_Dg_zero (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    H.ρ.fvert (Dg H d₀ j) 0 = H.ρ.fvert (ed H d₀ j) 3 := by
  change (H.ρ.fdart (ed H d₀ j) 2).snd = _
  exact H.ρ.snd_fdart (ed H d₀ j) 2

theorem fvert_Dg_one (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    H.ρ.fvert (Dg H d₀ j) 1 = H.ρ.fvert (ed H d₀ j) 2 := by
  rw [fvert_one_eq]
  rfl

theorem fvert_Dg_two {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) (j : ℕ)
    (hlen : H.ρ.faceLen (H.ρ.face (ed H d₀ (j + 2))) = 6) :
    H.ρ.fvert (Dg H d₀ j) 2 = H.ρ.fvert (ed H d₀ (j + 2)) 4 := by
  have h1 : H.ρ.fdart (Dg H d₀ j) 1 = H.ρ.rot (H.ρ.fdart (ed H d₀ j) 2) := by
    change H.ρ.facePerm (Dg H d₀ j) = _
    rw [RotationSystem.facePerm_apply]
    rfl
  have h2 : H.ρ.fvert (Dg H d₀ j) 2 = (H.ρ.fdart (Dg H d₀ j) 1).snd :=
    (H.ρ.snd_fdart (Dg H d₀ j) 1).symm
  rw [h2, h1, rot_fdart_ed_two hS j hlen]
  rfl

theorem fvert_Dh_zero (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    H.ρ.fvert (Dh H d₀ j) 0 = H.ρ.fvert (ed H d₀ j) 4 := by
  change (H.ρ.fdart (ed H d₀ j) 3).snd = _
  exact H.ρ.snd_fdart (ed H d₀ j) 3

theorem fvert_Dh_one (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    H.ρ.fvert (Dh H d₀ j) 1 = H.ρ.fvert (ed H d₀ j) 3 := by
  rw [fvert_one_eq]
  rfl

/-- A vertex `x = fvert D j` with `j < faceLen (face D)` lies on the face of `D`. -/
theorem fvert_mem_face_of_eq (H : HK.HKData G) {D : G.Dart} {j : ℕ} {x : V}
    (h : H.ρ.fvert D j = x) (hj : j < H.ρ.faceLen (H.ρ.face D)) :
    x ∈ H.ρ.faceVerts (H.ρ.face D) := by
  rw [← h]
  exact (H.ρ.mem_faceVerts_iff_exists D _).2 ⟨j, hj, rfl⟩

/-! ### The vertex sets of the four faces of `Dm` -/

theorem flen_le_six : ∀ m : Fin 4, flen m ≤ 6 := by decide

/-- The vertices of the face `Dm m` are the labels `W c` with `InF m c`. -/
theorem mem_faceVerts_Dm_iff {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) (m : Fin 4)
    (c : Fin 12) : W H d₀ c ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ m)) ↔ InF m c := by
  constructor
  · intro h
    obtain ⟨j, hj, hjW⟩ := (H.ρ.mem_faceVerts_iff_exists (Dm H d₀ m) _).1 h
    rw [faceLen_Dm hS m] at hj
    have hj6 : j < 6 := lt_of_lt_of_le hj (flen_le_six m)
    have hp := posMem hS m ⟨j, hj6⟩ hj
    exact ⟨⟨j, hj6⟩, hj, W_injective hS (hp.trans hjW)⟩
  · intro h
    exact mem_of_InF hS h

theorem W_ne {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) {a b : Fin 12} (h : a ≠ b) :
    W H d₀ a ≠ W H d₀ b :=
  fun e => h (W_injective hS e)

/-- The normality of the faces `Dm m` (length at most `6`). -/
theorem normal_Dm {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) (m : Fin 4) :
    H.Normal (H.ρ.face (Dm H d₀ m)) :=
  H.normal_of_faceLen_le (by rw [faceLen_Dm hS m]; exact le_trans (flen_le_six m) (by norm_num))

/-! ### Walk memberships: the labelled vertices on `g_j`, `h_j` -/

theorem W3_mem_g0 (H : HK.HKData G) (d₀ : G.Dart) :
    W H d₀ 3 ∈ H.ρ.faceVerts (gFace H d₀ 0) :=
  fvert_mem_face_of_eq H (D := Dg H d₀ 0) (j := 1) (x := W H d₀ 3)
    (by rw [fvert_Dg_one, fvert_ed_two]; rfl)
    (by have := H.three_le_faceLen (H.ρ.face (Dg H d₀ 0)); omega)

theorem W6_mem_g0 (H : HK.HKData G) (d₀ : G.Dart) :
    W H d₀ 6 ∈ H.ρ.faceVerts (gFace H d₀ 0) :=
  fvert_mem_face_of_eq H (D := Dg H d₀ 0) (j := 0) (x := W H d₀ 6)
    (by rw [fvert_Dg_zero]; rfl)
    (by have := H.three_le_faceLen (H.ρ.face (Dg H d₀ 0)); omega)

theorem W11_mem_g0 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    W H d₀ 11 ∈ H.ρ.faceVerts (gFace H d₀ 0) :=
  fvert_mem_face_of_eq H (D := Dg H d₀ 0) (j := 2) (x := W H d₀ 11)
    (by rw [fvert_Dg_two hS 0 hS.len6₂]; rfl)
    (by have := H.three_le_faceLen (H.ρ.face (Dg H d₀ 0)); omega)

theorem W4_mem_g1 (H : HK.HKData G) (d₀ : G.Dart) :
    W H d₀ 4 ∈ H.ρ.faceVerts (gFace H d₀ 1) :=
  fvert_mem_face_of_eq H (D := Dg H d₀ 1) (j := 1) (x := W H d₀ 4)
    (by rw [fvert_Dg_one, fvert_ed_two]; rfl)
    (by have := H.three_le_faceLen (H.ρ.face (Dg H d₀ 1)); omega)

theorem W8_mem_g1 (H : HK.HKData G) (d₀ : G.Dart) :
    W H d₀ 8 ∈ H.ρ.faceVerts (gFace H d₀ 1) :=
  fvert_mem_face_of_eq H (D := Dg H d₀ 1) (j := 0) (x := W H d₀ 8)
    (by rw [fvert_Dg_zero]; rfl)
    (by have := H.three_le_faceLen (H.ρ.face (Dg H d₀ 1)); omega)

theorem W7_mem_g1 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    W H d₀ 7 ∈ H.ρ.faceVerts (gFace H d₀ 1) := by
  have hlen : H.ρ.faceLen (H.ρ.face (ed H d₀ (1 + 2))) = 6 := by
    have e : ed H d₀ (1 + 2) = ed H d₀ 0 := ed_add_three hS 0
    rw [e]
    exact hS.len6₀
  have e : ed H d₀ (1 + 2) = ed H d₀ 0 := ed_add_three hS 0
  refine fvert_mem_face_of_eq H (D := Dg H d₀ 1) (j := 2) (x := W H d₀ 7)
    ?_ (by have := H.three_le_faceLen (H.ρ.face (Dg H d₀ 1)); omega)
  rw [fvert_Dg_two hS 1 hlen, e]
  rfl

theorem W5_mem_g2 (H : HK.HKData G) (d₀ : G.Dart) :
    W H d₀ 5 ∈ H.ρ.faceVerts (gFace H d₀ 2) :=
  fvert_mem_face_of_eq H (D := Dg H d₀ 2) (j := 1) (x := W H d₀ 5)
    (by rw [fvert_Dg_one, fvert_ed_two]; rfl)
    (by have := H.three_le_faceLen (H.ρ.face (Dg H d₀ 2)); omega)

theorem W7_mem_h0 (H : HK.HKData G) (d₀ : G.Dart) :
    W H d₀ 7 ∈ H.ρ.faceVerts (hFace H d₀ 0) :=
  fvert_mem_face_of_eq H (D := Dh H d₀ 0) (j := 0) (x := W H d₀ 7)
    (by rw [fvert_Dh_zero]; rfl)
    (by have := H.three_le_faceLen (H.ρ.face (Dh H d₀ 0)); omega)

theorem W6_mem_h0 (H : HK.HKData G) (d₀ : G.Dart) :
    W H d₀ 6 ∈ H.ρ.faceVerts (hFace H d₀ 0) :=
  fvert_mem_face_of_eq H (D := Dh H d₀ 0) (j := 1) (x := W H d₀ 6)
    (by rw [fvert_Dh_one]; rfl)
    (by have := H.three_le_faceLen (H.ρ.face (Dh H d₀ 0)); omega)

theorem W8_mem_h1 (H : HK.HKData G) (d₀ : G.Dart) :
    W H d₀ 8 ∈ H.ρ.faceVerts (hFace H d₀ 1) :=
  fvert_mem_face_of_eq H (D := Dh H d₀ 1) (j := 1) (x := W H d₀ 8)
    (by rw [fvert_Dh_one]; rfl)
    (by have := H.three_le_faceLen (H.ρ.face (Dh H d₀ 1)); omega)

theorem W9_mem_h1 (H : HK.HKData G) (d₀ : G.Dart) :
    W H d₀ 9 ∈ H.ρ.faceVerts (hFace H d₀ 1) :=
  fvert_mem_face_of_eq H (D := Dh H d₀ 1) (j := 0) (x := W H d₀ 9)
    (by rw [fvert_Dh_zero]; rfl)
    (by have := H.three_le_faceLen (H.ρ.face (Dh H d₀ 1)); omega)

theorem W10_mem_h2 (H : HK.HKData G) (d₀ : G.Dart) :
    W H d₀ 10 ∈ H.ρ.faceVerts (hFace H d₀ 2) :=
  fvert_mem_face_of_eq H (D := Dh H d₀ 2) (j := 1) (x := W H d₀ 10)
    (by rw [fvert_Dh_one]; rfl)
    (by have := H.three_le_faceLen (H.ρ.face (Dh H d₀ 2)); omega)

theorem W11_mem_h2 (H : HK.HKData G) (d₀ : G.Dart) :
    W H d₀ 11 ∈ H.ρ.faceVerts (hFace H d₀ 2) :=
  fvert_mem_face_of_eq H (D := Dh H d₀ 2) (j := 0) (x := W H d₀ 11)
    (by rw [fvert_Dh_zero]; rfl)
    (by have := H.three_le_faceLen (H.ρ.face (Dh H d₀ 2)); omega)


/-! ### Three common vertices and the distinctness of the named faces -/

/-- Two distinct faces, one of them normal, have at most two common vertices. -/
theorem not_three_common {H : HK.HKData G} {f g : H.ρ.Face} (hfg : f ≠ g)
    (hn : f ∉ H.exc ∨ g ∉ H.exc) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ∈ H.ρ.faceVerts f) (hx' : x ∈ H.ρ.faceVerts g)
    (hy : y ∈ H.ρ.faceVerts f) (hy' : y ∈ H.ρ.faceVerts g)
    (hz : z ∈ H.ρ.faceVerts f) (hz' : z ∈ H.ρ.faceVerts g) : False := by
  obtain ⟨e, he1, he2, hxe⟩ := H.ρ.exists_common_edge H.cubic hfg hx hx'
  have hye := H.common_vertex_mem_edge hfg hn he1 he2 hy hy'
  have hze := H.common_vertex_mem_edge hfg hn he1 he2 hz hz'
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mem_iff] at hxe hye hze
    rcases hxe with h1 | h1 <;> rcases hye with h2 | h2 <;> rcases hze with h3 | h3
    all_goals first
      | exact hxy (h1.trans h2.symm)
      | exact hxz (h1.trans h3.symm)
      | exact hyz (h2.trans h3.symm)

/-- `g_0 ≠ f` (the face `f = Dm 0`): `y_0 = W 3` lies on `g_0` and not on `f`. -/
theorem g0_ne_Fc0 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    gFace H d₀ 0 ≠ H.ρ.face d₀ := by
  intro h
  have h3 : W H d₀ 3 ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 0)) := by
    have e : H.ρ.face (Dm H d₀ 0) = gFace H d₀ 0 := h.symm
    rw [e]
    exact W3_mem_g0 H d₀
  exact absurd ((mem_faceVerts_Dm_iff hS 0 3).1 h3) (by decide)

/-- `g_0 ≠ f_0` (the face `Dm 1`): `p^2_2 = W 11` lies on `g_0` and not on `f_0`. -/
theorem g0_ne_Fc1 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    gFace H d₀ 0 ≠ H.ρ.nbr d₀ 0 := by
  intro h
  have h11 : W H d₀ 11 ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 1)) := by
    have e : H.ρ.face (Dm H d₀ 1) = gFace H d₀ 0 := h.symm
    rw [e]
    exact W11_mem_g0 hS
  exact absurd ((mem_faceVerts_Dm_iff hS 1 11).1 h11) (by decide)

/-- `g_0 ≠ f_1` (the face `Dm 2`): `y_0 = W 3` lies on `g_0` and not on `f_1`. -/
theorem g0_ne_Fc2 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    gFace H d₀ 0 ≠ H.ρ.nbr d₀ 1 := by
  intro h
  have h3 : W H d₀ 3 ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 2)) := by
    have e : H.ρ.face (Dm H d₀ 2) = gFace H d₀ 0 := h.symm
    rw [e]
    exact W3_mem_g0 H d₀
  exact absurd ((mem_faceVerts_Dm_iff hS 2 3).1 h3) (by decide)

/-- `g_0 ≠ f_2` (the face `Dm 3`): `p^0_1 = W 6` lies on `g_0` and not on `f_2`. -/
theorem g0_ne_Fc3 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    gFace H d₀ 0 ≠ H.ρ.nbr d₀ 2 := by
  intro h
  have h6 : W H d₀ 6 ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 3)) := by
    have e : H.ρ.face (Dm H d₀ 3) = gFace H d₀ 0 := h.symm
    rw [e]
    exact W6_mem_g0 H d₀
  exact absurd ((mem_faceVerts_Dm_iff hS 3 6).1 h6) (by decide)

/-- `g_0 ≠ g_1`: otherwise `f_0` and `g_0` share the three vertices `W 3, W 6, W 4`. -/
theorem g0_ne_g1 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    gFace H d₀ 0 ≠ gFace H d₀ 1 := by
  intro h
  have h4 : W H d₀ 4 ∈ H.ρ.faceVerts (gFace H d₀ 0) := by
    rw [h]
    exact W4_mem_g1 H d₀
  exact not_three_common (f := H.ρ.face (Dm H d₀ 1)) (g := gFace H d₀ 0)
    (g0_ne_Fc1 hS).symm (Or.inl (normal_Dm hS 1))
    (W_ne hS (by decide : (3 : Fin 12) ≠ 6)) (W_ne hS (by decide : (3 : Fin 12) ≠ 4))
    (W_ne hS (by decide : (6 : Fin 12) ≠ 4))
    ((mem_faceVerts_Dm_iff hS 1 3).2 (by decide)) (W3_mem_g0 H d₀)
    ((mem_faceVerts_Dm_iff hS 1 6).2 (by decide)) (W6_mem_g0 H d₀)
    ((mem_faceVerts_Dm_iff hS 1 4).2 (by decide)) h4

/-- `g_0 ≠ g_2`: otherwise `f_2` and `g_0` share the three vertices `W 3, W 11, W 5`. -/
theorem g0_ne_g2 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    gFace H d₀ 0 ≠ gFace H d₀ 2 := by
  intro h
  have h5 : W H d₀ 5 ∈ H.ρ.faceVerts (gFace H d₀ 0) := by
    rw [h]
    exact W5_mem_g2 H d₀
  exact not_three_common (f := H.ρ.face (Dm H d₀ 3)) (g := gFace H d₀ 0)
    (g0_ne_Fc3 hS).symm (Or.inl (normal_Dm hS 3))
    (W_ne hS (by decide : (3 : Fin 12) ≠ 11)) (W_ne hS (by decide : (3 : Fin 12) ≠ 5))
    (W_ne hS (by decide : (11 : Fin 12) ≠ 5))
    ((mem_faceVerts_Dm_iff hS 3 3).2 (by decide)) (W3_mem_g0 H d₀)
    ((mem_faceVerts_Dm_iff hS 3 11).2 (by decide)) (W11_mem_g0 hS)
    ((mem_faceVerts_Dm_iff hS 3 5).2 (by decide)) h5

/-- `g_0 ≠ h_0`: otherwise `f_0` and `g_0` share the three vertices `W 3, W 6, W 7`. -/
theorem g0_ne_h0 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    gFace H d₀ 0 ≠ hFace H d₀ 0 := by
  intro h
  have h7 : W H d₀ 7 ∈ H.ρ.faceVerts (gFace H d₀ 0) := by
    rw [h]
    exact W7_mem_h0 H d₀
  exact not_three_common (f := H.ρ.face (Dm H d₀ 1)) (g := gFace H d₀ 0)
    (g0_ne_Fc1 hS).symm (Or.inl (normal_Dm hS 1))
    (W_ne hS (by decide : (3 : Fin 12) ≠ 6)) (W_ne hS (by decide : (3 : Fin 12) ≠ 7))
    (W_ne hS (by decide : (6 : Fin 12) ≠ 7))
    ((mem_faceVerts_Dm_iff hS 1 3).2 (by decide)) (W3_mem_g0 H d₀)
    ((mem_faceVerts_Dm_iff hS 1 6).2 (by decide)) (W6_mem_g0 H d₀)
    ((mem_faceVerts_Dm_iff hS 1 7).2 (by decide)) h7

/-- `g_0 ≠ h_2`: otherwise `f_2` and `g_0` share the three vertices `W 3, W 10, W 11`. -/
theorem g0_ne_h2 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    gFace H d₀ 0 ≠ hFace H d₀ 2 := by
  intro h
  have h10 : W H d₀ 10 ∈ H.ρ.faceVerts (gFace H d₀ 0) := by
    rw [h]
    exact W10_mem_h2 H d₀
  have h11 : W H d₀ 11 ∈ H.ρ.faceVerts (gFace H d₀ 0) := by
    rw [h]
    exact W11_mem_h2 H d₀
  exact not_three_common (f := H.ρ.face (Dm H d₀ 3)) (g := gFace H d₀ 0)
    (g0_ne_Fc3 hS).symm (Or.inl (normal_Dm hS 3))
    (W_ne hS (by decide : (3 : Fin 12) ≠ 10)) (W_ne hS (by decide : (3 : Fin 12) ≠ 11))
    (W_ne hS (by decide : (10 : Fin 12) ≠ 11))
    ((mem_faceVerts_Dm_iff hS 3 3).2 (by decide)) (W3_mem_g0 H d₀)
    ((mem_faceVerts_Dm_iff hS 3 10).2 (by decide)) h10
    ((mem_faceVerts_Dm_iff hS 3 11).2 (by decide)) h11

/-- `h_0 ≠ f` : `p^0_1 = W 6` lies on `h_0` and not on `f`. -/
theorem h0_ne_Fc0 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    hFace H d₀ 0 ≠ H.ρ.face d₀ := by
  intro h
  have h6 : W H d₀ 6 ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 0)) := by
    have e : H.ρ.face (Dm H d₀ 0) = hFace H d₀ 0 := h.symm
    rw [e]
    exact W6_mem_h0 H d₀
  exact absurd ((mem_faceVerts_Dm_iff hS 0 6).1 h6) (by decide)

/-- `h_0 ≠ f_0`: the two faces of the edge `p^0_1 p^0_2` are distinct. -/
theorem h0_ne_Fc1 {H : HK.HKData G} {d₀ : G.Dart} :
    hFace H d₀ 0 ≠ H.ρ.nbr d₀ 0 := by
  intro h
  apply H.face_ne_face_symm (H.ρ.fdart (ed H d₀ 0) 3)
  rw [face_fdart_ed_three]
  exact h.symm

/-- `h_0 ≠ f_1`: `p^0_2 = W 7` lies on `h_0` and not on `f_1`. -/
theorem h0_ne_Fc2 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    hFace H d₀ 0 ≠ H.ρ.nbr d₀ 1 := by
  intro h
  have h7 : W H d₀ 7 ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 2)) := by
    have e : H.ρ.face (Dm H d₀ 2) = hFace H d₀ 0 := h.symm
    rw [e]
    exact W7_mem_h0 H d₀
  exact absurd ((mem_faceVerts_Dm_iff hS 2 7).1 h7) (by decide)

/-- `h_0 ≠ f_2`: `p^0_2 = W 7` lies on `h_0` and not on `f_2`. -/
theorem h0_ne_Fc3 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    hFace H d₀ 0 ≠ H.ρ.nbr d₀ 2 := by
  intro h
  have h7 : W H d₀ 7 ∈ H.ρ.faceVerts (H.ρ.face (Dm H d₀ 3)) := by
    have e : H.ρ.face (Dm H d₀ 3) = hFace H d₀ 0 := h.symm
    rw [e]
    exact W7_mem_h0 H d₀
  exact absurd ((mem_faceVerts_Dm_iff hS 3 7).1 h7) (by decide)

/-! ### The faces at an outside label, and the sets `S ∩ g_0`, `S ∩ h_0` -/

/-- A face equal to `g_0` is one of `f`, `f_0`, `f_1`, `f_2`, `g_0`, `g_1`, `g_2`, `h_1` (`h_0`,
`h_2`
are excluded by the distinctness above). -/
theorem key_g0 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) (k : Fin 10)
    (hk : gFace H d₀ 0 = Fc H d₀ k) : k = 4 ∨ k = 8 := by
  fin_cases k
  · exact absurd hk (g0_ne_Fc0 hS)
  · exact absurd hk (g0_ne_Fc1 hS)
  · exact absurd hk (g0_ne_Fc2 hS)
  · exact absurd hk (g0_ne_Fc3 hS)
  · left
    rfl
  · exact absurd hk (g0_ne_g1 hS)
  · exact absurd hk (g0_ne_g2 hS)
  · exact absurd hk (g0_ne_h0 hS)
  · right
    rfl
  · exact absurd hk (g0_ne_h2 hS)

/-- A face equal to `h_0` is `h_0`, `h_1` or `h_2` (the other faces are excluded, the `g`'s by the
hypotheses that `h_0` is not a `g`-face). -/
theorem key_h0 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀)
    (hg0 : hFace H d₀ 0 ≠ gFace H d₀ 0) (hg1 : hFace H d₀ 0 ≠ gFace H d₀ 1)
    (hg2 : hFace H d₀ 0 ≠ gFace H d₀ 2) (k : Fin 10) (hk : hFace H d₀ 0 = Fc H d₀ k) :
    k = 7 ∨ k = 8 ∨ k = 9 := by
  fin_cases k
  · exact absurd hk (h0_ne_Fc0 hS)
  · exact absurd hk h0_ne_Fc1
  · exact absurd hk (h0_ne_Fc2 hS)
  · exact absurd hk (h0_ne_Fc3 hS)
  · exact absurd hk hg0
  · exact absurd hk hg1
  · exact absurd hk hg2
  · left
    rfl
  · right
    left
    rfl
  · right
    right
    rfl

theorem T_g0_four : ∀ (c : Fin 12) (k : Fin 3), fa c k = 4 → c = 3 ∨ c = 6 ∨ c = 11 := by
  decide

theorem T_g0_eight : ∀ (c : Fin 12) (k : Fin 3), fa c k = 8 → c = 8 ∨ c = 9 := by
  decide

theorem T_h0_seven : ∀ (c : Fin 12) (k : Fin 3), fa c k = 7 → c = 6 ∨ c = 7 := by
  decide

theorem T_h0_eight : ∀ (c : Fin 12) (k : Fin 3), fa c k = 8 → c = 8 ∨ c = 9 := by
  decide

theorem T_h0_nine : ∀ (c : Fin 12) (k : Fin 3), fa c k = 9 → c = 10 ∨ c = 11 := by
  decide

/-- **The labelled vertices on `g_0`.** A labelled vertex on `g_0` is `y_0 = W 3`, `p^0_1 = W 6`
or `p^2_2 = W 11`, unless `g_0 = h_1`, in which case also `p^1_1 = W 8`, `p^1_2 = W 9`. -/
theorem S_on_g0 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) (c : Fin 12)
    (hc : W H d₀ c ∈ H.ρ.faceVerts (gFace H d₀ 0)) :
    c = 3 ∨ c = 6 ∨ c = 11 ∨ ((c = 8 ∨ c = 9) ∧ gFace H d₀ 0 = hFace H d₀ 1) := by
  obtain ⟨k, hk⟩ := faces_at hS c _ hc
  rcases key_g0 hS (fa c k) hk with h | h
  · rcases T_g0_four c k h with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
  · rcases T_g0_eight c k h with h' | h'
    · refine Or.inr (Or.inr (Or.inr ⟨Or.inl h', ?_⟩))
      rw [h] at hk
      exact hk
    · refine Or.inr (Or.inr (Or.inr ⟨Or.inr h', ?_⟩))
      rw [h] at hk
      exact hk

/-- **The labelled vertices on `h_0`** (when `h_0` is not a `g`-face): `p^0_1 = W 6` and
`p^0_2 = W 7`, unless `h_0 = h_1` or `h_0 = h_2`. -/
theorem S_on_h0 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀)
    (hg0 : hFace H d₀ 0 ≠ gFace H d₀ 0) (hg1 : hFace H d₀ 0 ≠ gFace H d₀ 1)
    (hg2 : hFace H d₀ 0 ≠ gFace H d₀ 2) (c : Fin 12)
    (hc : W H d₀ c ∈ H.ρ.faceVerts (hFace H d₀ 0)) :
    c = 6 ∨ c = 7 ∨ ((c = 8 ∨ c = 9) ∧ hFace H d₀ 0 = hFace H d₀ 1) ∨
      ((c = 10 ∨ c = 11) ∧ hFace H d₀ 0 = hFace H d₀ 2) := by
  obtain ⟨k, hk⟩ := faces_at hS c _ hc
  rcases key_h0 hS hg0 hg1 hg2 (fa c k) hk with h | h | h
  · rcases T_h0_seven c k h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  · rcases T_h0_eight c k h with h' | h'
    · refine Or.inr (Or.inr (Or.inl ⟨Or.inl h', ?_⟩))
      rw [h] at hk
      exact hk
    · refine Or.inr (Or.inr (Or.inl ⟨Or.inr h', ?_⟩))
      rw [h] at hk
      exact hk
  · rcases T_h0_nine c k h with h' | h'
    · refine Or.inr (Or.inr (Or.inr ⟨Or.inl h', ?_⟩))
      rw [h] at hk
      exact hk
    · refine Or.inr (Or.inr (Or.inr ⟨Or.inr h', ?_⟩))
      rw [h] at hk
      exact hk

end Erdos64.Planar.HK.S2
