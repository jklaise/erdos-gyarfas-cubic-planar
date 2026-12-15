/-
Erdős Problem 64 for cubic planar graphs: the outer faces of a (3,5,3) window miss the far 3-face, at every face
length and without Lemma 1.3 for the face `f` (agent T54M, 2026-12-04).
-/
module

public import Erdos64.Planar.Top.T54MWin

/-!
# The outer faces of a `(3,5,3)` window

Let `e` be a dart of `f` such that the faces across the edges `1, 2, 3` of `e` have the lengths `3, 5, 3` (`T1`, `F`,
`T2`); let `X`, `Y` be the faces across the edges `0`, `4`. No bound on `|f|` and no Lemma 1.3 for `f` is used, so `f`
and `X` (or `Y`) may both be exceptional.
* `win_XY_ne`: `X ≠ Y`. The walk around `F` gives its top vertex `t` with the darts `t → a` (on `X`, `a` the apex
  of `T1`) and `t → z` (`z` the apex of `T2`); the third dart `d` at `t` has `X` on one side and `Y` on the other, and
  a face is never on both sides of an edge (`face_ne_face_symm`, no bridge).
* `win_disj_T2`: if `|X| ≥ 10`, no vertex of `T2` lies on `X`. The faces at the vertices of `T2` are: at `e3`:
  `f, T2, F`; at `e4`: `f, Y, T2`; at `z`: `F, T2, Y`; and `X` is none of them.
* `win_disj_T1`: if `|Y| ≥ 10`, no vertex of `T1` lies on `Y` (the same at `e2`, `e1`, `a`).
These replace the uses of `sep_core` at the edges `0` and `4` in `r4b_T1N`, `r4b_T3N`, the only places where the
window lemmas need `|f| ≤ 128` for a face that may be exceptional.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The faces `X`, `Y` across the edges `0`, `4` of a `(3,5,3)` window are the two sides of one edge: `X` is the
face of `d.symm` and `Y` the face of `d`, for the third dart `d` at the top vertex of `F`. -/
theorem win_XY_sides (H : HK.HKData G) (e : G.Dart)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) :
    H.ρ.nbr e 0 = H.ρ.face (H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 2).symm (2 + 1))).symm ∧
      H.ρ.nbr e 4 = H.ρ.face (H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 2).symm (2 + 1))) := by
  -- the apex of `T1` (as in `win_ends9`)
  have hx1 : H.ρ.fdart (H.ρ.fdart e 2).symm 2 = H.ρ.rot (H.ρ.spoke e 2).symm := by
    have h : H.ρ.fdart (H.ρ.fdart e 2).symm 2 = H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart e 2).symm 1) :=
      H.ρ.fdart_succ _ 1
    rw [h, S12.fdart_symm_one, H.ρ.facePerm_apply]
  have hx3 : (H.ρ.spoke e 2).symm = H.ρ.rot (H.ρ.spoke e 1).symm := by
    have h : H.ρ.fdart (H.ρ.fdart e 1).symm 2 = H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart e 1).symm 1) :=
      H.ρ.fdart_succ _ 1
    rw [S12.fdart_symm_last H e 1 2 h1, S12.fdart_symm_one, H.ρ.facePerm_apply] at h
    exact h
  have hr1 : H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 2).symm 2) = (H.ρ.spoke e 1).symm := by
    rw [hx1, hx3, H.ρ.rot_rot_rot H.cubic]
  have hX0 : H.ρ.nbr (H.ρ.fdart e 2).symm 2 = H.ρ.nbr e 0 := by
    show H.ρ.face (H.ρ.fdart (H.ρ.fdart e 2).symm 2).symm = _
    rw [← H.ρ.face_rot, hr1]
    exact H.ρ.face_spoke_succ_symm e H.cubic 0
  -- the apex of `T2` (as in `win_ends9`)
  have hz2 : (H.ρ.spoke e 4).symm = H.ρ.rot (H.ρ.spoke e 3).symm := by
    have h : H.ρ.fdart (H.ρ.fdart e 3).symm 2 = H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart e 3).symm 1) :=
      H.ρ.fdart_succ _ 1
    rw [S12.fdart_symm_last H e 3 2 h3, S12.fdart_symm_one, H.ρ.facePerm_apply] at h
    exact h
  have hz1 : (H.ρ.spoke e 3).symm = H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 2).symm 3).symm := by
    have h : H.ρ.fdart (H.ρ.fdart e 2).symm 4 = H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart e 2).symm 3) :=
      H.ρ.fdart_succ _ 3
    rw [S12.fdart_symm_last H e 2 4 h2, H.ρ.facePerm_apply] at h
    exact h
  have hz3 : H.ρ.rot (H.ρ.spoke e 4).symm = (H.ρ.fdart (H.ρ.fdart e 2).symm 3).symm := by
    rw [hz2, hz1, H.ρ.rot_rot_rot H.cubic]
  have hf4 : H.ρ.face (H.ρ.fdart (H.ρ.fdart e 2).symm 3).symm = H.ρ.nbr e 4 := by
    rw [← hz3, ← H.ρ.facePerm_apply, H.ρ.face_facePerm, H.ρ.face_spoke]
  constructor
  · rw [← hX0]
    show H.ρ.face (H.ρ.fdart (H.ρ.fdart e 2).symm 2).symm = _
    rw [← S12.rot_rot_fdart_succ H _ 2, H.ρ.face_rot]
  · rw [← hf4]
    have e1 : H.ρ.face (H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart e 2).symm 3).symm) =
        H.ρ.face (H.ρ.fdart (H.ρ.fdart e 2).symm 3).symm := H.ρ.face_facePerm _
    rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm] at e1
    exact e1.symm

/-- **The faces across the edges `0` and `4` of a `(3,5,3)` window are different** (no length cap). -/
theorem win_XY_ne (H : HK.HKData G) (e : G.Dart)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) : H.ρ.nbr e 0 ≠ H.ρ.nbr e 4 := by
  obtain ⟨hX, hY⟩ := win_XY_sides H e h1 h2 h3
  rw [hX, hY]
  exact fun h => H.face_ne_face_symm _ h.symm

/-- **The face across the edge `0` misses the far 3-face** (if it has length at least `10`; no length cap on `f`). -/
theorem win_disj_T2 (H : HK.HKData G) (e : G.Dart)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) (hX : 10 ≤ H.ρ.faceLen (H.ρ.nbr e 0)) :
    ∀ v ∈ H.ρ.faceVerts (H.ρ.nbr e 3), v ∉ H.ρ.faceVerts (H.ρ.nbr e 0) := by
  intro v hv hvX
  have hXY := win_XY_ne H e h1 h2 h3
  have hXf : H.ρ.nbr e 0 ≠ H.ρ.face (H.ρ.fdart e 0) := fun h => H.face_ne_face_symm _ h.symm
  have hXF : H.ρ.nbr e 0 ≠ H.ρ.nbr e 2 := by
    intro h
    rw [h, h2] at hX
    omega
  have hXT : H.ρ.nbr e 0 ≠ H.ρ.nbr e 3 := by
    intro h
    rw [h, h3] at hX
    omega
  have hf04 : H.ρ.face (H.ρ.fdart e 4) = H.ρ.face (H.ρ.fdart e 0) := by rw [H.ρ.face_fdart, H.ρ.face_fdart]
  have hf03 : H.ρ.face (H.ρ.fdart e 3) = H.ρ.face (H.ρ.fdart e 0) := by rw [H.ρ.face_fdart, H.ρ.face_fdart]
  obtain ⟨j, hj, rfl⟩ := (H.ρ.mem_faceVerts_iff_exists (H.ρ.fdart e 3).symm v).1 hv
  have hj3 : j < 3 := by
    have h : H.ρ.faceLen (H.ρ.face (H.ρ.fdart e 3).symm) = 3 := h3
    omega
  interval_cases j
  · -- the vertex `e4`: faces `f`, `Y`, `T2`
    have hv4 : H.ρ.fvert (H.ρ.fdart e 3).symm 0 = (H.ρ.fdart e 4).fst := H.ρ.fvert_symm_zero e 3
    rw [hv4] at hvX
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart e 4) hvX with h | h | h
    · exact hXf (h.trans hf04)
    · rw [H.ρ.face_rot] at h
      exact hXY h
    · have e5 : H.ρ.rot (H.ρ.rot (H.ρ.fdart e 4)) = (H.ρ.fdart e 3).symm := S12.rot_rot_fdart_succ H e 3
      rw [e5] at h
      exact hXT h
  · -- the vertex `e3`: faces `f`, `T2`, `F`
    have hv3 : H.ρ.fvert (H.ρ.fdart e 3).symm 1 = (H.ρ.fdart e 3).fst := H.ρ.fvert_symm_one e 3
    rw [hv3] at hvX
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart e 3) hvX with h | h | h
    · exact hXf (h.trans hf03)
    · rw [H.ρ.face_rot] at h
      exact hXT h
    · have e2 : H.ρ.rot (H.ρ.rot (H.ρ.fdart e 3)) = (H.ρ.fdart e 2).symm := S12.rot_rot_fdart_succ H e 2
      rw [e2] at h
      exact hXF h
  · -- the apex `z` of `T2`: faces `F`, `T2`, `Y`
    have hu : H.ρ.fdart (H.ρ.fdart e 2).symm 4 = (H.ρ.spoke e 3).symm := S12.fdart_symm_last H e 2 4 h2
    have hvz : H.ρ.fvert (H.ρ.fdart e 3).symm 2 = (H.ρ.fdart (H.ρ.fdart e 2).symm 4).fst := by
      have h := H.ρ.snd_fdart (H.ρ.fdart e 3).symm 1
      rw [S12.fdart_symm_one] at h
      rw [hu]
      exact h.symm
    rw [hvz] at hvX
    obtain ⟨hXs, hYs⟩ := win_XY_sides H e h1 h2 h3
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart (H.ρ.fdart e 2).symm 4) hvX with h | h | h
    · rw [H.ρ.face_fdart] at h
      exact hXF h
    · rw [H.ρ.face_rot, hu, SimpleGraph.Dart.symm_symm, H.ρ.face_spoke] at h
      exact hXT h
    · have e3 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 2).symm (3 + 1))) =
          (H.ρ.fdart (H.ρ.fdart e 2).symm 3).symm := S12.rot_rot_fdart_succ H _ 3
      rw [e3] at h
      apply hXY
      rw [h, hYs]
      have e4 : H.ρ.face (H.ρ.facePerm (H.ρ.fdart (H.ρ.fdart e 2).symm 3).symm) =
          H.ρ.face (H.ρ.fdart (H.ρ.fdart e 2).symm 3).symm := H.ρ.face_facePerm _
      rw [H.ρ.facePerm_apply, SimpleGraph.Dart.symm_symm] at e4
      exact e4.symm

/-- **The face across the edge `4` misses the first 3-face** (if it has length at least `10`; no length cap). -/
theorem win_disj_T1 (H : HK.HKData G) (e : G.Dart)
    (h1 : H.ρ.faceLen (H.ρ.nbr e 1) = 3) (h2 : H.ρ.faceLen (H.ρ.nbr e 2) = 5)
    (h3 : H.ρ.faceLen (H.ρ.nbr e 3) = 3) (hY : 10 ≤ H.ρ.faceLen (H.ρ.nbr e 4)) :
    ∀ v ∈ H.ρ.faceVerts (H.ρ.nbr e 1), v ∉ H.ρ.faceVerts (H.ρ.nbr e 4) := by
  intro v hv hvY
  have hXY := win_XY_ne H e h1 h2 h3
  have hYf : H.ρ.nbr e 4 ≠ H.ρ.face (H.ρ.fdart e 4) := fun h => H.face_ne_face_symm _ h.symm
  have hYF : H.ρ.nbr e 4 ≠ H.ρ.nbr e 2 := by
    intro h
    rw [h, h2] at hY
    omega
  have hYT : H.ρ.nbr e 4 ≠ H.ρ.nbr e 1 := by
    intro h
    rw [h, h1] at hY
    omega
  have hf24 : H.ρ.face (H.ρ.fdart e 2) = H.ρ.face (H.ρ.fdart e 4) := by rw [H.ρ.face_fdart, H.ρ.face_fdart]
  have hf14 : H.ρ.face (H.ρ.fdart e 1) = H.ρ.face (H.ρ.fdart e 4) := by rw [H.ρ.face_fdart, H.ρ.face_fdart]
  obtain ⟨j, hj, rfl⟩ := (H.ρ.mem_faceVerts_iff_exists (H.ρ.fdart e 1).symm v).1 hv
  have hj3 : j < 3 := by
    have h : H.ρ.faceLen (H.ρ.face (H.ρ.fdart e 1).symm) = 3 := h1
    omega
  interval_cases j
  · -- the vertex `e2`: faces `f`, `F`, `T1`
    have hv2 : H.ρ.fvert (H.ρ.fdart e 1).symm 0 = (H.ρ.fdart e 2).fst := H.ρ.fvert_symm_zero e 1
    rw [hv2] at hvY
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart e 2) hvY with h | h | h
    · exact hYf (h.trans hf24)
    · rw [H.ρ.face_rot] at h
      exact hYF h
    · have e5 : H.ρ.rot (H.ρ.rot (H.ρ.fdart e 2)) = (H.ρ.fdart e 1).symm := S12.rot_rot_fdart_succ H e 1
      rw [e5] at h
      exact hYT h
  · -- the vertex `e1`: faces `f`, `T1`, `X`
    have hv1 : H.ρ.fvert (H.ρ.fdart e 1).symm 1 = (H.ρ.fdart e 1).fst := H.ρ.fvert_symm_one e 1
    rw [hv1] at hvY
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart e 1) hvY with h | h | h
    · exact hYf (h.trans hf14)
    · rw [H.ρ.face_rot] at h
      exact hYT h
    · have e0 : H.ρ.rot (H.ρ.rot (H.ρ.fdart e (0 + 1))) = (H.ρ.fdart e 0).symm := S12.rot_rot_fdart_succ H e 0
      rw [e0] at h
      exact hXY h.symm
  · -- the apex `a` of `T1`: faces `F`, `X`, `T1`
    have e6 : (H.ρ.spoke e 2).symm = H.ρ.fdart (H.ρ.fdart e 1).symm 2 := (S12.fdart_symm_last H e 1 2 h1).symm
    have hva : H.ρ.fvert (H.ρ.fdart e 1).symm 2 = (H.ρ.fdart (H.ρ.fdart e 2).symm 2).fst := by
      show (H.ρ.fdart (H.ρ.fdart e 1).symm 2).fst = _
      rw [← e6]
      have h := H.ρ.snd_fdart (H.ρ.fdart e 2).symm 1
      rw [S12.fdart_symm_one] at h
      exact h
    rw [hva] at hvY
    obtain ⟨hXs, hYs⟩ := win_XY_sides H e h1 h2 h3
    rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart (H.ρ.fdart e 2).symm 2) hvY with h | h | h
    · rw [H.ρ.face_fdart] at h
      exact hYF h
    · rw [H.ρ.face_rot] at h
      have e7 : (H.ρ.fdart (H.ρ.fdart e 2).symm 2).symm =
          H.ρ.rot (H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 2).symm (2 + 1))) := (S12.rot_rot_fdart_succ H _ 2).symm
      rw [e7, H.ρ.face_rot, ← hXs] at h
      exact hXY h.symm
    · have e5 : H.ρ.rot (H.ρ.rot (H.ρ.fdart (H.ρ.fdart e 2).symm 2)) = (H.ρ.fdart (H.ρ.fdart e 2).symm 1).symm :=
        S12.rot_rot_fdart_succ H _ 1
      rw [e5, S12.fdart_symm_one, e6, H.ρ.face_fdart] at h
      exact hYT h

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.win_XY_ne
#print axioms Erdos64.Planar.Top.T54M.win_disj_T2
#print axioms Erdos64.Planar.Top.T54M.win_disj_T1
