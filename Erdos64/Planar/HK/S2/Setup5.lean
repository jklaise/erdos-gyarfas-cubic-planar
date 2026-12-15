/-
Erdős Problem 64 for cubic planar graphs: the setting S2.2A of Heckman–Krakovski §2.2 (a 5-face
with no adjacent 3-face), first part (track H2b3; blueprint `BLUEPRINT_HK_S2_2026-11-29.md`).
-/
module

public import Erdos64.Planar.HK.S2.BaseItems

/-!
# The setting S2.2A: a 5-face with no adjacent 3-face

Let `H : HK.HKData G` and let `d₀` be a dart whose face has length `5`, such that no face of
length `3` is adjacent to it (`Pent H d₀`). Write `x i = H.ρ.fvert d₀ i` and `y i = yv H d₀ i`
(the head of the spoke at `x i`). The dart `ed H d₀ i` is the reverse of the `i`-th dart of the
face; its face is the neighbour `H.ρ.nbr d₀ i`. Indices are taken mod `5`.

Every statement is first proved for the base dart `d₀`. A statement about index `i` is the
base statement for the rotated dart `H.ρ.fdart d₀ i` (`fdart_fdart`), because the `k`-th vertex of
that dart is `x (i + k)`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S2.Setup5

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The reverse of the `i`-th dart of the face of `d₀`. Its face is `H.ρ.nbr d₀ i`. -/
def ed (H : HK.HKData G) (d₀ : G.Dart) (i : ℕ) : G.Dart := (H.ρ.fdart d₀ i).symm

/-- The vertex `y i`: the head of the spoke at the vertex `x i = H.ρ.fvert d₀ i`. -/
def yv (H : HK.HKData G) (d₀ : G.Dart) (i : ℕ) : V := (H.ρ.spoke d₀ i).snd

/-- The setting S2.2A: the face of `d₀` has length `5`, and no face of length `3` is adjacent to
it. The faces adjacent to it are the neighbours `H.ρ.nbr d₀ i`. -/
structure Pent (H : HK.HKData G) (d₀ : G.Dart) : Prop where
  /-- The face of `d₀` has length `5`. -/
  len5 : H.ρ.faceLen (H.ρ.face d₀) = 5
  /-- No neighbour of the face of `d₀` has length `3`. -/
  no3 : ∀ i : ℕ, H.ρ.faceLen (H.ρ.nbr d₀ i) ≠ 3

section Local

variable {H : HK.HKData G} {d₀ : G.Dart}

/-! ### Rotation and periodicity -/

theorem fdart_fdart (i k : ℕ) : H.ρ.fdart (H.ρ.fdart d₀ i) k = H.ρ.fdart d₀ (i + k) := by
  unfold RotationSystem.fdart
  rw [add_comm, Function.iterate_add_apply]

theorem fdart_add_five (hP : Pent H d₀) (i : ℕ) : H.ρ.fdart d₀ (i + 5) = H.ρ.fdart d₀ i := by
  have h := H.ρ.fdart_add_faceLen d₀ i
  rwa [hP.len5] at h

theorem fvert_add_five (hP : Pent H d₀) (i : ℕ) : H.ρ.fvert d₀ (i + 5) = H.ρ.fvert d₀ i := by
  unfold RotationSystem.fvert
  rw [fdart_add_five hP i]

theorem spoke_add_five (hP : Pent H d₀) (i : ℕ) : H.ρ.spoke d₀ (i + 5) = H.ρ.spoke d₀ i := by
  unfold RotationSystem.spoke
  rw [fdart_add_five hP i]

theorem yv_add_five (hP : Pent H d₀) (i : ℕ) : yv H d₀ (i + 5) = yv H d₀ i := by
  unfold yv
  rw [spoke_add_five hP i]

/-- The rotated dart `H.ρ.fdart d₀ i` is again a setting S2.2A. -/
theorem pent_fdart (hP : Pent H d₀) (i : ℕ) : Pent H (H.ρ.fdart d₀ i) where
  len5 := by rw [H.ρ.face_fdart]; exact hP.len5
  no3 k := by
    have h : H.ρ.nbr (H.ρ.fdart d₀ i) k = H.ρ.nbr d₀ (i + k) := by
      unfold RotationSystem.nbr
      rw [fdart_fdart]
    rw [h]
    exact hP.no3 _

/-! ### The walk of the faces next to `f`, and the spokes -/

theorem rot_spoke_succ (j : ℕ) :
    H.ρ.rot (H.ρ.spoke d₀ (j + 1)) = (H.ρ.fdart d₀ j).symm := by
  rw [RotationSystem.spoke, H.ρ.fdart_succ, RotationSystem.facePerm_apply,
    H.ρ.rot_rot_rot H.cubic]

theorem fdart_ed_one (i : ℕ) : H.ρ.fdart (ed H d₀ i) 1 = H.ρ.spoke d₀ i := by
  rw [RotationSystem.fdart, Function.iterate_one, RotationSystem.facePerm_apply, ed,
    Dart.symm_symm]
  rfl

theorem fvert_ed_zero (i : ℕ) : H.ρ.fvert (ed H d₀ i) 0 = H.ρ.fvert d₀ (i + 1) :=
  H.ρ.snd_fdart d₀ i

theorem fvert_ed_one (i : ℕ) : H.ρ.fvert (ed H d₀ i) 1 = H.ρ.fvert d₀ i := by
  change (H.ρ.fdart (ed H d₀ i) 1).fst = _
  rw [fdart_ed_one]
  exact H.ρ.fst_spoke d₀ i

theorem fvert_ed_two (i : ℕ) : H.ρ.fvert (ed H d₀ i) 2 = yv H d₀ i := by
  change (H.ρ.fdart (ed H d₀ i) 2).fst = _
  have h2 : H.ρ.fdart (ed H d₀ i) 2 = H.ρ.facePerm (H.ρ.fdart (ed H d₀ i) 1) :=
    H.ρ.fdart_succ (ed H d₀ i) 1
  rw [h2, H.ρ.fst_facePerm, fdart_ed_one]
  rfl

/-- The vertex at the last position `m` of the face of `ed H d₀ i` (which has length `m + 1`) is
`y (i + 1)`. -/
theorem fvert_ed_last {i m : ℕ} (hm : H.ρ.faceLen (H.ρ.face (ed H d₀ i)) = m + 1) :
    H.ρ.fvert (ed H d₀ i) m = yv H d₀ (i + 1) := by
  have h1 : H.ρ.fdart (ed H d₀ i) (m + 1) = ed H d₀ i := by
    have h := H.ρ.fdart_add_faceLen (ed H d₀ i) 0
    rw [hm, zero_add] at h
    exact h
  have h2 : H.ρ.facePerm ((H.ρ.spoke d₀ (i + 1)).symm) = ed H d₀ i := by
    rw [RotationSystem.facePerm_apply, Dart.symm_symm, rot_spoke_succ]
    rfl
  have h3 : H.ρ.fdart (ed H d₀ i) m = (H.ρ.spoke d₀ (i + 1)).symm := by
    apply H.ρ.facePerm.injective
    rw [← H.ρ.fdart_succ, h1, h2]
  change (H.ρ.fdart (ed H d₀ i) m).fst = _
  exact congrArg (fun e : G.Dart => e.fst) h3

theorem face_ed (i : ℕ) : H.ρ.face (ed H d₀ i) = H.ρ.nbr d₀ i := rfl

theorem face_spoke' (i : ℕ) : H.ρ.face (H.ρ.spoke d₀ i) = H.ρ.nbr d₀ i :=
  H.ρ.face_spoke d₀ i

theorem face_spoke_symm' (i : ℕ) : H.ρ.face (H.ρ.spoke d₀ (i + 1)).symm = H.ρ.nbr d₀ i :=
  H.ρ.face_spoke_succ_symm d₀ H.cubic i

/-- The spoke at `x i` is not the dart of the face. -/
theorem spoke_ne_fdart (i : ℕ) : H.ρ.spoke d₀ i ≠ H.ρ.fdart d₀ i :=
  H.ρ.rot_ne_self H.cubic _

/-- The spoke at `x i` joins `x i` and `y i`. -/
theorem adj_spoke (i : ℕ) : G.Adj (H.ρ.fvert d₀ i) (yv H d₀ i) := by
  have h := (H.ρ.spoke d₀ i).adj
  rw [H.ρ.fst_spoke] at h
  exact h

/-- The faces of `ed`: `ed H d₀ i` joins `x (i+1)` to `x i`, the edge of `f` shared with
`nbr d₀ i`. -/
theorem adj_fvert_succ' (i : ℕ) : G.Adj (H.ρ.fvert d₀ i) (H.ρ.fvert d₀ (i + 1)) :=
  H.ρ.adj_fvert_succ d₀ i

/-! ### Distinct vertices of `f` and the four cycles of length `4` -/

theorem fvert_inj (hP : Pent H d₀) {i j : ℕ} (hi : i < 5) (hj : j < 5)
    (h : H.ρ.fvert d₀ i = H.ρ.fvert d₀ j) : i = j :=
  H.ρ.fvert_injOn d₀ (H.faceCycle _) (by rw [hP.len5]; exact hi)
    (by rw [hP.len5]; exact hj) h

theorem fvert_five (hP : Pent H d₀) : H.ρ.fvert d₀ 5 = H.ρ.fvert d₀ 0 :=
  fvert_add_five hP 0

theorem adj_40 (hP : Pent H d₀) : G.Adj (H.ρ.fvert d₀ 4) (H.ρ.fvert d₀ 0) := by
  have h := H.ρ.adj_fvert_succ d₀ 4
  rw [show (4 : ℕ) + 1 = 5 from rfl, fvert_five hP] at h
  exact h

theorem adj_01 : G.Adj (H.ρ.fvert d₀ 0) (H.ρ.fvert d₀ 1) := H.ρ.adj_fvert_succ d₀ 0

theorem adj_12 : G.Adj (H.ρ.fvert d₀ 1) (H.ρ.fvert d₀ 2) := H.ρ.adj_fvert_succ d₀ 1

theorem adj_23 : G.Adj (H.ρ.fvert d₀ 2) (H.ρ.fvert d₀ 3) := H.ρ.adj_fvert_succ d₀ 2

theorem adj_34 : G.Adj (H.ρ.fvert d₀ 3) (H.ρ.fvert d₀ 4) := H.ρ.adj_fvert_succ d₀ 3

/-- A cycle of length `4` (a list of four distinct vertices, consecutive ones adjacent, and the
last one adjacent to the first) contradicts `noU7`. -/
theorem noU7_four {a b c d : V} (H : HK.HKData G) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hda : G.Adj d a) (hn : [a, b, c, d].Nodup) : False :=
  H.noU7 _ (isCyc_of_isChain (x := a) (by simp) hn (by simp) (by simp [hab, hbc, hcd, hda]))
    (by simp [U7])

/-! ### [HK] 2.2A (b): the third neighbour `y i` is not on `f` -/

theorem y_ne_x0 : yv H d₀ 0 ≠ H.ρ.fvert d₀ 0 := by
  intro h
  exact (H.ρ.spoke d₀ 0).adj.ne (by rw [H.ρ.fst_spoke]; exact h.symm)

theorem y_ne_x1 : yv H d₀ 0 ≠ H.ρ.fvert d₀ 1 := by
  intro h
  apply H.ρ.rot_ne_self H.cubic (H.ρ.fdart d₀ 0)
  change H.ρ.spoke d₀ 0 = H.ρ.fdart d₀ 0
  exact Dart.ext _ _ (Prod.ext (H.ρ.fst_spoke d₀ 0) (h.trans (H.ρ.snd_fdart d₀ 0).symm))

theorem y_ne_x4 (hP : Pent H d₀) : yv H d₀ 0 ≠ H.ρ.fvert d₀ 4 := by
  intro h
  have hr : H.ρ.rot (H.ρ.spoke d₀ 0) = (H.ρ.fdart d₀ 4).symm := by
    rw [← spoke_add_five hP 0]
    exact rot_spoke_succ 4
  have hs : H.ρ.spoke d₀ 0 = (H.ρ.fdart d₀ 4).symm := by
    refine Dart.ext _ _ (Prod.ext ?_ ?_)
    · rw [show (H.ρ.spoke d₀ 0).fst = H.ρ.fvert d₀ 0 from H.ρ.fst_spoke d₀ 0]
      change H.ρ.fvert d₀ 0 = (H.ρ.fdart d₀ 4).snd
      rw [H.ρ.snd_fdart]
      exact (fvert_add_five hP 0).symm
    · exact h
  apply H.ρ.rot_ne_self H.cubic (H.ρ.spoke d₀ 0)
  rw [hr, hs]

theorem y_ne_x2 (hP : Pent H d₀) : yv H d₀ 0 ≠ H.ρ.fvert d₀ 2 := by
  intro h
  have hA : G.Adj (H.ρ.fvert d₀ 0) (H.ρ.fvert d₀ 2) := h ▸ adj_spoke 0
  have hn : [H.ρ.fvert d₀ 0, H.ρ.fvert d₀ 2, H.ρ.fvert d₀ 3, H.ρ.fvert d₀ 4].Nodup := by
    have h02 : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 2 := fun e => by
      have := fvert_inj hP (i := 0) (j := 2) (by norm_num) (by norm_num) e
      omega
    have h03 : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 3 := fun e => by
      have := fvert_inj hP (i := 0) (j := 3) (by norm_num) (by norm_num) e
      omega
    have h04 : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 4 := fun e => by
      have := fvert_inj hP (i := 0) (j := 4) (by norm_num) (by norm_num) e
      omega
    have h23 : H.ρ.fvert d₀ 2 ≠ H.ρ.fvert d₀ 3 := fun e => by
      have := fvert_inj hP (i := 2) (j := 3) (by norm_num) (by norm_num) e
      omega
    have h24 : H.ρ.fvert d₀ 2 ≠ H.ρ.fvert d₀ 4 := fun e => by
      have := fvert_inj hP (i := 2) (j := 4) (by norm_num) (by norm_num) e
      omega
    have h34 : H.ρ.fvert d₀ 3 ≠ H.ρ.fvert d₀ 4 := fun e => by
      have := fvert_inj hP (i := 3) (j := 4) (by norm_num) (by norm_num) e
      omega
    simp [h02, h03, h04, h23, h24, h34]
  exact noU7_four H hA adj_23 adj_34 (adj_40 hP) hn

theorem y_ne_x3 (hP : Pent H d₀) : yv H d₀ 0 ≠ H.ρ.fvert d₀ 3 := by
  intro h
  have hA : G.Adj (H.ρ.fvert d₀ 0) (H.ρ.fvert d₀ 3) := h ▸ adj_spoke 0
  have hn : [H.ρ.fvert d₀ 0, H.ρ.fvert d₀ 3, H.ρ.fvert d₀ 2, H.ρ.fvert d₀ 1].Nodup := by
    have h03 : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 3 := fun e => by
      have := fvert_inj hP (i := 0) (j := 3) (by norm_num) (by norm_num) e
      omega
    have h02 : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 2 := fun e => by
      have := fvert_inj hP (i := 0) (j := 2) (by norm_num) (by norm_num) e
      omega
    have h01 : H.ρ.fvert d₀ 0 ≠ H.ρ.fvert d₀ 1 := fun e => by
      have := fvert_inj hP (i := 0) (j := 1) (by norm_num) (by norm_num) e
      omega
    have h32 : H.ρ.fvert d₀ 3 ≠ H.ρ.fvert d₀ 2 := fun e => by
      have := fvert_inj hP (i := 3) (j := 2) (by norm_num) (by norm_num) e
      omega
    have h31 : H.ρ.fvert d₀ 3 ≠ H.ρ.fvert d₀ 1 := fun e => by
      have := fvert_inj hP (i := 3) (j := 1) (by norm_num) (by norm_num) e
      omega
    have h21 : H.ρ.fvert d₀ 2 ≠ H.ρ.fvert d₀ 1 := fun e => by
      have := fvert_inj hP (i := 2) (j := 1) (by norm_num) (by norm_num) e
      omega
    simp [h03, h02, h01, h32, h31, h21]
  exact noU7_four H hA adj_23.symm adj_12.symm adj_01.symm hn

/-! ### Labels of the rotated darts -/

theorem spoke_fdart (i k : ℕ) : H.ρ.spoke (H.ρ.fdart d₀ i) k = H.ρ.spoke d₀ (i + k) := by
  unfold RotationSystem.spoke
  rw [fdart_fdart]

theorem fvert_fdart (i k : ℕ) : H.ρ.fvert (H.ρ.fdart d₀ i) k = H.ρ.fvert d₀ (i + k) := by
  unfold RotationSystem.fvert
  rw [fdart_fdart]

theorem yv_fdart (i k : ℕ) : yv H (H.ρ.fdart d₀ i) k = yv H d₀ (i + k) := by
  unfold yv
  rw [spoke_fdart]

/-- The index-`j` versions of the facts about `y` and its neighbours (rotation of the base facts). -/
theorem y_ne_self_gen (j : ℕ) : yv H d₀ j ≠ H.ρ.fvert d₀ j := by
  have h := y_ne_x0 (H := H) (d₀ := H.ρ.fdart d₀ j)
  rwa [yv_fdart, fvert_fdart, Nat.add_zero] at h

theorem y_ne_next_gen (j : ℕ) : yv H d₀ j ≠ H.ρ.fvert d₀ (j + 1) := by
  have h := y_ne_x1 (H := H) (d₀ := H.ρ.fdart d₀ j)
  rwa [yv_fdart, fvert_fdart, Nat.add_zero] at h

theorem y_ne_prev_gen (hP : Pent H d₀) (j : ℕ) : yv H d₀ j ≠ H.ρ.fvert d₀ (j + 4) := by
  have h := y_ne_x4 (pent_fdart hP j)
  rwa [yv_fdart, fvert_fdart, Nat.add_zero] at h

theorem y_ne_two_gen (hP : Pent H d₀) (j : ℕ) : yv H d₀ j ≠ H.ρ.fvert d₀ (j + 2) := by
  have h := y_ne_x2 (pent_fdart hP j)
  rwa [yv_fdart, fvert_fdart, Nat.add_zero] at h

theorem y_ne_three_gen (hP : Pent H d₀) (j : ℕ) : yv H d₀ j ≠ H.ρ.fvert d₀ (j + 3) := by
  have h := y_ne_x3 (pent_fdart hP j)
  rwa [yv_fdart, fvert_fdart, Nat.add_zero] at h

/-! ### The faces next to `f` -/

theorem F_normal (hP : Pent H d₀) : H.Normal (H.ρ.face d₀) :=
  H.normal_of_faceLen_le (by rw [hP.len5]; norm_num)

/-- A neighbour of `f` is not `f`. -/
theorem nbr_ne_F (k : ℕ) : H.ρ.nbr d₀ k ≠ H.ρ.face d₀ := by
  have h := H.face_ne_face_symm (H.ρ.fdart d₀ k)
  rw [H.ρ.face_fdart] at h
  exact fun e => h e.symm

/-- Consecutive neighbours of `f` are distinct: the two darts with tail `x (k+1)` of a common face
would be equal, which gives `y (k+1) = x k`, against `y_ne_prev_gen`. -/
theorem nbr_ne_succ (hP : Pent H d₀) (k : ℕ) : H.ρ.nbr d₀ k ≠ H.ρ.nbr d₀ (k + 1) := by
  intro h
  have hd1 : (H.ρ.fdart d₀ k).symm ∈ H.ρ.darts (H.ρ.nbr d₀ k) := H.ρ.mem_darts.2 rfl
  have hd2 : H.ρ.spoke d₀ (k + 1) ∈ H.ρ.darts (H.ρ.nbr d₀ k) :=
    H.ρ.mem_darts.2 ((H.ρ.face_spoke d₀ (k + 1)).trans h.symm)
  have hfst : (H.ρ.fdart d₀ k).symm.fst = (H.ρ.spoke d₀ (k + 1)).fst := by
    rw [H.ρ.fst_spoke]
    exact H.ρ.snd_fdart d₀ k
  have heq := H.faceCycle _ _ hd1 _ hd2 hfst
  have hy : yv H d₀ (k + 1) = H.ρ.fvert d₀ k := congrArg (fun d : G.Dart => d.snd) heq.symm
  have h6 : H.ρ.fvert d₀ (k + 1 + 4) = H.ρ.fvert d₀ k := by
    rw [show k + 1 + 4 = k + 5 by omega]
    exact fvert_add_five hP k
  exact y_ne_prev_gen hP (k + 1) (hy.trans h6.symm)

/-- A vertex common to `f` and its neighbour `nbr d₀ k` is `x k` or `x (k+1)`. -/
theorem inter_F_nbr (hP : Pent H d₀) (k : ℕ) {w : V}
    (hw : w ∈ H.ρ.faceVerts (H.ρ.face d₀)) (hw' : w ∈ H.ρ.faceVerts (H.ρ.nbr d₀ k)) :
    w = H.ρ.fvert d₀ k ∨ w = H.ρ.fvert d₀ (k + 1) := by
  have hF : H.Normal (H.ρ.face (H.ρ.fdart d₀ k)) :=
    H.normal_of_faceLen_le (by rw [H.ρ.face_fdart, hP.len5]; norm_num)
  have hw1 : w ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.fdart d₀ k)) := by
    rw [H.ρ.face_fdart]
    exact hw
  rcases H.common_vertex_two_faces (H.ρ.fdart d₀ k) (Or.inl hF) hw1 hw' with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [H.ρ.snd_fdart] at h; exact h)

/-- Consecutive neighbours `nbr d₀ k`, `nbr d₀ (k+1)`, if one of them is normal, share exactly the
vertices `x (k+1)` and `y (k+1)` (the spoke at `x (k+1)` is their common edge). -/
theorem inter_nbr_succ (k : ℕ) (hn : H.Normal (H.ρ.nbr d₀ k) ∨ H.Normal (H.ρ.nbr d₀ (k + 1)))
    {w : V} (hw : w ∈ H.ρ.faceVerts (H.ρ.nbr d₀ k))
    (hw' : w ∈ H.ρ.faceVerts (H.ρ.nbr d₀ (k + 1))) :
    w = H.ρ.fvert d₀ (k + 1) ∨ w = yv H d₀ (k + 1) := by
  have hn' : H.ρ.face (H.ρ.spoke d₀ (k + 1)) ∉ H.exc ∨
      H.ρ.face (H.ρ.spoke d₀ (k + 1)).symm ∉ H.exc := by
    rw [face_spoke', face_spoke_symm']
    exact hn.symm
  have hxf : w ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke d₀ (k + 1))) := by
    rw [face_spoke']
    exact hw'
  have hxg : w ∈ H.ρ.faceVerts (H.ρ.face (H.ρ.spoke d₀ (k + 1)).symm) := by
    rw [face_spoke_symm']
    exact hw
  rcases H.common_vertex_two_faces _ hn' hxf hxg with h | h
  · exact Or.inl (by rw [H.ρ.fst_spoke] at h; exact h)
  · exact Or.inr h

/-- [HK] 2.2B (e): every neighbour of `f` has length at least `6`. -/
theorem six_le_nbr (hP : Pent H d₀) (k : ℕ) : 6 ≤ H.ρ.faceLen (H.ρ.nbr d₀ k) := by
  have hn3 := hP.no3 k
  have hU := H.faceLen_notMem_U7 (H.ρ.nbr d₀ k)
  have h3 := H.three_le_faceLen (H.ρ.nbr d₀ k)
  by_contra hlt
  rcases (show H.ρ.faceLen (H.ρ.nbr d₀ k) = 3 ∨ H.ρ.faceLen (H.ρ.nbr d₀ k) = 4 ∨
      H.ρ.faceLen (H.ρ.nbr d₀ k) = 5 by omega) with h | h | h
  · exact hn3 h
  · exact hU (by rw [h]; simp [U7])
  · have hne : H.ρ.face d₀ ≠ H.ρ.nbr d₀ k := fun e => nbr_ne_F k e.symm
    have hadj : H.FaceAdj (H.ρ.face d₀) (H.ρ.nbr d₀ k) := by
      refine ⟨(H.ρ.fdart d₀ k).edge, ?_, H.ρ.edge_mem_faceEdges_symm _⟩
      have := H.ρ.edge_mem_faceEdges (H.ρ.fdart d₀ k)
      rwa [H.ρ.face_fdart] at this
    exact H.item23_two _ _ hP.len5 h hne hadj

end Local

end Erdos64.Planar.HK.S2.Setup5
