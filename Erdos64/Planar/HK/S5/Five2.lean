/-
Erdős Problem 64 for cubic planar graphs: Lemma 5.2 for faces of length `5`, cases 2 and 3.
-/
module

public import Erdos64.Planar.HK.S5.Five

/-!
# `5`-faces with one or two `3`-neighbours

Positional facts around a `5`-face `f = face d₀`: the vertex `fvert d₀ m` lies on `f`, `nbr d₀ m`
and `nbr d₀ (m+4)` only. A `3`-neighbour forces the far neighbour across the other edge at its
endpoint to have length at least `9` (`vertex_big`, `vertex_big'`), from Lemma 2.3 and Lemma 2.2
(`item23_two`, `item22_two`, `not_faceAdj_of_sum`) and `faceLen_notMem_U7`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical

theorem face_rot_rot_fdart_five (H : HK.HKData G) (d₀ : G.Dart)
    (h : H.ρ.faceLen (H.ρ.face d₀) = 5) (j : ℕ) :
    H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.fdart d₀ j))) = H.ρ.nbr d₀ (j + 4) := by
  rw [H.ρ.face_rot]
  exact face_spoke_five H d₀ h j

/-- The faces at the vertex `fvert d₀ m` of a `5`-face: `f` and the two neighbours at `m`. -/
theorem faces_at_five (H : HK.HKData G) (d₀ : G.Dart) (h : H.ρ.faceLen (H.ρ.face d₀) = 5)
    (m : ℕ) {F : H.ρ.Face} (hF : (H.ρ.fdart d₀ m).fst ∈ H.ρ.faceVerts F) :
    F = H.ρ.face d₀ ∨ F = H.ρ.nbr d₀ m ∨ F = H.ρ.nbr d₀ (m + 4) := by
  rcases H.ρ.face_eq_of_mem_faceVerts H.cubic (H.ρ.fdart d₀ m) hF with e | e | e
  · left
    rw [e, H.ρ.face_fdart]
  · right; left
    rw [e]
    exact H.ρ.face_spoke d₀ m
  · right; right
    rw [e]
    exact face_rot_rot_fdart_five H d₀ h m

/-- The two neighbours at the vertex `fvert d₀ m` are distinct and adjacent. -/
theorem nbr_adj_spoke (H : HK.HKData G) (d₀ : G.Dart) (h : H.ρ.faceLen (H.ρ.face d₀) = 5)
    (m : ℕ) : H.FaceAdj (H.ρ.nbr d₀ m) (H.ρ.nbr d₀ (m + 4)) ∧
      H.ρ.nbr d₀ m ≠ H.ρ.nbr d₀ (m + 4) := by
  refine ⟨⟨(H.ρ.spoke d₀ m).edge, ?_, ?_⟩, ?_⟩
  · rw [← H.ρ.face_spoke d₀ m]
    exact H.ρ.edge_mem_faceEdges _
  · rw [← face_spoke_five H d₀ h m]
    exact H.ρ.edge_mem_faceEdges_symm _
  · have hd := (faces_at_distinct H (H.ρ.fdart d₀ m)).2.2
    have e1 : H.ρ.face (H.ρ.rot (H.ρ.fdart d₀ m)) = H.ρ.nbr d₀ m := H.ρ.face_spoke d₀ m
    have e2 := face_rot_rot_fdart_five H d₀ h m
    rw [e1, e2] at hd
    exact hd

/-- Lemma 2.3 at a `3`-neighbour: the far neighbour across the other edge at the vertex
`fvert d₀ m` has length at least `9`. -/
theorem vertex_big (H : HK.HKData G) (d₀ : G.Dart) (h5 : H.ρ.faceLen (H.ρ.face d₀) = 5)
    (m : ℕ) (hm : H.ρ.faceLen (H.ρ.nbr d₀ m) = 3)
    (hx : H.ρ.faceLen (H.ρ.nbr d₀ (m + 4)) ≠ 3) : 9 ≤ H.ρ.faceLen (H.ρ.nbr d₀ (m + 4)) := by
  have h3 := H.three_le_faceLen (H.ρ.nbr d₀ (m + 4))
  have hU := H.faceLen_notMem_U7 (H.ρ.nbr d₀ (m + 4))
  have h4 : H.ρ.faceLen (H.ρ.nbr d₀ (m + 4)) ≠ 4 := fun h => hU (by rw [h]; decide)
  have h8 : H.ρ.faceLen (H.ρ.nbr d₀ (m + 4)) ≠ 8 := fun h => hU (by rw [h]; decide)
  have hA := nbr_adj H d₀ (m + 4)
  have h5x : H.ρ.faceLen (H.ρ.nbr d₀ (m + 4)) ≠ 5 := fun h =>
    H.item23_two (H.ρ.face d₀) (H.ρ.nbr d₀ (m + 4)) h5 h hA.2 hA.1
  have hsum := H.item22_two 3 (by norm_num) (by norm_num) (H.ρ.fdart d₀ m)
  have e1 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ m)) = 5 := by
    rw [H.ρ.face_fdart, h5]
  have e2 : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.fdart d₀ m))) = 3 := by
    rw [show H.ρ.face (H.ρ.rot (H.ρ.fdart d₀ m)) = H.ρ.nbr d₀ m from H.ρ.face_spoke d₀ m]
    exact hm
  have e3 : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.fdart d₀ m)))) =
      H.ρ.faceLen (H.ρ.nbr d₀ (m + 4)) := by
    rw [face_rot_rot_fdart_five H d₀ h5 m]
  rw [e1, e2, e3] at hsum
  have h6 : H.ρ.faceLen (H.ρ.nbr d₀ (m + 4)) ≠ 6 := fun h => hsum (by rw [h]; norm_num)
  have h7 : H.ρ.faceLen (H.ρ.nbr d₀ (m + 4)) ≠ 7 := fun h =>
    H.not_faceAdj_of_sum 3 (by norm_num) (by norm_num) (H.ρ.nbr d₀ m) (H.ρ.nbr d₀ (m + 4))
      (nbr_adj_spoke H d₀ h5 m).2 (by rw [hm, h]; norm_num) (nbr_adj_spoke H d₀ h5 m).1
  omega

/-- Lemma 2.3 at a `3`-neighbour, on the other side: the far neighbour `nbr d₀ m` is at least `9`. -/
theorem vertex_big' (H : HK.HKData G) (d₀ : G.Dart) (h5 : H.ρ.faceLen (H.ρ.face d₀) = 5)
    (m : ℕ) (hm : H.ρ.faceLen (H.ρ.nbr d₀ (m + 4)) = 3)
    (hx : H.ρ.faceLen (H.ρ.nbr d₀ m) ≠ 3) : 9 ≤ H.ρ.faceLen (H.ρ.nbr d₀ m) := by
  have h3 := H.three_le_faceLen (H.ρ.nbr d₀ m)
  have hU := H.faceLen_notMem_U7 (H.ρ.nbr d₀ m)
  have h4 : H.ρ.faceLen (H.ρ.nbr d₀ m) ≠ 4 := fun h => hU (by rw [h]; decide)
  have h8 : H.ρ.faceLen (H.ρ.nbr d₀ m) ≠ 8 := fun h => hU (by rw [h]; decide)
  have hA := nbr_adj H d₀ m
  have h5x : H.ρ.faceLen (H.ρ.nbr d₀ m) ≠ 5 := fun h =>
    H.item23_two (H.ρ.face d₀) (H.ρ.nbr d₀ m) h5 h hA.2 hA.1
  have hsum := H.item22_two 3 (by norm_num) (by norm_num) (H.ρ.fdart d₀ m)
  have e1 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ m)) = 5 := by
    rw [H.ρ.face_fdart, h5]
  have e2 : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.fdart d₀ m))) = H.ρ.faceLen (H.ρ.nbr d₀ m) := by
    rw [show H.ρ.face (H.ρ.rot (H.ρ.fdart d₀ m)) = H.ρ.nbr d₀ m from H.ρ.face_spoke d₀ m]
  have e3 : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.fdart d₀ m)))) = 3 := by
    rw [face_rot_rot_fdart_five H d₀ h5 m]
    exact hm
  rw [e1, e2, e3] at hsum
  have h6 : H.ρ.faceLen (H.ρ.nbr d₀ m) ≠ 6 := fun h => hsum (by rw [h]; norm_num)
  have h7 : H.ρ.faceLen (H.ρ.nbr d₀ m) ≠ 7 := fun h =>
    H.not_faceAdj_of_sum 3 (by norm_num) (by norm_num) (H.ρ.nbr d₀ (m + 4)) (H.ρ.nbr d₀ m)
      (nbr_adj_spoke H d₀ h5 m).2.symm (by rw [hm, h]; norm_num) (H.faceAdj_comm (nbr_adj_spoke H d₀ h5 m).1)
  omega

theorem ownVal_five_three_left (c : ℕ) (hc : 9 ≤ c) (r : Prop) (hr : ¬ r) :
    ownVal 5 3 c r = 0 := by
  unfold ownVal
  have h12 : ¬ P12 5 3 c := by unfold P12; omega
  have h13 : ¬ P13 5 3 c := by unfold P13; omega
  have h14 : P14 5 3 c := by unfold P14; omega
  rw [if_neg h12, if_neg h13, if_pos h14, if_neg hr, if_neg (show ¬ 9 ≤ 5 by norm_num)]

theorem ownVal_five_three_right (c : ℕ) (hc : 9 ≤ c) (r : Prop) (hr : ¬ r) :
    ownVal 5 c 3 r = 0 := by
  unfold ownVal
  have h12 : ¬ P12 5 c 3 := by unfold P12; omega
  have h13 : ¬ P13 5 c 3 := by unfold P13; omega
  have h14 : P14 5 c 3 := by unfold P14; omega
  rw [if_neg h12, if_neg h13, if_pos h14, if_neg hr, if_neg (show ¬ 9 ≤ 5 by norm_num)]

theorem ownVal_five_three_left_true (c : ℕ) (hc : 9 ≤ c) (r : Prop) (hr : r) :
    ownVal 5 3 c r = 1 / 3 := by
  unfold ownVal
  have h12 : ¬ P12 5 3 c := by unfold P12; omega
  have h13 : ¬ P13 5 3 c := by unfold P13; omega
  have h14 : P14 5 3 c := by unfold P14; omega
  rw [if_neg h12, if_neg h13, if_pos h14, if_pos hr, if_neg (show ¬ 9 ≤ 5 by norm_num),
    if_pos rfl]

theorem ownVal_five_three_right_true (c : ℕ) (hc : 9 ≤ c) (r : Prop) (hr : r) :
    ownVal 5 c 3 r = 1 / 3 := by
  unfold ownVal
  have h12 : ¬ P12 5 c 3 := by unfold P12; omega
  have h13 : ¬ P13 5 c 3 := by unfold P13; omega
  have h14 : P14 5 c 3 := by unfold P14; omega
  rw [if_neg h12, if_neg h13, if_pos h14, if_pos hr, if_neg (show ¬ 9 ≤ 5 by norm_num),
    if_pos rfl]

/-- A `3`-neighbour gives a zero direct amount out of a `5`-face (both branches of Rules 9, 10
need no `3`-neighbour). -/
theorem dir5_zero_of_three (H : HK.HKData G) (d : G.Dart) (k : ℕ) (hk : k < 5)
    (h : nz H d k = 3) : dir5 H d = 0 := by
  unfold dir5
  split_ifs with h1 h2
  · exact absurd h (h1.1 k hk)
  · exact absurd h (h2.1 k hk)
  · rfl

/-- A `3`-neighbour of the sender gives a zero link out of a `5`-face (Rule 11 needs six). -/
theorem lnk_zero_of_three_sender (H : HK.HKData G) (d : G.Dart) (k : ℕ) (hk : k < 5)
    (h5s : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) = 5)
    (h : nz H (H.ρ.rot (H.ρ.rot d)) k = 3) : lnk H d = 0 := by
  unfold lnk
  split_ifs <;> simp_all

theorem nbr_period5 (H : HK.HKData G) (d₀ : G.Dart) (h : H.ρ.faceLen (H.ρ.face d₀) = 5)
    (k : ℕ) : H.ρ.nbr d₀ (k + 5) = H.ρ.nbr d₀ k := by
  unfold RotationSystem.nbr
  rw [show k + 5 = k + H.ρ.faceLen (H.ρ.face d₀) by rw [h], H.ρ.fdart_add_faceLen]

/-- Rule 14(b) fails at the vertex `fvert d₀ m` when the `5`-face `f` has at most one `3`-neighbour. -/
theorem not_R14b_unique (H : HK.HKData G) (d₀ : G.Dart) (h5 : H.ρ.faceLen (H.ρ.face d₀) = 5)
    (m : ℕ)
    (hcount : ∀ g₁ g₂ : H.ρ.Face, H.ρ.faceLen g₁ = 3 → H.ρ.faceLen g₂ = 3 →
      H.FaceAdj (H.ρ.face d₀) g₁ → H.FaceAdj (H.ρ.face d₀) g₂ → g₁ = g₂) :
    ¬ R14b H (H.ρ.fdart d₀ m).fst := by
  rintro ⟨⟨F, hF5, hvF, g₁, g₂, hne, h31, h32, hadj1, hadj2, -⟩, -⟩
  rcases faces_at_five H d₀ h5 m hvF with hF | hF | hF
  · subst hF
    exact hne (hcount g₁ g₂ h31 h32 hadj1 hadj2)
  · exfalso
    rw [hF] at hF5
    exact (H.item23_two (H.ρ.face d₀) (H.ρ.nbr d₀ m) h5 hF5 (nbr_adj H d₀ m).2) (nbr_adj H d₀ m).1
  · exfalso
    rw [hF] at hF5
    exact (H.item23_two (H.ρ.face d₀) (H.ρ.nbr d₀ (m + 4)) h5 hF5 (nbr_adj H d₀ (m + 4)).2)
      (nbr_adj H d₀ (m + 4)).1

/-- [HK] Lemma 5.2, case 2 (blueprint §3.6 (5), Case 2): a `5`-face with exactly one `3`-neighbour
(the neighbour across the `0`-th edge) has modified charge `0`. -/
theorem chStar_five_case2 (H : HK.HKData G) (d₀ : G.Dart)
    (h5 : H.ρ.faceLen (H.ρ.face d₀) = 5)
    (h30 : nz H d₀ 0 = 3) (hno : ∀ k, 1 ≤ k → k ≤ 4 → nz H d₀ k ≠ 3) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0 := by
  have hno' : ∀ k, k % 5 ≠ 0 → nz H d₀ k ≠ 3 := fun k hk => by
    rw [nz_mod H d₀ h5 k]
    exact hno (k % 5) (by omega) (by omega)
  have hcount : ∀ g₁ g₂ : H.ρ.Face, H.ρ.faceLen g₁ = 3 → H.ρ.faceLen g₂ = 3 →
      H.FaceAdj (H.ρ.face d₀) g₁ → H.FaceAdj (H.ρ.face d₀) g₂ → g₁ = g₂ := by
    have key : ∀ g : H.ρ.Face, H.ρ.faceLen g = 3 → H.FaceAdj (H.ρ.face d₀) g →
        g = H.ρ.nbr d₀ 0 := by
      intro g hg3 hadj
      have hne : H.ρ.face d₀ ≠ g := by
        intro h
        rw [← h, h5] at hg3
        norm_num at hg3
      obtain ⟨k, hk, hkeq⟩ := adj_nbr H d₀ g hadj hne
      rw [hkeq] at hg3 ⊢
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rfl
      · exact absurd hg3 (hno k hk0 (by omega))
    intro g₁ g₂ h31 h32 a1 a2
    rw [key g₁ h31 a1, key g₂ h32 a2]
  have hdl : ∀ j ∈ range 5, dir H (H.ρ.fdart d₀ j) + lnk H (H.ρ.spoke d₀ j) = 0 := by
    intro j hj
    have hj5 : j < 5 := mem_range.1 hj
    have hk : (5 - j) % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have hk3 : nz H (H.ρ.fdart d₀ j) ((5 - j) % 5) = 3 := by
      rw [nz_fdart, nz_mod H d₀ h5 (j + (5 - j) % 5)]
      have h0 : (j + (5 - j) % 5) % 5 = 0 := by omega
      rw [h0]
      exact h30
    have hd0 : dir H (H.ρ.fdart d₀ j) = 0 := by
      rw [dir_fdart_five H d₀ h5 j]
      exact dir5_zero_of_three H _ _ hk hk3
    have hl0 : lnk H (H.ρ.spoke d₀ j) = 0 := by
      apply lnk_zero_of_three_sender H (H.ρ.spoke d₀ j) ((5 - j) % 5) hk
      · rw [rot_rot_spoke, H.ρ.face_fdart, h5]
      · rw [rot_rot_spoke]
        exact hk3
    rw [hd0, hl0, add_zero]
  have hownl : ∀ j ∈ range 5, ownAmt H (H.ρ.fdart d₀ j) + dir H (H.ρ.fdart d₀ j).symm +
      lnk H (H.ρ.spoke d₀ j).symm = ownAmt H (H.ρ.fdart d₀ j) := by
    intro j _
    have hd : dir H (H.ρ.fdart d₀ j).symm = 0 := by
      apply dir_recv
      rw [Dart.symm_symm, H.ρ.face_fdart, h5]
      norm_num
    have hl : lnk H (H.ρ.spoke d₀ j).symm = 0 := by
      apply lnk_recv
      rw [Dart.symm_symm, rot_rot_spoke, H.ρ.face_fdart, h5]
      norm_num
    rw [hd, hl]
    ring
  -- the vertices of the two endpoints of the 3-face edge
  have hc0 : 9 ≤ nz H d₀ (0 + 4) := vertex_big H d₀ h5 0 h30 (hno 4 (by norm_num) (by norm_num))
  have hr0 : ¬ R14b H (H.ρ.fdart d₀ 0).fst := not_R14b_unique H d₀ h5 0 hcount
  have o0 : ownAmt H (H.ρ.fdart d₀ 0) = 0 := by
    rw [ownAmt_fdart_five H d₀ h5 0, h30]
    exact ownVal_five_three_left _ hc0 _ hr0
  have h14 : nz H d₀ (1 + 4) = 3 := by
    unfold nz
    rw [show (1 : ℕ) + 4 = 0 + 5 from rfl, nbr_period5 H d₀ h5 0]
    exact h30
  have hc1 : 9 ≤ nz H d₀ 1 := vertex_big' H d₀ h5 1 h14 (hno 1 (by norm_num) (by norm_num))
  have hr1 : ¬ R14b H (H.ρ.fdart d₀ 1).fst := not_R14b_unique H d₀ h5 1 hcount
  have o1 : ownAmt H (H.ρ.fdart d₀ 1) = 0 := by
    rw [ownAmt_fdart_five H d₀ h5 1, h14]
    exact ownVal_five_three_right _ hc1 _ hr1
  have o2 : ownAmt H (H.ρ.fdart d₀ 2) = 1 / 3 := by
    rw [ownAmt_fdart_five H d₀ h5 2]
    exact ownVal_five_no3 _ _ (hno' 2 (by norm_num)) (hno' (2 + 4) (by norm_num)) _
  have o3 : ownAmt H (H.ρ.fdart d₀ 3) = 1 / 3 := by
    rw [ownAmt_fdart_five H d₀ h5 3]
    exact ownVal_five_no3 _ _ (hno' 3 (by norm_num)) (hno' (3 + 4) (by norm_num)) _
  have o4 : ownAmt H (H.ρ.fdart d₀ 4) = 1 / 3 := by
    rw [ownAmt_fdart_five H d₀ h5 4]
    exact ownVal_five_no3 _ _ (hno' 4 (by norm_num)) (hno' (4 + 4) (by norm_num)) _
  have hownsum : ∑ j ∈ range 5, ownAmt H (H.ρ.fdart d₀ j) = 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [o0, o1, o2, o3, o4]
    norm_num
  rw [chStar_face, h5, Finset.sum_eq_zero hdl, Finset.sum_congr rfl hownl, hownsum]
  norm_num

/-- `ownVal 5 x 3 r` is at most `1 / 3`. -/
theorem ownVal_five_x3_le (x : ℕ) (r : Prop) : ownVal 5 x 3 r ≤ 1 / 3 := by
  unfold ownVal
  have h12 : ¬ P12 5 x 3 := by unfold P12; omega
  have h13 : ¬ P13 5 x 3 := by unfold P13; omega
  by_cases h14 : P14 5 x 3 <;> by_cases hr : r <;> simp [h12, h13, h14, hr] <;> norm_num

/-- `ownVal 5 3 x r` is at most `1 / 3`. -/
theorem ownVal_five_3x_le (x : ℕ) (r : Prop) : ownVal 5 3 x r ≤ 1 / 3 := by
  unfold ownVal
  have h12 : ¬ P12 5 3 x := by unfold P12; omega
  have h13 : ¬ P13 5 3 x := by unfold P13; omega
  by_cases h14 : P14 5 3 x <;> by_cases hr : r <;> simp [h12, h13, h14, hr] <;> norm_num

theorem fvert_five_period (H : HK.HKData G) (d₀ : G.Dart)
    (h5 : H.ρ.faceLen (H.ρ.face d₀) = 5) (i : ℕ) :
    H.ρ.fvert d₀ (i + 5) = H.ρ.fvert d₀ i := by
  unfold RotationSystem.fvert
  rw [show i + 5 = i + H.ρ.faceLen (H.ρ.face d₀) by rw [h5], H.ρ.fdart_add_faceLen]

/-- The vertices `fvert d₀ 0` and `fvert d₀ 4` of a `5`-face are adjacent. -/
theorem adj_fvert_zero_four (H : HK.HKData G) (d₀ : G.Dart)
    (h5 : H.ρ.faceLen (H.ρ.face d₀) = 5) :
    G.Adj (H.ρ.fvert d₀ 0) (H.ρ.fvert d₀ 4) := by
  have h := H.ρ.adj_fvert_succ d₀ 4
  rw [show (4 : ℕ) + 1 = 0 + 5 from rfl, fvert_five_period H d₀ h5 0] at h
  exact h.symm

/-- A vertex adjacent to a vertex lying on no `3`-face does not satisfy Rule 14(b). -/
theorem not_R14b_of_witness (H : HK.HKData G) (v y : V) (hadj : G.Adj v y)
    (hy : ∀ F : H.ρ.Face, H.ρ.faceLen F = 3 → y ∉ H.ρ.faceVerts F) : ¬ R14b H v := by
  intro hR
  obtain ⟨F, hF, hyF⟩ := hR.2 y hadj
  exact hy F hF hyF

/-- On a `5`-face with no `3`-neighbour at the positions `3` and `4`, the vertex `fvert d₀ 4`
lies on no `3`-face. -/
theorem no3face_at_four (H : HK.HKData G) (d₀ : G.Dart)
    (h5 : H.ρ.faceLen (H.ρ.face d₀) = 5) (h33 : nz H d₀ 3 ≠ 3) (h34 : nz H d₀ 4 ≠ 3) :
    ∀ F : H.ρ.Face, H.ρ.faceLen F = 3 → H.ρ.fvert d₀ 4 ∉ H.ρ.faceVerts F := by
  intro F hF hmem
  rcases faces_at_five H d₀ h5 4 hmem with e | e | e
  · rw [e, h5] at hF
    norm_num at hF
  · rw [e] at hF
    exact h34 hF
  · have e8 : H.ρ.nbr d₀ (4 + 4) = H.ρ.nbr d₀ 3 := by
      rw [show (4 : ℕ) + 4 = 3 + 5 from rfl]
      exact nbr_period5 H d₀ h5 3
    rw [e, e8] at hF
    exact h33 hF

/-- [HK] Lemma 5.2, case 3 (blueprint §3.6 (5)): a `5`-face with `3`-neighbours at the positions
`0` and `2`, and none at `3` or `4`, has modified charge at most `0`. -/
theorem chStar_five_case3 (H : HK.HKData G) (d₀ : G.Dart)
    (h5 : H.ρ.faceLen (H.ρ.face d₀) = 5)
    (h30 : nz H d₀ 0 = 3) (h32 : nz H d₀ 2 = 3) (h33 : nz H d₀ 3 ≠ 3) (h34 : nz H d₀ 4 ≠ 3) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0 := by
  have hdl : ∀ j ∈ range 5, dir H (H.ρ.fdart d₀ j) + lnk H (H.ρ.spoke d₀ j) = 0 := by
    intro j hj
    have hj5 : j < 5 := mem_range.1 hj
    have hk : (5 - j) % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have hk3 : nz H (H.ρ.fdart d₀ j) ((5 - j) % 5) = 3 := by
      rw [nz_fdart, nz_mod H d₀ h5 (j + (5 - j) % 5)]
      have h0 : (j + (5 - j) % 5) % 5 = 0 := by omega
      rw [h0]
      exact h30
    have hd0 : dir H (H.ρ.fdart d₀ j) = 0 := by
      rw [dir_fdart_five H d₀ h5 j]
      exact dir5_zero_of_three H _ _ hk hk3
    have hl0 : lnk H (H.ρ.spoke d₀ j) = 0 := by
      apply lnk_zero_of_three_sender H (H.ρ.spoke d₀ j) ((5 - j) % 5) hk
      · rw [rot_rot_spoke, H.ρ.face_fdart, h5]
      · rw [rot_rot_spoke]
        exact hk3
    rw [hd0, hl0, add_zero]
  have hownl : ∀ j ∈ range 5, ownAmt H (H.ρ.fdart d₀ j) + dir H (H.ρ.fdart d₀ j).symm +
      lnk H (H.ρ.spoke d₀ j).symm = ownAmt H (H.ρ.fdart d₀ j) := by
    intro j _
    have hd : dir H (H.ρ.fdart d₀ j).symm = 0 := by
      apply dir_recv
      rw [Dart.symm_symm, H.ρ.face_fdart, h5]
      norm_num
    have hl : lnk H (H.ρ.spoke d₀ j).symm = 0 := by
      apply lnk_recv
      rw [Dart.symm_symm, rot_rot_spoke, H.ρ.face_fdart, h5]
      norm_num
    rw [hd, hl]
    ring
  have hc0 : 9 ≤ nz H d₀ (0 + 4) := vertex_big H d₀ h5 0 h30 h34
  have hr0 : ¬ R14b H (H.ρ.fdart d₀ 0).fst :=
    not_R14b_of_witness H (H.ρ.fdart d₀ 0).fst (H.ρ.fvert d₀ 4)
      (adj_fvert_zero_four H d₀ h5) (no3face_at_four H d₀ h5 h33 h34)
  have hr3 : ¬ R14b H (H.ρ.fdart d₀ 3).fst :=
    not_R14b_of_witness H (H.ρ.fdart d₀ 3).fst (H.ρ.fvert d₀ 4)
      (H.ρ.adj_fvert_succ d₀ 3) (no3face_at_four H d₀ h5 h33 h34)
  have hm7 : nz H d₀ (3 + 4) = 3 := by
    rw [show (3 : ℕ) + 4 = 2 + 5 from rfl, nz_period H d₀ h5 2]
    exact h32
  have h14 : nz H d₀ (1 + 4) = 3 := by
    rw [show (1 : ℕ) + 4 = 0 + 5 from rfl, nz_period H d₀ h5 0]
    exact h30
  have h84 : nz H d₀ (4 + 4) ≠ 3 := by
    rw [show (4 : ℕ) + 4 = 3 + 5 from rfl, nz_period H d₀ h5 3]
    exact h33
  have hc3 : 9 ≤ nz H d₀ 3 := vertex_big' H d₀ h5 3 hm7 h33
  have o0 : ownAmt H (H.ρ.fdart d₀ 0) = 0 := by
    rw [ownAmt_fdart_five H d₀ h5 0, h30]
    exact ownVal_five_three_left _ hc0 _ hr0
  have o1 : ownAmt H (H.ρ.fdart d₀ 1) ≤ 1 / 3 := by
    rw [ownAmt_fdart_five H d₀ h5 1, h14]
    exact ownVal_five_x3_le _ _
  have o2 : ownAmt H (H.ρ.fdart d₀ 2) ≤ 1 / 3 := by
    rw [ownAmt_fdart_five H d₀ h5 2, h32]
    exact ownVal_five_3x_le _ _
  have o3 : ownAmt H (H.ρ.fdart d₀ 3) = 0 := by
    rw [ownAmt_fdart_five H d₀ h5 3, hm7]
    exact ownVal_five_three_right _ hc3 _ hr3
  have o4 : ownAmt H (H.ρ.fdart d₀ 4) = 1 / 3 := by
    rw [ownAmt_fdart_five H d₀ h5 4]
    exact ownVal_five_no3 _ _ h34 h84 _
  have hownsum : ∑ j ∈ range 5, ownAmt H (H.ρ.fdart d₀ j) ≤ 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    linarith [o0, o1, o2, o3, o4]
  rw [chStar_face, h5, Finset.sum_eq_zero hdl, Finset.sum_congr rfl hownl]
  norm_num
  linarith [hownsum]

/-- Two `3`-neighbours of a `5`-face are never at consecutive positions (Lemma 2.3 (1)). -/
theorem nz_consec (H : HK.HKData G) (d₀ : G.Dart) (h5 : H.ρ.faceLen (H.ρ.face d₀) = 5)
    (m : ℕ) (hm : nz H d₀ m = 3) (hm1 : nz H d₀ (m + 1) = 3) : False := by
  obtain ⟨hadj, hne⟩ := nbr_adj_spoke H d₀ h5 (m + 1)
  have hper : H.ρ.nbr d₀ (m + 1 + 4) = H.ρ.nbr d₀ m := by
    rw [show m + 1 + 4 = m + 5 by omega]
    exact nbr_period5 H d₀ h5 m
  rw [hper] at hadj hne
  exact H.item23_one (H.ρ.nbr d₀ (m + 1)) (H.ρ.nbr d₀ m) hm1 hm hne hadj

theorem nz_succ4 (H : HK.HKData G) (d₀ : G.Dart) (h5 : H.ρ.faceLen (H.ρ.face d₀) = 5) :
    nz H d₀ (4 + 1) = nz H d₀ 0 := by
  rw [show (4 : ℕ) + 1 = 0 + 5 from rfl, nz_period H d₀ h5 0]

/-- [HK] Lemma 5.2 for a `5`-face with a `3`-neighbour at the position `0`. -/
theorem chStar_five_pos (H : HK.HKData G) (d₀ : G.Dart)
    (h5 : H.ρ.faceLen (H.ρ.face d₀) = 5) (h0 : nz H d₀ 0 = 3) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0 := by
  have hn1 : nz H d₀ 1 ≠ 3 := fun h => nz_consec H d₀ h5 0 h0 h
  have hn4 : nz H d₀ 4 ≠ 3 := fun h =>
    nz_consec H d₀ h5 4 h (by rw [nz_succ4 H d₀ h5]; exact h0)
  by_cases h2 : nz H d₀ 2 = 3
  · exact chStar_five_case3 H d₀ h5 h0 h2 (fun h => nz_consec H d₀ h5 2 h2 h) hn4
  · by_cases h3 : nz H d₀ 3 = 3
    · have key := chStar_five_case3 H (H.ρ.fdart d₀ 3) (by rw [H.ρ.face_fdart]; exact h5)
        (by rw [nz_fdart_zero]; exact h3)
        (by rw [nz_fdart, show (3 : ℕ) + 2 = 0 + 5 from rfl, nz_period H d₀ h5 0]; exact h0)
        (by rw [nz_fdart, show (3 : ℕ) + 3 = 1 + 5 from rfl, nz_period H d₀ h5 1]; exact hn1)
        (by rw [nz_fdart, show (3 : ℕ) + 4 = 2 + 5 from rfl, nz_period H d₀ h5 2]; exact h2)
      rw [H.ρ.face_fdart] at key
      exact key
    · have hno : ∀ k, 1 ≤ k → k ≤ 4 → nz H d₀ k ≠ 3 := by
        intro k hk1 hk4
        interval_cases k
        · exact hn1
        · exact h2
        · exact h3
        · exact hn4
      exact chStar_five_case2 H d₀ h5 h0 hno

/-- [HK] Lemma 5.2 for every `5`-face (blueprint §3.6 (5)). -/
theorem chStar_five (H : HK.HKData G) (d₀ : G.Dart) (h5 : H.ρ.faceLen (H.ρ.face d₀) = 5) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0 := by
  by_cases hS : ∃ k, k < 5 ∧ nz H d₀ k = 3
  · obtain ⟨a, -, ha⟩ := hS
    have key := chStar_five_pos H (H.ρ.fdart d₀ a) (by rw [H.ρ.face_fdart]; exact h5)
      (by rw [nz_fdart_zero]; exact ha)
    rw [H.ρ.face_fdart] at key
    exact key
  · refine chStar_five_case1 H d₀ ⟨h5, fun i hi => ?_⟩
    apply hS
    refine ⟨i % 5, Nat.mod_lt _ (by norm_num), ?_⟩
    rw [← nz_mod H d₀ h5 i]
    exact hi

end Erdos64.Planar.HK.S5

end
