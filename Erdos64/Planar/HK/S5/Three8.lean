/-
Erdős Problem 64 for cubic planar graphs: Lemma 5.2 for `3`-faces, input N2 (`hl4`), conditional
on the named semi-adjacency claim `hS6`.
-/
module

public import Erdos64.Planar.HK.S5.Three7
public import Erdos64.Planar.HK.S2.Item27
public import Erdos64.Planar.HK.S2.Item28
public import Erdos64.Planar.HK.S2.Rotate

/-!
# Lemma 5.2 for `3`-faces: the link input `hl4` of a `(6,6,6)` 3-face

For a `(6,6,6)` 3-face `d`, the receiver of the spoke at `j` is the Heckman–Krakovski face
`gFace d j` (`gFace_eq_receiver`). Its link leg is `1` when the receiver has length at least `9` and
is `Semi` to `f` (`three_lnk_six_six_six`). The receivers have no length `3`, `4` or `8`, and
`item27` (applied at `d`, `fdart d 1`, `fdart d 2`) gives two receivers of length at least `9`
(`three_six_count`).

The one input not proved here is the semi-adjacency of the receivers, `hS6`:
`face d ≠ gFace d j` and `¬ FaceAdj (face d) (gFace d j)` for `j < 3`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset Erdos64.Planar.HK.S2

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical

/-- The receiver of the spoke at `j` is the face `gFace d j`. -/
theorem gFace_eq_receiver (H : HK.HKData G) (d : G.Dart) (j : ℕ) :
    gFace H d j = H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d j).symm)) := by
  have e1 : H.ρ.fdart (Erdos64.Planar.HK.S2.ed H d j) 1 = H.ρ.spoke d j := by
    show H.ρ.facePerm (Erdos64.Planar.HK.S2.ed H d j) = _
    rw [H.ρ.facePerm_apply]
    unfold Erdos64.Planar.HK.S2.ed
    rw [Dart.symm_symm]
    rfl
  have e2 : H.ρ.fdart (Erdos64.Planar.HK.S2.ed H d j) 2 = H.ρ.rot (H.ρ.spoke d j).symm := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← fdart_fdart' H _ 1 1, e1]
    show H.ρ.facePerm (H.ρ.spoke d j) = _
    rw [H.ρ.facePerm_apply]
  unfold gFace RotationSystem.nbr
  rw [e2]
  exact (H.ρ.face_rot _).symm

/-- The link leg of a `(6,6,6)` 3-face at `j`, when the receiver is `Semi`: it is `1` if the
receiver has length at least `9`, and `0` otherwise. -/
theorem three_lnk_six_six_six (H : HK.HKData G) (d : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d) = 3) (h6 : ∀ k, nz H d k = 6) (j : ℕ)
    (hsemi : Semi H (H.ρ.face d) (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d j).symm)))) :
    lnk H (H.ρ.spoke d j) =
      if 9 ≤ H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d j).symm))) then 1 else 0 := by
  unfold lnk
  have hS' : Semi H (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d j))))
      (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d j).symm))) := by
    rw [rot_rot_spoke, H.ρ.face_fdart]
    exact hsemi
  rw [if_pos hS']
  simp [rot_rot_spoke, H.ρ.face_fdart, nz_fdart, h3, h6]

/-- A receiver of a `(6,6,6)` 3-face is not a `3`-face (`item23_three`, with the `6`-face
`nbr d j` adjacent to both). -/
theorem three_gFace_ne_three (H : HK.HKData G) (d : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d) = 3) (h6 : ∀ k, nz H d k = 6)
    (hS6 : ∀ j, j < 3 → H.ρ.face d ≠ gFace H d j ∧ ¬ H.FaceAdj (H.ρ.face d) (gFace H d j))
    (j : ℕ) (hj : j < 3) : H.ρ.faceLen (gFace H d j) ≠ 3 := by
  intro h
  have := H.item23_three (H.ρ.nbr d j) (H.ρ.face d) (gFace H d j) (h6 j) h3 h
    (H.faceAdj_comm (nbr_adj H d j).1) (faceAdj_gFace d j)
  exact (hS6 j hj).1 this

/-- The counting: at least two of the three receivers of a `(6,6,6)` 3-face have length `≥ 9`,
by `item27` at the three rotations of the base. -/
theorem three_six_count (H : HK.HKData G) (d : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d) = 3) (h6 : ∀ k, nz H d k = 6)
    (hS6 : ∀ j, j < 3 → H.ρ.face d ≠ gFace H d j ∧ ¬ H.FaceAdj (H.ρ.face d) (gFace H d j)) :
    (9 ≤ H.ρ.faceLen (gFace H d 0) ∧ 9 ≤ H.ρ.faceLen (gFace H d 1)) ∨
      (9 ≤ H.ρ.faceLen (gFace H d 0) ∧ 9 ≤ H.ρ.faceLen (gFace H d 2)) ∨
      (9 ≤ H.ρ.faceLen (gFace H d 1) ∧ 9 ≤ H.ρ.faceLen (gFace H d 2)) := by
  have hC : Conf H d := ⟨h3, h6 0, h6 1, h6 2⟩
  have hC1 : Conf H (H.ρ.fdart d 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [H.ρ.face_fdart]
      exact h3
    · rw [nbr_fdart]
      exact h6 1
    · rw [nbr_fdart]
      exact h6 2
    · rw [nbr_fdart]
      show H.ρ.faceLen (H.ρ.nbr d 3) = 6
      rw [three_nbr_period H d h3 0]
      exact h6 0
  have hC2 : Conf H (H.ρ.fdart d 2) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [H.ρ.face_fdart]
      exact h3
    · rw [nbr_fdart]
      exact h6 2
    · rw [nbr_fdart]
      show H.ρ.faceLen (H.ρ.nbr d 3) = 6
      rw [three_nbr_period H d h3 0]
      exact h6 0
    · rw [nbr_fdart]
      show H.ρ.faceLen (H.ρ.nbr d 4) = 6
      rw [three_nbr_period H d h3 1]
      exact h6 1
  -- the receivers of the rotated bases
  have g1 : ∀ i, gFace H (H.ρ.fdart d 1) i = gFace H d (i + 1) := fun i => gFace_fdart_one H d i
  have g2 : ∀ i, gFace H (H.ρ.fdart d 2) i = gFace H d (i + 2) := by
    intro i
    have e : H.ρ.fdart d 2 = H.ρ.fdart (H.ρ.fdart d 1) 1 := (fdart_fdart' H d 1 1).symm
    rw [e, gFace_fdart_one, gFace_fdart_one]
  have p3 : gFace H d 3 = gFace H d 0 := gFace_add_three hC 0
  have p4 : gFace H d 4 = gFace H d 1 := gFace_add_three hC 1
  have key0 : gFace H (H.ρ.fdart d 1) 0 = gFace H d 1 := g1 0
  have key1 : gFace H (H.ρ.fdart d 1) 1 = gFace H d 2 := g1 1
  have key2 : gFace H (H.ρ.fdart d 1) 2 = gFace H d 0 := (g1 2).trans p3
  have key0' : gFace H (H.ρ.fdart d 2) 0 = gFace H d 2 := g2 0
  have key1' : gFace H (H.ρ.fdart d 2) 1 = gFace H d 0 := (g2 1).trans p3
  have key2' : gFace H (H.ρ.fdart d 2) 2 = gFace H d 1 := (g2 2).trans p4
  -- the receivers are never of length 3, 4, 8
  have ne4 : ∀ i, H.ρ.faceLen (gFace H d i) ≠ 4 := fun i h =>
    H.faceLen_notMem_U7 _ (by rw [h]; simp [U7])
  have ne8 : ∀ i, H.ρ.faceLen (gFace H d i) ≠ 8 := fun i h =>
    H.faceLen_notMem_U7 _ (by rw [h]; simp [U7])
  have ne3 : ∀ i, i < 3 → H.ρ.faceLen (gFace H d i) ≠ 3 := fun i hi =>
    three_gFace_ne_three H d h3 h6 hS6 i hi
  have ge3 : ∀ i, 3 ≤ H.ρ.faceLen (gFace H d i) := fun i => H.three_le_faceLen _
  by_cases A : 5 ≤ H.ρ.faceLen (gFace H d 0) ∧ H.ρ.faceLen (gFace H d 0) ≤ 7
  · obtain ⟨b1, b2⟩ := item27 hC A
    exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  by_cases B : 5 ≤ H.ρ.faceLen (gFace H d 1) ∧ H.ρ.faceLen (gFace H d 1) ≤ 7
  · have hB' : 5 ≤ H.ρ.faceLen (gFace H (H.ρ.fdart d 1) 0) ∧
        H.ρ.faceLen (gFace H (H.ρ.fdart d 1) 0) ≤ 7 := by
      rw [key0]
      exact B
    obtain ⟨b1, b2⟩ := item27 hC1 hB'
    rw [key1] at b1
    rw [key2] at b2
    exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  by_cases C : 5 ≤ H.ρ.faceLen (gFace H d 2) ∧ H.ρ.faceLen (gFace H d 2) ≤ 7
  · have hC' : 5 ≤ H.ρ.faceLen (gFace H (H.ρ.fdart d 2) 0) ∧
        H.ρ.faceLen (gFace H (H.ρ.fdart d 2) 0) ≤ 7 := by
      rw [key0']
      exact C
    obtain ⟨b1, b2⟩ := item27 hC2 hC'
    rw [key1'] at b1
    rw [key2'] at b2
    exact Or.inl ⟨by omega, by omega⟩
  have all9_0 : 9 ≤ H.ρ.faceLen (gFace H d 0) := by
    have := ge3 0
    have := ne3 0 (by norm_num)
    have := ne4 0
    have := ne8 0
    omega
  have all9_1 : 9 ≤ H.ρ.faceLen (gFace H d 1) := by
    have := ge3 1
    have := ne3 1 (by norm_num)
    have := ne4 1
    have := ne8 1
    omega
  exact Or.inl ⟨all9_0, all9_1⟩

/-- Input N2, `hl4`: the three link legs of a `(6,6,6)` 3-face sum to at least `2`. -/
theorem three_hl4_of (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3)
    (h6 : ∀ k, nz H d k = 6)
    (hS6 : ∀ j, j < 3 → H.ρ.face d ≠ gFace H d j ∧ ¬ H.FaceAdj (H.ρ.face d) (gFace H d j)) :
    2 ≤ lnk H (H.ρ.spoke d 0) + lnk H (H.ρ.spoke d 1) + lnk H (H.ρ.spoke d 2) := by
  have lnkj : ∀ j, j < 3 → lnk H (H.ρ.spoke d j) =
      if 9 ≤ H.ρ.faceLen (gFace H d j) then 1 else 0 := by
    intro j hj
    have hsemi : Semi H (H.ρ.face d) (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d j).symm))) := by
      rw [← gFace_eq_receiver H d j]
      exact hS6 j hj
    rw [three_lnk_six_six_six H d h3 h6 j hsemi, gFace_eq_receiver]
  rw [lnkj 0 (by norm_num), lnkj 1 (by norm_num), lnkj 2 (by norm_num)]
  rcases three_six_count H d h3 h6 hS6 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    simp only [a, b, ↓reduceIte] <;> split_ifs <;> norm_num

/-- Input N2 in the form of `chStar_three_partial`: the `(6,6,6)` link sum, given the named
semi-adjacency claim `hS6` on the `(6,6,6)` receivers. -/
theorem three_hl4 (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3)
    (hS6 : nz H d 0 = 6 → nz H d 1 = 6 → nz H d 2 = 6 →
      ∀ j, j < 3 → H.ρ.face d ≠ gFace H d j ∧ ¬ H.FaceAdj (H.ρ.face d) (gFace H d j)) :
    nz H d 0 = 6 → nz H d 1 = 6 → nz H d 2 = 6 →
      2 ≤ lnk H (H.ρ.spoke d 0) + lnk H (H.ρ.spoke d 1) + lnk H (H.ρ.spoke d 2) :=
  fun h0 h1 h2 => three_hl4_of H d h3 (fun k => by
    rw [three_nz_mod H d h3 k]
    rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h | h | h <;>
      rw [h] <;> assumption) (hS6 h0 h1 h2)

/-- Lemma 5.2 for `3`-faces, conditional only on the named semi-adjacency claim `hS6` of the
`(6,6,6)` receivers (N2s). Everything else is proved. -/
theorem chStar_three_of_S6 (H : HK.HKData G) (d : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d) = 3)
    (hS6 : nz H d 0 = 6 → nz H d 1 = 6 → nz H d 2 = 6 →
      ∀ j, j < 3 → H.ρ.face d ≠ gFace H d j ∧ ¬ H.FaceAdj (H.ρ.face d) (gFace H d j)) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d)) ≤ 0 :=
  chStar_three_partial H d h3 (three_hl1 H d h3) (three_hl2 H d h3) (three_hl3 H d h3)
    (three_hl4 H d h3 hS6)

end Erdos64.Planar.HK.S5

end
