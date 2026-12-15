/-
Erdős Problem 64 for cubic planar graphs: Lemma 5.2 for `3`-faces, conditional assembly.
-/
module

public import Erdos64.Planar.HK.S5.Three4
public import Erdos64.Planar.HK.S5.Three2

/-!
# Lemma 5.2 for `3`-faces: the assembly with named geometric inputs

`chStar_three_cond` proves `ch*(f) ≤ 0` for a `3`-face `f = face d₀` from `three_arith`, the
exclusions of `Three2`, and the reduction of `Three`. Its hypotheses are the geometric inputs that
are not yet proved in Lean:

* `hV4a, hV4b, hV4c` (claim G-b): the two Rule 4(b) values of the two `≥ 10` neighbours of a
  `(5, ≥10, ≥10)` 3-face sum to `1`;
* `hP5` (claim G-c): the Rule 5(b) condition is the same for the three darts of `f`;
* `hl1, hl2, hl3` (claim N3): a `(6,9,6)` sender has a link leg of at least `2/3`;
* `hl4` (claim N2): a `(6,6,6)` 3-face has link legs of total at least `2`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical

/-- A link leg is nonnegative. -/
theorem three_lnk_nonneg (H : HK.HKData G) (d : G.Dart) : 0 ≤ lnk H d := by
  unfold lnk
  split_ifs <;> norm_num

/-- The direct leg of a dart of a `3`-face is `dir3`. -/
theorem dir_three (H : HK.HKData G) (d : G.Dart) (h : H.ρ.faceLen (H.ρ.face d) = 3) :
    dir H d = dir3 H d := by
  unfold dir
  rw [if_pos h]

/-- Lemma 5.2 for `3`-faces, with the geometric inputs as hypotheses. -/
theorem chStar_three_cond (H : HK.HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3)
    (hV4a : nz H d₀ 0 = 5 → 10 ≤ nz H d₀ 1 → 10 ≤ nz H d₀ 2 →
      (if R4bcond H (H.ρ.fdart d₀ 1) then amt4b H (H.ρ.fdart d₀ 1) else 1 / 2) +
        (if R4bcond H (H.ρ.fdart d₀ 2) then amt4b H (H.ρ.fdart d₀ 2) else 1 / 2) = 1)
    (hV4b : nz H d₀ 1 = 5 → 10 ≤ nz H d₀ 2 → 10 ≤ nz H d₀ 0 →
      (if R4bcond H (H.ρ.fdart d₀ 2) then amt4b H (H.ρ.fdart d₀ 2) else 1 / 2) +
        (if R4bcond H (H.ρ.fdart d₀ 0) then amt4b H (H.ρ.fdart d₀ 0) else 1 / 2) = 1)
    (hV4c : nz H d₀ 2 = 5 → 10 ≤ nz H d₀ 0 → 10 ≤ nz H d₀ 1 →
      (if R4bcond H (H.ρ.fdart d₀ 0) then amt4b H (H.ρ.fdart d₀ 0) else 1 / 2) +
        (if R4bcond H (H.ρ.fdart d₀ 1) then amt4b H (H.ρ.fdart d₀ 1) else 1 / 2) = 1)
    (hP5 : R5bcond H (H.ρ.fdart d₀ 1) = R5bcond H (H.ρ.fdart d₀ 0) ∧
      R5bcond H (H.ρ.fdart d₀ 2) = R5bcond H (H.ρ.fdart d₀ 0))
    (hl1 : nz H d₀ 0 = 6 → nz H d₀ 1 = 9 → nz H d₀ 2 = 6 →
      2 / 3 ≤ lnk H (H.ρ.spoke d₀ 0))
    (hl2 : nz H d₀ 1 = 6 → nz H d₀ 2 = 9 → nz H d₀ 0 = 6 →
      2 / 3 ≤ lnk H (H.ρ.spoke d₀ 1))
    (hl3 : nz H d₀ 2 = 6 → nz H d₀ 0 = 9 → nz H d₀ 1 = 6 →
      2 / 3 ≤ lnk H (H.ρ.spoke d₀ 2))
    (hl4 : nz H d₀ 0 = 6 → nz H d₀ 1 = 6 → nz H d₀ 2 = 6 →
      2 ≤ lnk H (H.ρ.spoke d₀ 0) + lnk H (H.ρ.spoke d₀ 1) + lnk H (H.ρ.spoke d₀ 2)) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0 := by
  -- periodicity of the neighbour lengths of a 3-face
  have p3 : nz H d₀ 3 = nz H d₀ 0 := delta0_nz_three H d₀ h3 0
  have p4 : nz H d₀ 4 = nz H d₀ 1 := delta0_nz_three H d₀ h3 1
  -- the neighbour exclusions
  have ha3 : 3 ≤ nz H d₀ 0 := H.three_le_faceLen (H.ρ.nbr d₀ 0)
  have hb3 : 3 ≤ nz H d₀ 1 := H.three_le_faceLen (H.ρ.nbr d₀ 1)
  have hc3 : 3 ≤ nz H d₀ 2 := H.three_le_faceLen (H.ρ.nbr d₀ 2)
  have ha0 : nz H d₀ 0 ≠ 3 := three_nbr_ne_three H d₀ h3 0
  have hb0 : nz H d₀ 1 ≠ 3 := three_nbr_ne_three H d₀ h3 1
  have hc0 : nz H d₀ 2 ≠ 3 := three_nbr_ne_three H d₀ h3 2
  have ha4 : nz H d₀ 0 ≠ 4 := (three_nbr_ne_four_eight H d₀ 0).1
  have hb4 : nz H d₀ 1 ≠ 4 := (three_nbr_ne_four_eight H d₀ 1).1
  have hc4 : nz H d₀ 2 ≠ 4 := (three_nbr_ne_four_eight H d₀ 2).1
  have ha8 : nz H d₀ 0 ≠ 8 := (three_nbr_ne_four_eight H d₀ 0).2
  have hb8 : nz H d₀ 1 ≠ 8 := (three_nbr_ne_four_eight H d₀ 1).2
  have hc8 : nz H d₀ 2 ≠ 8 := (three_nbr_ne_four_eight H d₀ 2).2
  have ha7 : nz H d₀ 0 ≠ 7 := three_nbr_ne_seven H d₀ h3 0
  have hb7 : nz H d₀ 1 ≠ 7 := three_nbr_ne_seven H d₀ h3 1
  have hc7 : nz H d₀ 2 ≠ 7 := three_nbr_ne_seven H d₀ h3 2
  -- pair sums at the three vertices (j, j+2) of the 3-face
  have s0 : nz H d₀ 0 + nz H d₀ 2 ≠ 3 + 2 ^ 3 := three_pair_ne H d₀ h3 0 3 (by norm_num) (by norm_num)
  have s1 : nz H d₀ 1 + nz H d₀ 3 ≠ 3 + 2 ^ 3 := three_pair_ne H d₀ h3 1 3 (by norm_num) (by norm_num)
  have s2 : nz H d₀ 2 + nz H d₀ 4 ≠ 3 + 2 ^ 3 := three_pair_ne H d₀ h3 2 3 (by norm_num) (by norm_num)
  have t0 : nz H d₀ 0 + nz H d₀ 2 ≠ 3 + 2 ^ 4 := three_pair_ne H d₀ h3 0 4 (by norm_num) (by norm_num)
  have t1 : nz H d₀ 1 + nz H d₀ 3 ≠ 3 + 2 ^ 4 := three_pair_ne H d₀ h3 1 4 (by norm_num) (by norm_num)
  have t2 : nz H d₀ 2 + nz H d₀ 4 ≠ 3 + 2 ^ 4 := three_pair_ne H d₀ h3 2 4 (by norm_num) (by norm_num)
  rw [p3] at s1 t1
  rw [p4] at s2 t2
  norm_num at s0 s1 s2 t0 t1 t2
  have hab : nz H d₀ 0 + nz H d₀ 1 ≠ 11 := by omega
  have hbc : nz H d₀ 1 + nz H d₀ 2 ≠ 11 := by omega
  have hca : nz H d₀ 2 + nz H d₀ 0 ≠ 11 := by omega
  have hab' : nz H d₀ 0 + nz H d₀ 1 ≠ 19 := by omega
  have hbc' : nz H d₀ 1 + nz H d₀ 2 ≠ 19 := by omega
  have hca' : nz H d₀ 2 + nz H d₀ 0 ≠ 19 := by omega
  -- no two 5-neighbours and no two 9-neighbours
  have hab5 : ¬ (nz H d₀ 0 = 5 ∧ nz H d₀ 1 = 5) := fun ⟨e0, e1⟩ =>
    three_not_55 H d₀ h3 1 (show H.ρ.faceLen (H.ρ.nbr d₀ 1) = 5 from e1)
      (show H.ρ.faceLen (H.ρ.nbr d₀ (1 + 2)) = 5 from by
        show nz H d₀ 3 = 5
        rw [p3]
        exact e0)
  have hbc5 : ¬ (nz H d₀ 1 = 5 ∧ nz H d₀ 2 = 5) := fun ⟨e1, e2⟩ =>
    three_not_55 H d₀ h3 2 (show H.ρ.faceLen (H.ρ.nbr d₀ 2) = 5 from e2)
      (show H.ρ.faceLen (H.ρ.nbr d₀ (2 + 2)) = 5 from by
        show nz H d₀ 4 = 5
        rw [p4]
        exact e1)
  have hca5 : ¬ (nz H d₀ 2 = 5 ∧ nz H d₀ 0 = 5) := fun ⟨e2, e0⟩ =>
    three_not_55 H d₀ h3 0 (show H.ρ.faceLen (H.ρ.nbr d₀ 0) = 5 from e0)
      (show H.ρ.faceLen (H.ρ.nbr d₀ (0 + 2)) = 5 from e2)
  have hab9 : ¬ (nz H d₀ 0 = 9 ∧ nz H d₀ 1 = 9) := fun ⟨e0, e1⟩ =>
    three_not_99 H d₀ h3 1 (show H.ρ.faceLen (H.ρ.nbr d₀ 1) = 9 from e1)
      (show H.ρ.faceLen (H.ρ.nbr d₀ (1 + 2)) = 9 from by
        show nz H d₀ 3 = 9
        rw [p3]
        exact e0)
  have hbc9 : ¬ (nz H d₀ 1 = 9 ∧ nz H d₀ 2 = 9) := fun ⟨e1, e2⟩ =>
    three_not_99 H d₀ h3 2 (show H.ρ.faceLen (H.ρ.nbr d₀ 2) = 9 from e2)
      (show H.ρ.faceLen (H.ρ.nbr d₀ (2 + 2)) = 9 from by
        show nz H d₀ 4 = 9
        rw [p4]
        exact e1)
  have hca9 : ¬ (nz H d₀ 2 = 9 ∧ nz H d₀ 0 = 9) := fun ⟨e2, e0⟩ =>
    three_not_99 H d₀ h3 0 (show H.ρ.faceLen (H.ρ.nbr d₀ 0) = 9 from e0)
      (show H.ρ.faceLen (H.ρ.nbr d₀ (0 + 2)) = 9 from e2)
  -- the three arithmetic inputs and the arithmetic core
  have key := three_arith (nz H d₀ 0) (nz H d₀ 1) (nz H d₀ 2)
    (if R4bcond H (H.ρ.fdart d₀ 0) then amt4b H (H.ρ.fdart d₀ 0) else 1 / 2)
    (if R4bcond H (H.ρ.fdart d₀ 1) then amt4b H (H.ρ.fdart d₀ 1) else 1 / 2)
    (if R4bcond H (H.ρ.fdart d₀ 2) then amt4b H (H.ρ.fdart d₀ 2) else 1 / 2)
    (lnk H (H.ρ.spoke d₀ 0)) (lnk H (H.ρ.spoke d₀ 1)) (lnk H (H.ρ.spoke d₀ 2))
    (R5bcond H (H.ρ.fdart d₀ 0))
    ha3 ha0 ha4 ha7 ha8 hb3 hb0 hb4 hb7 hb8 hc3 hc0 hc4 hc7 hc8
    hab hab' hbc hbc' hca hca' hab5 hab9 hbc5 hbc9 hca5 hca9
    hV4a hV4b hV4c (three_lnk_nonneg H _) (three_lnk_nonneg H _) (three_lnk_nonneg H _) hl1 hl2 hl3 hl4
  -- the three direct legs and the three own amounts
  have d0 : dir H (H.ρ.fdart d₀ 0) = dir3 H (H.ρ.fdart d₀ 0) :=
    dir_three H _ (by rw [H.ρ.face_fdart]; exact h3)
  have d1 : dir H (H.ρ.fdart d₀ 1) = dir3 H (H.ρ.fdart d₀ 1) :=
    dir_three H _ (by rw [H.ρ.face_fdart]; exact h3)
  have d2 : dir H (H.ρ.fdart d₀ 2) = dir3 H (H.ρ.fdart d₀ 2) :=
    dir_three H _ (by rw [H.ρ.face_fdart]; exact h3)
  have o0 : ownAmt H (H.ρ.fdart d₀ 0) = ownF (nz H d₀ 0) (nz H d₀ 2) := by
    rw [ownAmt_three H d₀ h3 0, ownVal_three_eq]
    rfl
  have o1 : ownAmt H (H.ρ.fdart d₀ 1) = ownF (nz H d₀ 1) (nz H d₀ 0) := by
    rw [ownAmt_three H d₀ h3 1, ownVal_three_eq]
    unfold ownF
    rw [show (1 : ℕ) + 2 = 3 from rfl, p3]
  have o2 : ownAmt H (H.ρ.fdart d₀ 2) = ownF (nz H d₀ 2) (nz H d₀ 1) := by
    rw [ownAmt_three H d₀ h3 2, ownVal_three_eq]
    unfold ownF
    rw [show (2 : ℕ) + 2 = 4 from rfl, p4]
  rw [chStar_three_reduce H d₀ h3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, d0, d1, d2, o0, o1, o2,
    dir3_eq_T3, nz_fdart, Nat.reduceAdd, p3, p4, hP5.1, hP5.2]
  linarith [key]

end Erdos64.Planar.HK.S5

end
