/-
Erdős Problem 64 for cubic planar graphs: Lemma 5.2 for `3`-faces, the inputs G-c and G-b.
-/
module

public import Erdos64.Planar.HK.S5.Three5

/-!
# Lemma 5.2 for `3`-faces: the inputs `hP5` (G-c) and `hV4` (G-b)

* `three_hP5`: the Rule 5(b) condition is the same on the three darts of a `3`-face (the faces are
  the same, reindexed by the rotation).
* `three_V4_sum`: for a `3`-face `d` with neighbour lengths `(5, ≥10, ≥10)`, the two Rule 4(b)
  values of the two `≥10` darts sum to `1`. Both darts see the same `5`-neighbour; the two
  `amt4b` values are `5/6, 1/6` or `1/2, 1/2` in every branch.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical

/-- The neighbour faces of a `3`-face are `3`-periodic. -/
theorem three_nbr_period (H : HK.HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) (k : ℕ) :
    H.ρ.nbr d₀ (k + 3) = H.ρ.nbr d₀ k := by
  unfold RotationSystem.nbr
  rw [show k + 3 = k + H.ρ.faceLen (H.ρ.face d₀) by omega, H.ρ.fdart_add_faceLen]

/-- The darts of a `3`-face are `3`-periodic. -/
theorem three_fdart_period (H : HK.HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) (k : ℕ) :
    H.ρ.fdart d₀ (k + 3) = H.ρ.fdart d₀ k := by
  rw [show k + 3 = k + H.ρ.faceLen (H.ρ.face d₀) by omega, H.ρ.fdart_add_faceLen]

/-- Neighbour lengths of a `3`-face are read modulo `3`. -/
theorem three_nz_mod (H : HK.HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) (m : ℕ) : nz H d₀ m = nz H d₀ (m % 3) := by
  have key : ∀ q r : ℕ, nz H d₀ (r + 3 * q) = nz H d₀ r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show r + 3 * (q + 1) = (r + 3 * q) + 3 by ring, delta0_nz_three H d₀ h3, ih]
  have h := key (m / 3) (m % 3)
  rw [Nat.mod_add_div] at h
  exact h

/-- Neighbour faces of a `3`-face are read modulo `3`. -/
theorem three_nbr_mod (H : HK.HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) (m : ℕ) : H.ρ.nbr d₀ m = H.ρ.nbr d₀ (m % 3) := by
  have key : ∀ q r : ℕ, H.ρ.nbr d₀ (r + 3 * q) = H.ρ.nbr d₀ r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show r + 3 * (q + 1) = (r + 3 * q) + 3 by ring, three_nbr_period H d₀ h3, ih]
  have h := key (m / 3) (m % 3)
  rw [Nat.mod_add_div] at h
  exact h

/-- A shift of a relation that is `3`-periodic in both arguments does not change an existential
over `p, q < 3`. -/
theorem three_exists_shift {Q : ℕ → ℕ → Prop} (hQ : ∀ m n, Q m n ↔ Q (m % 3) (n % 3))
    (s : ℕ) :
    (∃ p q, p < 3 ∧ q < 3 ∧ Q (s + p) (s + q)) ↔ (∃ p q, p < 3 ∧ q < 3 ∧ Q p q) := by
  constructor
  · rintro ⟨p, q, -, -, h⟩
    exact ⟨(s + p) % 3, (s + q) % 3, Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num),
      (hQ _ _).1 h⟩
  · rintro ⟨p', q', hp', hq', h⟩
    refine ⟨(p' + 2 * s) % 3, (q' + 2 * s) % 3, Nat.mod_lt _ (by norm_num),
      Nat.mod_lt _ (by norm_num), ?_⟩
    have e1 : (s + (p' + 2 * s) % 3) % 3 = p' := by omega
    have e2 : (s + (q' + 2 * s) % 3) % 3 = q' := by omega
    rw [hQ, e1, e2]
    exact h

/-- The Rule 5(b) condition is the same on every dart of a `3`-face. -/
theorem three_R5_shift (H : HK.HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) (s : ℕ) :
    R5bcond H (H.ρ.fdart d₀ s) ↔ R5bcond H d₀ := by
  unfold R5bcond
  simp only [nz_fdart, nbr_fdart, RotationSystem.face_fdart]
  exact three_exists_shift (Q := fun m n => nz H d₀ m = 5 ∧ nz H d₀ n = 9 ∧
      ∃ g : H.ρ.Face, H.ρ.faceLen g = 3 ∧ g ≠ H.ρ.face d₀ ∧ Adjc H (H.ρ.nbr d₀ m) g ∧
        Adjc H (H.ρ.nbr d₀ n) g)
    (fun m n => by
      rw [three_nz_mod H d₀ h3 m, three_nz_mod H d₀ h3 n, three_nbr_mod H d₀ h3 m,
        three_nbr_mod H d₀ h3 n]) s

/-- Input G-c (`hP5`): the Rule 5(b) condition of the darts `fdart d₀ 1, fdart d₀ 2` equals the
one of `d₀`. -/
theorem three_hP5 (H : HK.HKData G) (d₀ : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) :
    R5bcond H (H.ρ.fdart d₀ 1) = R5bcond H (H.ρ.fdart d₀ 0) ∧
      R5bcond H (H.ρ.fdart d₀ 2) = R5bcond H (H.ρ.fdart d₀ 0) :=
  ⟨propext (three_R5_shift H d₀ h3 1), propext (three_R5_shift H d₀ h3 2)⟩

/-! ### The Rule 4(b) values of a `(5, ≥10, ≥10)` 3-face -/

/-- The `3`-faces `g ≠ face d` adjacent to the `5`-neighbour `nbr d 0`. -/
def Qd (H : HK.HKData G) (d : G.Dart) (g : H.ρ.Face) : Prop :=
  H.ρ.faceLen g = 3 ∧ g ≠ H.ρ.face d ∧ Adjc H (H.ρ.nbr d 0) g

/-- The `dis4` witness of the dart `fdart d 1` at the `≥10` neighbour `nbr d 1`. -/
def DD1 (H : HK.HKData G) (d : G.Dart) : Prop :=
  ∃ g, Qd H d g ∧ Disjoint (H.ρ.faceVerts (H.ρ.nbr d 1)) (H.ρ.faceVerts g)

/-- The `dis4` witness at the `≥10` neighbour `nbr d 2`. -/
def DD2 (H : HK.HKData G) (d : G.Dart) : Prop :=
  ∃ g, Qd H d g ∧ Disjoint (H.ρ.faceVerts (H.ρ.nbr d 2)) (H.ρ.faceVerts g)

/-- `R4bcond` at the dart `fdart d 1`: the `5`-neighbour is `nbr d 0`. -/
theorem three_R4_one (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3)
    (h5 : nz H d 0 = 5) (h1 : 10 ≤ nz H d 1) (h2 : 10 ≤ nz H d 2) :
    R4bcond H (H.ρ.fdart d 1) ↔ ∃ g, Qd H d g := by
  have n3 : nz H d 3 = nz H d 0 := delta0_nz_three H d h3 0
  have b3 : H.ρ.nbr d 3 = H.ρ.nbr d 0 := three_nbr_period H d h3 0
  unfold R4bcond
  constructor
  · rintro ⟨p, hp, h5p, g, hg, hgf, hadj⟩
    rw [nz_fdart] at h5p
    rw [H.ρ.face_fdart] at hgf
    rw [nbr_fdart] at hadj
    interval_cases p
    · exfalso
      have e : nz H d 1 = 5 := h5p
      omega
    · exfalso
      have e : nz H d 2 = 5 := h5p
      omega
    · exact ⟨g, hg, hgf, by rw [← b3]; exact hadj⟩
  · rintro ⟨g, hg, hgf, hadj⟩
    refine ⟨2, by norm_num, ?_, g, hg, ?_, ?_⟩
    · rw [nz_fdart]
      show nz H d 3 = 5
      rw [n3]
      exact h5
    · rw [H.ρ.face_fdart]
      exact hgf
    · rw [nbr_fdart]
      show Adjc H (H.ρ.nbr d 3) g
      rw [b3]
      exact hadj

/-- `R4bcond` at the dart `fdart d 2`: the `5`-neighbour is `nbr d 0` again. -/
theorem three_R4_two (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3)
    (h5 : nz H d 0 = 5) (h1 : 10 ≤ nz H d 1) (h2 : 10 ≤ nz H d 2) :
    R4bcond H (H.ρ.fdart d 2) ↔ ∃ g, Qd H d g := by
  have n3 : nz H d 3 = nz H d 0 := delta0_nz_three H d h3 0
  have n4 : nz H d 4 = nz H d 1 := delta0_nz_three H d h3 1
  have b3 : H.ρ.nbr d 3 = H.ρ.nbr d 0 := three_nbr_period H d h3 0
  unfold R4bcond
  constructor
  · rintro ⟨p, hp, h5p, g, hg, hgf, hadj⟩
    rw [nz_fdart] at h5p
    rw [H.ρ.face_fdart] at hgf
    rw [nbr_fdart] at hadj
    interval_cases p
    · exfalso
      have e : nz H d 2 = 5 := h5p
      omega
    · exact ⟨g, hg, hgf, by rw [← b3]; exact hadj⟩
    · exfalso
      have e : nz H d 4 = 5 := h5p
      omega
  · rintro ⟨g, hg, hgf, hadj⟩
    refine ⟨1, by norm_num, ?_, g, hg, ?_, ?_⟩
    · rw [nz_fdart]
      show nz H d 3 = 5
      rw [n3]
      exact h5
    · rw [H.ρ.face_fdart]
      exact hgf
    · rw [nbr_fdart]
      show Adjc H (H.ρ.nbr d 3) g
      rw [b3]
      exact hadj

/-- `dis4` at the dart `fdart d 1`. -/
theorem three_dis4_one (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3)
    (h5 : nz H d 0 = 5) (h1 : 10 ≤ nz H d 1) (h2 : 10 ≤ nz H d 2) (x : ℕ) :
    dis4 H (H.ρ.fdart d 1) x ↔
      ∃ g, Qd H d g ∧ Disjoint (H.ρ.faceVerts (H.ρ.nbr d (1 + x))) (H.ρ.faceVerts g) := by
  have n3 : nz H d 3 = nz H d 0 := delta0_nz_three H d h3 0
  have b3 : H.ρ.nbr d 3 = H.ρ.nbr d 0 := three_nbr_period H d h3 0
  unfold dis4
  rw [H.ρ.face_fdart]
  constructor
  · rintro ⟨g, hg, hgf, ⟨p, hp, h5p, hadj⟩, hdis⟩
    rw [nz_fdart] at h5p
    rw [nbr_fdart] at hadj hdis
    interval_cases p
    · exfalso
      have e : nz H d 1 = 5 := h5p
      omega
    · exfalso
      have e : nz H d 2 = 5 := h5p
      omega
    · exact ⟨g, ⟨hg, hgf, by rw [← b3]; exact hadj⟩, hdis⟩
  · rintro ⟨g, ⟨hg, hgf, hadj⟩, hdis⟩
    refine ⟨g, hg, hgf, ⟨2, by norm_num, ?_, ?_⟩, ?_⟩
    · rw [nz_fdart]
      show nz H d 3 = 5
      rw [n3]
      exact h5
    · rw [nbr_fdart]
      show Adjc H (H.ρ.nbr d 3) g
      rw [b3]
      exact hadj
    · rw [nbr_fdart]
      exact hdis

/-- `dis4` at the dart `fdart d 2`. -/
theorem three_dis4_two (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3)
    (h5 : nz H d 0 = 5) (h1 : 10 ≤ nz H d 1) (h2 : 10 ≤ nz H d 2) (x : ℕ) :
    dis4 H (H.ρ.fdart d 2) x ↔
      ∃ g, Qd H d g ∧ Disjoint (H.ρ.faceVerts (H.ρ.nbr d (2 + x))) (H.ρ.faceVerts g) := by
  have n3 : nz H d 3 = nz H d 0 := delta0_nz_three H d h3 0
  have n4 : nz H d 4 = nz H d 1 := delta0_nz_three H d h3 1
  have b3 : H.ρ.nbr d 3 = H.ρ.nbr d 0 := three_nbr_period H d h3 0
  unfold dis4
  rw [H.ρ.face_fdart]
  constructor
  · rintro ⟨g, hg, hgf, ⟨p, hp, h5p, hadj⟩, hdis⟩
    rw [nz_fdart] at h5p
    rw [nbr_fdart] at hadj hdis
    interval_cases p
    · exfalso
      have e : nz H d 2 = 5 := h5p
      omega
    · exact ⟨g, ⟨hg, hgf, by rw [← b3]; exact hadj⟩, hdis⟩
    · exfalso
      have e : nz H d 4 = 5 := h5p
      omega
  · rintro ⟨g, ⟨hg, hgf, hadj⟩, hdis⟩
    refine ⟨g, hg, hgf, ⟨1, by norm_num, ?_, ?_⟩, ?_⟩
    · rw [nz_fdart]
      show nz H d 3 = 5
      rw [n3]
      exact h5
    · rw [nbr_fdart]
      show Adjc H (H.ρ.nbr d 3) g
      rw [b3]
      exact hadj
    · rw [nbr_fdart]
      exact hdis

theorem three_dis4_fd1_zero (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3)
    (h5 : nz H d 0 = 5) (h1 : 10 ≤ nz H d 1) (h2 : 10 ≤ nz H d 2) :
    dis4 H (H.ρ.fdart d 1) 0 ↔ DD1 H d :=
  three_dis4_one H d h3 h5 h1 h2 0

theorem three_dis4_fd1_one (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3)
    (h5 : nz H d 0 = 5) (h1 : 10 ≤ nz H d 1) (h2 : 10 ≤ nz H d 2) :
    dis4 H (H.ρ.fdart d 1) 1 ↔ DD2 H d :=
  three_dis4_one H d h3 h5 h1 h2 1

theorem three_dis4_fd2_zero (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3)
    (h5 : nz H d 0 = 5) (h1 : 10 ≤ nz H d 1) (h2 : 10 ≤ nz H d 2) :
    dis4 H (H.ρ.fdart d 2) 0 ↔ DD2 H d :=
  three_dis4_two H d h3 h5 h1 h2 0

theorem three_dis4_fd2_two (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3)
    (h5 : nz H d 0 = 5) (h1 : 10 ≤ nz H d 1) (h2 : 10 ≤ nz H d 2) :
    dis4 H (H.ρ.fdart d 2) 2 ↔ DD1 H d := by
  rw [three_dis4_two H d h3 h5 h1 h2 2]
  have b4 : H.ρ.nbr d (2 + 2) = H.ρ.nbr d 1 := three_nbr_period H d h3 1
  unfold DD1
  rw [b4]

/-- The Rule 4(b) amount of the dart `fdart d 1`: its receivers are `nbr d 1` and `nbr d 2`. -/
theorem three_amt_fd1 (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3)
    (h5 : nz H d 0 = 5) (h1 : 10 ≤ nz H d 1) (h2 : 10 ≤ nz H d 2) :
    amt4b H (H.ρ.fdart d 1) =
      if DD1 H d ∧ ¬ DD2 H d then 5 / 6 else if DD2 H d ∧ ¬ DD1 H d then 1 / 6 else 1 / 2 := by
  have hk : nz H (H.ρ.fdart d 1) 1 ≠ 5 := by
    rw [nz_fdart]
    have e : nz H d (1 + 1) = nz H d 2 := rfl
    rw [e]
    omega
  unfold amt4b
  simp only [hk, ↓reduceIte, three_dis4_fd1_zero H d h3 h5 h1 h2,
    three_dis4_fd1_one H d h3 h5 h1 h2]

/-- The Rule 4(b) amount of the dart `fdart d 2`: its receivers are `nbr d 2` and `nbr d 1`. -/
theorem three_amt_fd2 (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3)
    (h5 : nz H d 0 = 5) (h1 : 10 ≤ nz H d 1) (h2 : 10 ≤ nz H d 2) :
    amt4b H (H.ρ.fdart d 2) =
      if DD2 H d ∧ ¬ DD1 H d then 5 / 6 else if DD1 H d ∧ ¬ DD2 H d then 1 / 6 else 1 / 2 := by
  have hk : nz H (H.ρ.fdart d 2) 1 = 5 := by
    rw [nz_fdart]
    show nz H d 3 = 5
    rw [delta0_nz_three H d h3 0]
    exact h5
  unfold amt4b
  simp only [hk, ↓reduceIte, three_dis4_fd2_zero H d h3 h5 h1 h2,
    three_dis4_fd2_two H d h3 h5 h1 h2]

/-- Input G-b, in the form of `three_V4_sum`: the two Rule 4(b) values of the `≥10` darts of a
`(5, ≥10, ≥10)` 3-face sum to `1`. -/
theorem three_V4_sum (H : HK.HKData G) (d : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d) = 3)
    (h5 : nz H d 0 = 5) (h1 : 10 ≤ nz H d 1) (h2 : 10 ≤ nz H d 2) :
    (if R4bcond H (H.ρ.fdart d 1) then amt4b H (H.ρ.fdart d 1) else 1 / 2) +
      (if R4bcond H (H.ρ.fdart d 2) then amt4b H (H.ρ.fdart d 2) else 1 / 2) = 1 := by
  by_cases hR : ∃ g, Qd H d g
  · have r1 : R4bcond H (H.ρ.fdart d 1) := (three_R4_one H d h3 h5 h1 h2).2 hR
    have r2 : R4bcond H (H.ρ.fdart d 2) := (three_R4_two H d h3 h5 h1 h2).2 hR
    rw [if_pos r1, if_pos r2, three_amt_fd1 H d h3 h5 h1 h2, three_amt_fd2 H d h3 h5 h1 h2]
    by_cases hD1 : DD1 H d <;> by_cases hD2 : DD2 H d <;> norm_num [hD1, hD2]
  · have r1 : ¬ R4bcond H (H.ρ.fdart d 1) := fun h => hR ((three_R4_one H d h3 h5 h1 h2).1 h)
    have r2 : ¬ R4bcond H (H.ρ.fdart d 2) := fun h => hR ((three_R4_two H d h3 h5 h1 h2).1 h)
    rw [if_neg r1, if_neg r2]
    norm_num

/-- G-b for the base dart `d₀`: the hypothesis `hV4a` of `chStar_three_cond`. -/
theorem three_hV4a (H : HK.HKData G) (d₀ : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) :
    nz H d₀ 0 = 5 → 10 ≤ nz H d₀ 1 → 10 ≤ nz H d₀ 2 →
      (if R4bcond H (H.ρ.fdart d₀ 1) then amt4b H (H.ρ.fdart d₀ 1) else 1 / 2) +
        (if R4bcond H (H.ρ.fdart d₀ 2) then amt4b H (H.ρ.fdart d₀ 2) else 1 / 2) = 1 :=
  fun h5 h1 h2 => three_V4_sum H d₀ h3 h5 h1 h2

/-- G-b for the rotated base dart `fdart d₀ 1`: the hypothesis `hV4b`. -/
theorem three_hV4b (H : HK.HKData G) (d₀ : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) :
    nz H d₀ 1 = 5 → 10 ≤ nz H d₀ 2 → 10 ≤ nz H d₀ 0 →
      (if R4bcond H (H.ρ.fdart d₀ 2) then amt4b H (H.ρ.fdart d₀ 2) else 1 / 2) +
        (if R4bcond H (H.ρ.fdart d₀ 0) then amt4b H (H.ρ.fdart d₀ 0) else 1 / 2) = 1 := by
  intro h5 h1 h2
  have h3' : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ 1)) = 3 := by
    rw [H.ρ.face_fdart]
    exact h3
  have h5' : nz H (H.ρ.fdart d₀ 1) 0 = 5 := by
    rw [nz_fdart]
    exact h5
  have h1' : 10 ≤ nz H (H.ρ.fdart d₀ 1) 1 := by
    rw [nz_fdart]
    exact h1
  have h2' : 10 ≤ nz H (H.ρ.fdart d₀ 1) 2 := by
    rw [nz_fdart]
    show 10 ≤ nz H d₀ 3
    rw [delta0_nz_three H d₀ h3 0]
    exact h2
  have key := three_V4_sum H (H.ρ.fdart d₀ 1) h3' h5' h1' h2'
  have f3 : H.ρ.fdart d₀ 3 = H.ρ.fdart d₀ 0 := three_fdart_period H d₀ h3 0
  simp only [fdart_fdart', Nat.reduceAdd, f3] at key
  exact key

/-- G-b for the rotated base dart `fdart d₀ 2`: the hypothesis `hV4c`. -/
theorem three_hV4c (H : HK.HKData G) (d₀ : G.Dart) (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) :
    nz H d₀ 2 = 5 → 10 ≤ nz H d₀ 0 → 10 ≤ nz H d₀ 1 →
      (if R4bcond H (H.ρ.fdart d₀ 0) then amt4b H (H.ρ.fdart d₀ 0) else 1 / 2) +
        (if R4bcond H (H.ρ.fdart d₀ 1) then amt4b H (H.ρ.fdart d₀ 1) else 1 / 2) = 1 := by
  intro h5 h1 h2
  have h3' : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ 2)) = 3 := by
    rw [H.ρ.face_fdart]
    exact h3
  have h5' : nz H (H.ρ.fdart d₀ 2) 0 = 5 := by
    rw [nz_fdart]
    exact h5
  have h1' : 10 ≤ nz H (H.ρ.fdart d₀ 2) 1 := by
    rw [nz_fdart]
    show 10 ≤ nz H d₀ 3
    rw [delta0_nz_three H d₀ h3 0]
    exact h1
  have h2' : 10 ≤ nz H (H.ρ.fdart d₀ 2) 2 := by
    rw [nz_fdart]
    show 10 ≤ nz H d₀ 4
    rw [delta0_nz_three H d₀ h3 1]
    exact h2
  have key := three_V4_sum H (H.ρ.fdart d₀ 2) h3' h5' h1' h2'
  have f3 : H.ρ.fdart d₀ 3 = H.ρ.fdart d₀ 0 := three_fdart_period H d₀ h3 0
  have f4 : H.ρ.fdart d₀ 4 = H.ρ.fdart d₀ 1 := three_fdart_period H d₀ h3 1
  simp only [fdart_fdart', Nat.reduceAdd, f3, f4] at key
  exact key

/-- The inputs G-c and G-b, with the link inputs `hl1–hl4` still hypotheses. -/
theorem chStar_three_partial (H : HK.HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3)
    (hl1 : nz H d₀ 0 = 6 → nz H d₀ 1 = 9 → nz H d₀ 2 = 6 →
      2 / 3 ≤ lnk H (H.ρ.spoke d₀ 0))
    (hl2 : nz H d₀ 1 = 6 → nz H d₀ 2 = 9 → nz H d₀ 0 = 6 →
      2 / 3 ≤ lnk H (H.ρ.spoke d₀ 1))
    (hl3 : nz H d₀ 2 = 6 → nz H d₀ 0 = 9 → nz H d₀ 1 = 6 →
      2 / 3 ≤ lnk H (H.ρ.spoke d₀ 2))
    (hl4 : nz H d₀ 0 = 6 → nz H d₀ 1 = 6 → nz H d₀ 2 = 6 →
      2 ≤ lnk H (H.ρ.spoke d₀ 0) + lnk H (H.ρ.spoke d₀ 1) + lnk H (H.ρ.spoke d₀ 2)) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0 :=
  chStar_three_cond H d₀ h3 (three_hV4a H d₀ h3) (three_hV4b H d₀ h3)
    (three_hV4c H d₀ h3) (three_hP5 H d₀ h3) hl1 hl2 hl3 hl4

end Erdos64.Planar.HK.S5

end
