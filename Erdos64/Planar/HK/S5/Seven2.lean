/-
Erdős Problem 64 for cubic planar graphs: the incoming bound for `7`-faces, with the sole-sender
and δ = 0 claims as named hypotheses.
-/
module

public import Erdos64.Planar.HK.S5.Seven

/-!
# `7`-faces: the incoming bound `hin` from named hypotheses

Three named hypotheses carry the parts of [HK] 5.2 that are not yet proved here:

- `SoleLink7 H`: at most one position of a `7`-face receives a nonzero link leg.
- `Delta0Link7 H` (Case 1, δ = 0): a `7`-face that receives a link has no `5`-neighbour.
- `Distinct7 H`: two positions of a `7`-face with `5`-neighbours have distinct neighbour faces
  (the Lemma 1.3 input of Case 2).

From these, and the proved parts (`no_three_five_nbr`, `dir3_seven`, the value bounds below), the
incoming bound `hin` follows. Then `chStar_seven` gives `chStar ≤ 0` for every `7`-face.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical

/-- Named hypothesis (sole sender): at most one position `j < 7` of a `7`-face `face d₀` receives
a nonzero link leg. -/
def SoleLink7 (H : HK.HKData G) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = 7 → ∀ j k : ℕ, j < 7 → k < 7 →
    lnk H (H.ρ.spoke d₀ j).symm ≠ 0 → lnk H (H.ρ.spoke d₀ k).symm ≠ 0 → j = k

/-- Named hypothesis (Case 1, δ = 0): a `7`-face that receives a link has no `5`-neighbour. -/
def Delta0Link7 (H : HK.HKData G) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = 7 → ∀ j : ℕ, j < 7 →
    lnk H (H.ρ.spoke d₀ j).symm ≠ 0 → ∀ k : ℕ, k < 7 → H.ρ.faceLen (H.ρ.nbr d₀ k) ≠ 5

/-- Named hypothesis (Lemma 1.3 input of Case 2): two distinct positions of a `7`-face with
`5`-neighbours have distinct neighbour faces. -/
def Distinct7 (H : HK.HKData G) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = 7 → ∀ j k : ℕ, j < 7 → k < 7 → j ≠ k →
    H.ρ.faceLen (H.ρ.nbr d₀ j) = 5 → H.ρ.faceLen (H.ρ.nbr d₀ k) = 5 →
      H.ρ.nbr d₀ j ≠ H.ρ.nbr d₀ k

/-- A `5`-direct amount into a `7`-receiver is at most `1 / 3` (Rule 10 needs receiver `≥ 10`). -/
theorem dir5_seven_le (H : HK.HKData G) (x : G.Dart) (h : nz H x 0 = 7) : dir5 H x ≤ 1 / 3 := by
  unfold dir5
  split_ifs with h1 h2
  · exact le_refl _
  · have h10 := h2.2.1
    rw [h] at h10
    exfalso
    omega
  · norm_num

/-- The direct amount into a `7`-receiver is at most `1 / 3`, and only from a `5`-face. -/
theorem dir_recv7_le (H : HK.HKData G) (x : G.Dart) (h : nz H x 0 = 7) :
    dir H x ≤ if H.ρ.faceLen (H.ρ.face x) = 5 then 1 / 3 else 0 := by
  by_cases h5 : H.ρ.faceLen (H.ρ.face x) = 5
  · rw [if_pos h5]
    have h3 : ¬ H.ρ.faceLen (H.ρ.face x) = 3 := by omega
    unfold dir
    rw [if_neg h3, if_pos h5]
    exact dir5_seven_le H x h
  · rw [if_neg h5]
    by_cases h3 : H.ρ.faceLen (H.ρ.face x) = 3
    · unfold dir
      rw [if_pos h3]
      exact (dir3_seven H x h).le
    · exact (dir_sender H x h3 h5).le

/-- A link leg into a `7`-receiver is at most `2 / 3` (only Rule 7(b) fires). -/
theorem lnk_recv7_le (H : HK.HKData G) (d : G.Dart)
    (h : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d.symm))) = 7) : lnk H d ≤ 2 / 3 := by
  unfold lnk
  split_ifs <;> first | (norm_num; done) | (exfalso; omega) | (norm_num at *; omega)

/-- The incoming bound `hin` of `chStar_seven`, from the named hypotheses. -/
theorem hin_seven_of (H : HK.HKData G) (hsole : SoleLink7 H) (hdelta : Delta0Link7 H)
    (hdist : Distinct7 H) (d₀ : G.Dart) (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7) :
    ∑ j ∈ range 7, (dir H (H.ρ.fdart d₀ j).symm + lnk H (H.ρ.spoke d₀ j).symm) ≤ 2 / 3 := by
  have hnz : ∀ j, j < 7 → nz H (H.ρ.fdart d₀ j).symm 0 = 7 := by
    intro j _
    rw [nz_zero, Dart.symm_symm, H.ρ.face_fdart, h7]
  have hrec : ∀ j, H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d₀ j).symm.symm))) = 7 := by
    intro j
    rw [Dart.symm_symm, rot_rot_spoke, H.ρ.face_fdart, h7]
  by_cases hA : ∃ j₀, j₀ < 7 ∧ lnk H (H.ρ.spoke d₀ j₀).symm ≠ 0
  · obtain ⟨j₀, hj₀, hne⟩ := hA
    have hno5 : ∀ k, k < 7 → H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ k).symm) ≠ 5 :=
      fun k hk => hdelta d₀ h7 j₀ hj₀ hne k hk
    have hterm : ∀ j ∈ range 7, dir H (H.ρ.fdart d₀ j).symm + lnk H (H.ρ.spoke d₀ j).symm ≤
        if j = j₀ then 2 / 3 else 0 := by
      intro j hj
      have hj7 : j < 7 := mem_range.1 hj
      have hd : dir H (H.ρ.fdart d₀ j).symm ≤ 0 := by
        have hd0 := dir_recv7_le H (H.ρ.fdart d₀ j).symm (hnz j hj7)
        rw [if_neg (hno5 j hj7)] at hd0
        exact hd0
      by_cases hjj : j = j₀
      · rw [if_pos hjj]
        subst hjj
        linarith [lnk_recv7_le H (H.ρ.spoke d₀ j).symm (hrec j), hd]
      · rw [if_neg hjj]
        have hl : lnk H (H.ρ.spoke d₀ j).symm = 0 := by
          by_contra hcon
          exact hjj (hsole d₀ h7 j j₀ hj7 hj₀ hcon hne)
        linarith [hd, hl]
    calc ∑ j ∈ range 7, (dir H (H.ρ.fdart d₀ j).symm + lnk H (H.ρ.spoke d₀ j).symm)
        ≤ ∑ j ∈ range 7, (if j = j₀ then (2 / 3 : ℚ) else 0) := Finset.sum_le_sum hterm
      _ = 2 / 3 := by simp [Finset.sum_ite_eq', hj₀]
  · push_neg at hA
    have hterm : ∀ j ∈ range 7, dir H (H.ρ.fdart d₀ j).symm + lnk H (H.ρ.spoke d₀ j).symm ≤
        if H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ j).symm) = 5 then (1 / 3 : ℚ) else 0 := by
      intro j hj
      have hj7 : j < 7 := mem_range.1 hj
      rw [hA j hj7, add_zero]
      exact dir_recv7_le H (H.ρ.fdart d₀ j).symm (hnz j hj7)
    have hcard : ((range 7).filter
        (fun j => H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ j).symm) = 5)).card ≤ 2 := by
      by_contra hc
      push_neg at hc
      obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hc
      have hP : ∀ x ∈ (range 7).filter
          (fun j => H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ j).symm) = 5),
          x < 7 ∧ H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ x).symm) = 5 := fun x hx => by
        rw [Finset.mem_filter, mem_range] at hx
        exact hx
      obtain ⟨ha7, ha5⟩ := hP a ha
      obtain ⟨hb7, hb5⟩ := hP b hb
      obtain ⟨hc7, hc5⟩ := hP c hc'
      have hab' := hdist d₀ h7 a b ha7 hb7 hab ha5 hb5
      have hac' := hdist d₀ h7 a c ha7 hc7 hac ha5 hc5
      have hbc' := hdist d₀ h7 b c hb7 hc7 hbc hb5 hc5
      exact no_three_five_nbr H (H.ρ.face d₀) (H.ρ.nbr d₀ a) (H.ρ.nbr d₀ b) (H.ρ.nbr d₀ c) h7
        ha5 hb5 hc5 hab' hac' hbc' (nbr_adj H d₀ a).1 (nbr_adj H d₀ b).1 (nbr_adj H d₀ c).1
    calc ∑ j ∈ range 7, (dir H (H.ρ.fdart d₀ j).symm + lnk H (H.ρ.spoke d₀ j).symm)
        ≤ ∑ j ∈ range 7,
            (if H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ j).symm) = 5 then (1 / 3 : ℚ) else 0) :=
          Finset.sum_le_sum hterm
      _ = (((range 7).filter
            (fun j => H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ j).symm) = 5)).card : ℚ) * (1 / 3) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 / 3 := by
          have hc2 : (((range 7).filter
              (fun j => H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ j).symm) = 5)).card : ℚ) ≤ 2 := by
            exact_mod_cast hcard
          linarith

/-- [HK] 5.2 for `7`-faces, from the named hypotheses (sole sender, δ = 0 for a link, distinct
`5`-neighbours) and the proved parts. -/
theorem chStar_seven_named (H : HK.HKData G) (hsole : SoleLink7 H) (hdelta : Delta0Link7 H)
    (hdist : Distinct7 H) (d₀ : G.Dart) (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0 :=
  chStar_seven H (dir H) (lnk H) (fun d h3 h5 => dir_sender H d h3 h5)
    (fun d h3 h5 => lnk_sender H d h3 h5) d₀ h7 (hin_seven_of H hsole hdelta hdist d₀ h7)

end Erdos64.Planar.HK.S5

end
