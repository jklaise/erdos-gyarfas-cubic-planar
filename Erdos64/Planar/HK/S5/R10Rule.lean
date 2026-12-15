/-
Erdős Problem 64 for cubic planar graphs: the repair rule R10 for faces of length 10 (agent R10D).
-/
module

public import Erdos64.Planar.HK.S5.Small
public import Erdos64.Planar.HK.S5.Tables

/-!
# Rule R10

A face `f` of length `10` whose modified charge under the tables of Rules 1–11 is positive sends this
charge (its excess `r10Exc f`) across one edge to one neighbour `g`. A dart `d` of `f` is admissible
(`R10Adm`) when the receiver `g = face d.symm` has length at least `25`, and not (`|g|` is `33`, `34`,
`35` or `36` and one of the two neighbours of `g` along `f` has length `5`). This is the rule of the
R10D report (`fullproof/lean/R10D/R10D_REPORT_2026-11-30.md`, section 12.1).

Among the admissible darts of `f` one is chosen (`r10Sel`): one with `|g| ≥ 72` if there is one,
otherwise any. The whole excess goes across the chosen dart (`r10`). The new direct amounts are
`dirR = dir + r10`.

* `chStar_dirR_face`: under `dirR` the modified charge of a face is the old one, minus what the face
  sends by R10, plus what it receives by R10 (positions of the face).
* `chStar_dirR_eq_small`: a face of length at most `24` other than `10` keeps its modified charge.
* `chStar_R10_ten`: a `10`-face ends with charge at most `0`, given the named input `Rcv10`.
* `r10_le_third`: under the named input `R10ExcLe` every R10 amount is at most `1/3`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical

/-- The excess of a face: its modified charge under the tables of Rules 1–11, if positive. -/
noncomputable def r10Exc (H : HK.HKData G) (f : H.ρ.Face) : ℚ :=
  max 0 (chStar H (dir H) (lnk H) (Sum.inr f))

/-- An admissible R10 receiver dart (R10D report, section 12.1): the receiver `face d.symm` has
length at least `25`, and not (its length is `33`, `34`, `35` or `36` and a neighbour of length `5`
of the sender sits next to it). For a `10`-face, `nz H d 1` and `nz H d 9` are the two neighbours
next to the receiver along the face. -/
def R10Adm (H : HK.HKData G) (d : G.Dart) : Prop :=
  25 ≤ nz H d 0 ∧
    ¬ ((nz H d 0 = 33 ∨ nz H d 0 = 34 ∨ nz H d 0 = 35 ∨ nz H d 0 = 36) ∧
      (nz H d 1 = 5 ∨ nz H d 9 = 5))

/-- The chosen receiver dart of a face: an admissible dart whose receiver has length at least `72`
if one exists, otherwise any admissible dart, otherwise none. -/
noncomputable def r10Sel (H : HK.HKData G) (f : H.ρ.Face) : Option G.Dart :=
  if h : ∃ d : G.Dart, H.ρ.face d = f ∧ R10Adm H d ∧ 72 ≤ nz H d 0 then some (Classical.choose h)
  else if h' : ∃ d : G.Dart, H.ρ.face d = f ∧ R10Adm H d then some (Classical.choose h')
  else none

/-- The R10 amount of a dart: a `10`-face sends its excess across its chosen dart. -/
noncomputable def r10 (H : HK.HKData G) (d : G.Dart) : ℚ :=
  if H.ρ.faceLen (H.ρ.face d) = 10 ∧ r10Sel H (H.ρ.face d) = some d then r10Exc H (H.ρ.face d)
  else 0

/-- The direct amounts with R10. -/
noncomputable def dirR (H : HK.HKData G) (d : G.Dart) : ℚ := dir H d + r10 H d

theorem r10Exc_nonneg (H : HK.HKData G) (f : H.ρ.Face) : 0 ≤ r10Exc H f :=
  le_max_left _ _

theorem le_r10Exc (H : HK.HKData G) (f : H.ρ.Face) :
    chStar H (dir H) (lnk H) (Sum.inr f) ≤ r10Exc H f :=
  le_max_right _ _

theorem r10Sel_spec (H : HK.HKData G) {f : H.ρ.Face} {d : G.Dart} (h : r10Sel H f = some d) :
    H.ρ.face d = f ∧ R10Adm H d := by
  unfold r10Sel at h
  by_cases h1 : ∃ d : G.Dart, H.ρ.face d = f ∧ R10Adm H d ∧ 72 ≤ nz H d 0
  · rw [dif_pos h1] at h
    cases h
    exact ⟨(Classical.choose_spec h1).1, (Classical.choose_spec h1).2.1⟩
  · rw [dif_neg h1] at h
    by_cases h2 : ∃ d : G.Dart, H.ρ.face d = f ∧ R10Adm H d
    · rw [dif_pos h2] at h
      cases h
      exact Classical.choose_spec h2
    · rw [dif_neg h2] at h
      cases h

theorem r10Sel_some (H : HK.HKData G) {f : H.ρ.Face}
    (h : ∃ d : G.Dart, H.ρ.face d = f ∧ R10Adm H d) : ∃ d, r10Sel H f = some d := by
  unfold r10Sel
  by_cases h1 : ∃ d : G.Dart, H.ρ.face d = f ∧ R10Adm H d ∧ 72 ≤ nz H d 0
  · rw [dif_pos h1]
    exact ⟨_, rfl⟩
  · rw [dif_neg h1, dif_pos h]
    exact ⟨_, rfl⟩

theorem r10_nonneg (H : HK.HKData G) (d : G.Dart) : 0 ≤ r10 H d := by
  unfold r10
  split_ifs
  · exact r10Exc_nonneg H _
  · exact le_refl 0

theorem r10_le_exc (H : HK.HKData G) (d : G.Dart) : r10 H d ≤ r10Exc H (H.ρ.face d) := by
  unfold r10
  split_ifs
  · exact le_refl _
  · exact r10Exc_nonneg H _

/-- A dart with a non-zero R10 amount is an admissible dart of a `10`-face. -/
theorem r10_ne_zero (H : HK.HKData G) {d : G.Dart} (h : r10 H d ≠ 0) :
    H.ρ.faceLen (H.ρ.face d) = 10 ∧ R10Adm H d := by
  unfold r10 at h
  split_ifs at h with hc
  · exact ⟨hc.1, (r10Sel_spec H hc.2).2⟩
  · exact absurd rfl h

/-- A receiver of a non-zero R10 amount has length at least `25`. -/
theorem r10_recv (H : HK.HKData G) {d : G.Dart} (h : r10 H d ≠ 0) :
    25 ≤ H.ρ.faceLen (H.ρ.face d.symm) := by
  have h2 := (r10_ne_zero H h).2.1
  rwa [nz_zero] at h2

/-- Linearity: under `dirR` the modified charge of the face of `d₀` is the old one, minus the R10
amounts sent across the edges of the face, plus the R10 amounts received across them. -/
theorem chStar_dirR_face (H : HK.HKData G) (d₀ : G.Dart) :
    chStar H (dirR H) (lnk H) (Sum.inr (H.ρ.face d₀)) =
      chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) -
        ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), r10 H (H.ρ.fdart d₀ j) +
        ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), r10 H (H.ρ.fdart d₀ j).symm := by
  rw [chStar_face H (dirR H) (lnk H) d₀, chStar_face H (dir H) (lnk H) d₀]
  unfold dirR
  simp only [Finset.sum_add_distrib]
  ring

/-- A face of length other than `10` sends no R10 amount. -/
theorem r10_out_zero (H : HK.HKData G) (d₀ : G.Dart) (h10 : H.ρ.faceLen (H.ρ.face d₀) ≠ 10) :
    ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), r10 H (H.ρ.fdart d₀ j) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_contra hne
  have h := (r10_ne_zero H hne).1
  rw [H.ρ.face_fdart d₀ j] at h
  exact h10 h

/-- A face of length below `25` receives no R10 amount. -/
theorem r10_in_zero (H : HK.HKData G) (d₀ : G.Dart) (h25 : H.ρ.faceLen (H.ρ.face d₀) < 25) :
    ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), r10 H (H.ρ.fdart d₀ j).symm = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_contra hne
  have h := r10_recv H hne
  rw [Dart.symm_symm, H.ρ.face_fdart d₀ j] at h
  omega

/-- Faces of length at most `24` other than `10` keep their modified charge under `dirR`. So the
theorems for the lengths `3`, `5`, `6`, `7` apply unchanged. -/
theorem chStar_dirR_eq_small (H : HK.HKData G) (d₀ : G.Dart)
    (h25 : H.ρ.faceLen (H.ρ.face d₀) < 25) (h10 : H.ρ.faceLen (H.ρ.face d₀) ≠ 10) :
    chStar H (dirR H) (lnk H) (Sum.inr (H.ρ.face d₀)) =
      chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) := by
  rw [chStar_dirR_face, r10_out_zero H d₀ h10, r10_in_zero H d₀ h25]
  ring

/-- Named input (the leaf analysis of size 10): every `10`-face with positive charge under the
tables of Rules 1–11 has an admissible R10 dart. -/
def Rcv10 (H : HK.HKData G) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = 10 →
    0 < chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) →
      ∃ d : G.Dart, H.ρ.face d = H.ρ.face d₀ ∧ R10Adm H d

/-- The `10`-face bound under R10, from the named input `Rcv10`. If the charge is positive, the face
has an admissible dart, so it sends its whole excess and ends at `0`. Otherwise its charge was at most
`0` and it only sends a non-negative amount. -/
theorem chStar_R10_ten (H : HK.HKData G) (hR : Rcv10 H) (d₀ : G.Dart)
    (h10 : H.ρ.faceLen (H.ρ.face d₀) = 10) :
    chStar H (dirR H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0 := by
  rw [chStar_dirR_face, r10_in_zero H d₀ (by omega), add_zero]
  have hpos : 0 ≤ ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), r10 H (H.ρ.fdart d₀ j) :=
    Finset.sum_nonneg (fun j _ => r10_nonneg H _)
  by_cases hc : 0 < chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀))
  · obtain ⟨d, hd, hadm⟩ := hR d₀ h10 hc
    obtain ⟨d₁, hd₁⟩ := r10Sel_some H ⟨d, hd, hadm⟩
    have hspec := r10Sel_spec H hd₁
    obtain ⟨j, hj, hjd⟩ := H.ρ.exists_fdart_eq d₀ hspec.1
    have hcond : H.ρ.faceLen (H.ρ.face d₁) = 10 ∧ r10Sel H (H.ρ.face d₁) = some d₁ :=
      ⟨by rw [hspec.1]; exact h10, by rw [hspec.1]; exact hd₁⟩
    have hr : r10 H d₁ = r10Exc H (H.ρ.face d₀) := by
      unfold r10
      rw [if_pos hcond, hspec.1]
    have hle : r10 H (H.ρ.fdart d₀ j) ≤
        ∑ i ∈ range (H.ρ.faceLen (H.ρ.face d₀)), r10 H (H.ρ.fdart d₀ i) :=
      Finset.single_le_sum (f := fun i => r10 H (H.ρ.fdart d₀ i)) (fun i _ => r10_nonneg H _)
        (mem_range.2 hj)
    rw [hjd, hr] at hle
    have hexc := le_r10Exc H (H.ρ.face d₀)
    linarith
  · push_neg at hc
    linarith

/-- Named input: every excess is at most `1/3` (the size-10 leaf analysis: points 15 and 18 have
excess `1/3` and `1/5`). It is used to prove the free-vertex weight bound `hw` of
`chStar_le_zero_R10` for the even split, not by the deduction of this file. -/
def R10ExcLe (H : HK.HKData G) : Prop := ∀ f : H.ρ.Face, r10Exc H f ≤ 1 / 3

theorem r10_le_third (H : HK.HKData G) (hE : R10ExcLe H) (d : G.Dart) : r10 H d ≤ 1 / 3 :=
  (r10_le_exc H d).trans (hE _)

#print axioms Erdos64.Planar.HK.S5.chStar_dirR_face
#print axioms Erdos64.Planar.HK.S5.chStar_dirR_eq_small
#print axioms Erdos64.Planar.HK.S5.chStar_R10_ten
#print axioms Erdos64.Planar.HK.S5.r10_le_third

end Erdos64.Planar.HK.S5

end
