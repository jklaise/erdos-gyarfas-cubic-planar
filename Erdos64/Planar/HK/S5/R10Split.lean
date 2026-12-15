/-
Erdős Problem 64 for cubic planar graphs: the even split of the R10 receipts (agent R10D).
-/
module

public import Erdos64.Planar.HK.S5.R10Bound

/-!
# The even split

For a face `g = face d₀` of length `n`, the R10 receipt across its `j`-th edge is
`r10 (fdart d₀ j).symm`. The even split puts half of each receipt on each endpoint of its edge: the
weight of position `p` is the half-sum of the receipts across the edges `p` and `p - 1`
(`r10Split`; the edge `p - 1` is read as `n - 1 + p`, the same dart).

* `sum_r10Split`: the weights add up to the receipts (input `hin` of `chStar_le_zero_R10`, with
  equality).
* `r10Split_le`: under `R10ExcLe` every weight is at most `1/3`, so input `hw` holds (`1/3 ≤ 11/18`).
* `chStar_le_zero_R10_split`: Lemma 5.5 under R10 from `R10ExcLe`, the old inputs `hdisj`, `hcover`,
  `hvs`, and the per-cluster bound `hfr'` for the even split (input I-72 of the R10D report).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical

/-- A sum over the darts of a face, started at the dart `n - 1` positions further, is the same sum. -/
theorem sum_fdart_shift (H : HK.HKData G) (d₀ : G.Dart) (φ : G.Dart → ℚ) :
    ∑ p ∈ range (H.ρ.faceLen (H.ρ.face d₀)),
        φ (H.ρ.fdart d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1 + p)) =
      ∑ p ∈ range (H.ρ.faceLen (H.ρ.face d₀)), φ (H.ρ.fdart d₀ p) := by
  have h1 : H.ρ.face (H.ρ.fdart d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) = H.ρ.face d₀ :=
    H.ρ.face_fdart d₀ _
  have e1 := sum_darts H (H.ρ.fdart d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1)) φ
  have e0 := sum_darts H d₀ φ
  rw [h1] at e1
  simp only [fdart_fdart_face] at e1
  exact e1.symm.trans e0

/-- The even-split weight of position `p` of the face of `d₀`. -/
noncomputable def r10Split (H : HK.HKData G) (d₀ : G.Dart) (p : ℕ) : ℚ :=
  (r10 H (H.ρ.fdart d₀ p).symm +
    r10 H (H.ρ.fdart d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1 + p)).symm) / 2

/-- The even-split weights add up to the R10 receipts. -/
theorem sum_r10Split (H : HK.HKData G) (d₀ : G.Dart) :
    ∑ p ∈ range (H.ρ.faceLen (H.ρ.face d₀)), r10Split H d₀ p =
      ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), r10 H (H.ρ.fdart d₀ j).symm := by
  have hs := sum_fdart_shift H d₀ (fun d => r10 H d.symm)
  have he : ∑ p ∈ range (H.ρ.faceLen (H.ρ.face d₀)), r10Split H d₀ p =
      (1 / 2 : ℚ) * ∑ p ∈ range (H.ρ.faceLen (H.ρ.face d₀)), r10 H (H.ρ.fdart d₀ p).symm +
      (1 / 2 : ℚ) * ∑ p ∈ range (H.ρ.faceLen (H.ρ.face d₀)),
        r10 H (H.ρ.fdart d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1 + p)).symm := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    unfold r10Split
    ring
  rw [he, hs]
  ring

/-- Under `R10ExcLe` every even-split weight is at most `1/3`. -/
theorem r10Split_le (H : HK.HKData G) (hE : R10ExcLe H) (d₀ : G.Dart) (p : ℕ) :
    r10Split H d₀ p ≤ 1 / 3 := by
  have h1 := r10_le_third H hE (H.ρ.fdart d₀ p).symm
  have h2 := r10_le_third H hE (H.ρ.fdart d₀ (H.ρ.faceLen (H.ρ.face d₀) - 1 + p)).symm
  unfold r10Split
  linarith

/-- [HK] Lemma 5.5 under R10 with the even split: a face of length at least `72` ends with charge at
most `0`, given `R10ExcLe`, the old Section 3 inputs `hdisj`, `hcover`, `hvs`, and `hfr'` for the
even-split weights (input I-72). -/
theorem chStar_le_zero_R10_split (H : HK.HKData G) (hE : R10ExcLe H) (d₀ : G.Dart)
    (hn : 72 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (R : Finset (S3.Cluster H (H.ρ.face d₀)))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts)
    (hcover : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → dir H d.symm ≠ 0 →
      ∃ c ∈ R, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i)
    (hvs : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → (∀ c ∈ R, d.fst ∉ c.pathVerts) →
      ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3)
    (hfr' : ∀ c ∈ R, chf H c +
      ∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)),
        r10Split H d₀ v ≤ 17 / 18 * (c.T.path.length : ℚ)) :
    chStar H (dirR H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0 :=
  chStar_le_zero_R10 H d₀ hn R hdisj hcover hvs (r10Split H d₀)
    (le_of_eq (sum_r10Split H d₀).symm)
    (fun v _ _ => (r10Split_le H hE d₀ v).trans (by norm_num)) hfr'

#print axioms Erdos64.Planar.HK.S5.sum_fdart_shift
#print axioms Erdos64.Planar.HK.S5.sum_r10Split
#print axioms Erdos64.Planar.HK.S5.chStar_le_zero_R10_split

end Erdos64.Planar.HK.S5

end
