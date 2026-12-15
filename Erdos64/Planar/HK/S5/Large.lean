/-
Erdős Problem 64 for cubic planar graphs: the large faces of [HK] Lemma 5.5.
-/
module

public import Erdos64.Planar.HK.S5.BookCluster

/-!
# Lemma 5.5: faces of length at least 72

Let `n = faceLen (face d₀) ≥ 72`. Suppose every cluster `c` of the family `R` has
`chf c ≤ (17/18) |P(c)|`. Then the modified charge of the face is at most `0`.

The proof uses the bound of `chStar_le_clusters`. Let `M` be the sum of the path lengths of the
clusters. The path lengths add up to at most `n` (`blockV_sum_length_le`). The hypothesis gives
the cluster charges at most `(17/18) M`. So the charge is at most `4 - 2n/3 + (11/18) M`. Since
`M ≤ n`, this is at most `4 - n/18`, which is at most `0` when `n ≥ 72`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- [HK] Lemma 5.5 in the form of the bookkeeping: a face of length at least `72` ends with charge
at most `0`, if every cluster of the family has charge at most `17/18` of its path vertices. -/
theorem chStar_le_zero (H : HK.HKData G) (d₀ : G.Dart)
    (hn : 72 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (R : Finset (S3.Cluster H (H.ρ.face d₀)))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts)
    (hcover : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → dir H d.symm ≠ 0 →
      ∃ c ∈ R, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i)
    (hvs : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → (∀ c ∈ R, d.fst ∉ c.pathVerts) →
      ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3)
    (hfr : ∀ c ∈ R, chf H c ≤ 17 / 18 * (c.T.path.length : ℚ)) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0 := by
  have h9 : 9 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have h1 := chStar_le_clusters H d₀ h9 R hdisj hcover hvs
  have hS : ∑ c ∈ R, chf H c ≤ 17 / 18 * ∑ c ∈ R, (c.T.path.length : ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hfr
  have hM := blockV_sum_length_le H d₀ h9 R hdisj
  have hn' : (72 : ℚ) ≤ (H.ρ.faceLen (H.ρ.face d₀) : ℚ) := by exact_mod_cast hn
  linarith

end Erdos64.Planar.HK.S5

end
