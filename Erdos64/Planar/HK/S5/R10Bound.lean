/-
Erdős Problem 64 for cubic planar graphs: faces of length at least 72 under rule R10 (agent R10D).
-/
module

public import Erdos64.Planar.HK.S5.R10Rule
public import Erdos64.Planar.HK.S5.Large

/-!
# Large faces under R10

A face of length at least `25` sends no R10 amount, so under `dirR` its modified charge is the old
one plus its R10 receipts (`chStar_dirR_large`).

For a face of length `n ≥ 72` the receipts are charged to the vertex positions of the face by a weight
`w` (the intended choice is the even split: half of each receipt on each endpoint of its edge).
`chStar_le_zero_R10` is Lemma 5.5 with these weights: if the receipts are at most the total weight
(`hin`), every position on no cluster path has weight at most `11/18` (`hw`), and every cluster has
`chf c` plus the weight of its path at most `17/18` of its path vertices (`hfr'`), then the face ends
with charge at most `0`. The old `chStar_le_zero` (`Large.lean`) is the case without R10 receipts.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical

/-- Faces of length at least `25` send no R10 amount: under `dirR` the modified charge is the old one
plus the R10 receipts. -/
theorem chStar_dirR_large (H : HK.HKData G) (d₀ : G.Dart) (hn : 25 ≤ H.ρ.faceLen (H.ρ.face d₀)) :
    chStar H (dirR H) (lnk H) (Sum.inr (H.ρ.face d₀)) =
      chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) +
        ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), r10 H (H.ρ.fdart d₀ j).symm := by
  rw [chStar_dirR_face, r10_out_zero H d₀ (by omega)]
  ring

/-- Weights on the positions `range n`: blocks with disjoint positions and weight at most `11/18` on
every position outside the blocks give the bound by the block sums. (The vertex part of
`block_bound`, with `11/18` in place of `1/3`.) -/
theorem weight_split_le {ι : Type*} (R : Finset ι) (n : ℕ) (w : ℕ → ℚ) (Bv : ι → Finset ℕ)
    (hBv : ∀ i ∈ R, Bv i ⊆ range n) (hdisj : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (Bv i) (Bv j))
    (hw : ∀ v ∈ range n, (∀ i ∈ R, v ∉ Bv i) → w v ≤ 11 / 18) :
    ∑ j ∈ range n, w j ≤
      ∑ i ∈ R, ∑ v ∈ Bv i, w v + ((n : ℚ) - ∑ i ∈ R, ((Bv i).card : ℚ)) * (11 / 18) := by
  have hpd : (R : Set ι).PairwiseDisjoint Bv := fun i hi j hj hij => hdisj i hi j hj hij
  have hUn : R.biUnion Bv ⊆ range n := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.1 hv
    exact hBv i hi hvi
  have hUcard : (R.biUnion Bv).card = ∑ i ∈ R, (Bv i).card := card_biUnion hpd
  have hUle : (R.biUnion Bv).card ≤ n := by
    simpa using card_le_card hUn
  have hcompl : (((range n \ R.biUnion Bv).card : ℕ) : ℚ) =
      (n : ℚ) - ∑ i ∈ R, ((Bv i).card : ℚ) := by
    rw [card_sdiff_of_subset hUn, card_range, Nat.cast_sub hUle, hUcard, Nat.cast_sum]
  have hsplit : ∑ j ∈ range n, w j =
      ∑ j ∈ range n \ R.biUnion Bv, w j + ∑ j ∈ R.biUnion Bv, w j :=
    (sum_sdiff (f := w) hUn).symm
  have hUsum : ∑ j ∈ R.biUnion Bv, w j = ∑ i ∈ R, ∑ v ∈ Bv i, w v :=
    sum_biUnion hpd
  have hcomp : ∑ j ∈ range n \ R.biUnion Bv, w j ≤
      ((n : ℚ) - ∑ i ∈ R, ((Bv i).card : ℚ)) * (11 / 18) := by
    have h1 : ∑ j ∈ range n \ R.biUnion Bv, w j ≤
        ∑ j ∈ range n \ R.biUnion Bv, (11 / 18 : ℚ) := by
      apply sum_le_sum
      intro v hv
      rw [mem_sdiff] at hv
      exact hw v hv.1 (fun i hi hvi => hv.2 (mem_biUnion.2 ⟨i, hi, hvi⟩))
    rw [sum_const, nsmul_eq_mul, hcompl] at h1
    linarith
  rw [hsplit, hUsum]
  linarith

/-- [HK] Lemma 5.5 under R10: a face of length at least `72` ends with charge at most `0`, given the
Section 3 inputs of `chStar_le_zero` (`hdisj`, `hcover`, `hvs`) and a weight `w` on its positions with
`hin` (the receipts are covered by the weights), `hw` (at most `11/18` off the cluster paths) and `hfr'`
(per cluster: `chf c` plus the weights of its path at most `17/18` of its path vertices). -/
theorem chStar_le_zero_R10 (H : HK.HKData G) (d₀ : G.Dart)
    (hn : 72 ≤ H.ρ.faceLen (H.ρ.face d₀))
    (R : Finset (S3.Cluster H (H.ρ.face d₀)))
    (hdisj : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts)
    (hcover : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → dir H d.symm ≠ 0 →
      ∃ c ∈ R, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i)
    (hvs : ∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → (∀ c ∈ R, d.fst ∉ c.pathVerts) →
      ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3)
    (w : ℕ → ℚ)
    (hin : ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), r10 H (H.ρ.fdart d₀ j).symm ≤
      ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), w j)
    (hw : ∀ v ∈ range (H.ρ.faceLen (H.ρ.face d₀)),
      (∀ c ∈ R, v ∉ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀))) →
        w v ≤ 11 / 18)
    (hfr' : ∀ c ∈ R, chf H c +
      ∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)), w v ≤
        17 / 18 * (c.T.path.length : ℚ)) :
    chStar H (dirR H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0 := by
  have h9 : 9 ≤ H.ρ.faceLen (H.ρ.face d₀) := by omega
  have hn0 : 0 < H.ρ.faceLen (H.ρ.face d₀) := by omega
  have h1 := chStar_le_clusters H d₀ h9 R hdisj hcover hvs
  have hM := blockV_sum_length_le H d₀ h9 R hdisj
  have hlen : ∀ c ∈ R, c.T.path.length ≤ H.ρ.faceLen (H.ρ.face d₀) := fun c _ =>
    (path_length_le_nine c.T c.mem).trans h9
  have hsplit : ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), w j ≤
      ∑ c ∈ R, ∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)), w v +
        ((H.ρ.faceLen (H.ρ.face d₀) : ℚ) - ∑ c ∈ R,
          ((blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀))).card : ℚ)) *
          (11 / 18) :=
    weight_split_le R (H.ρ.faceLen (H.ρ.face d₀)) w
      (fun c => blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)))
      (fun c _ => blockV_subset_range hn0) (blockV_disjoint H d₀ R hdisj) hw
  have hcard : ∑ c ∈ R,
      ((blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀))).card : ℚ) =
      ∑ c ∈ R, (c.T.path.length : ℚ) :=
    Finset.sum_congr rfl (fun c hc => by rw [card_blockV (hlen c hc)])
  rw [hcard] at hsplit
  have hS : ∑ c ∈ R, (chf H c +
      ∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)), w v) ≤
      17 / 18 * ∑ c ∈ R, (c.T.path.length : ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hfr'
  rw [Finset.sum_add_distrib] at hS
  rw [chStar_dirR_large H d₀ (by omega)]
  have hn' : (72 : ℚ) ≤ (H.ρ.faceLen (H.ρ.face d₀) : ℚ) := by exact_mod_cast hn
  linarith

#print axioms Erdos64.Planar.HK.S5.chStar_dirR_large
#print axioms Erdos64.Planar.HK.S5.weight_split_le
#print axioms Erdos64.Planar.HK.S5.chStar_le_zero_R10

end Erdos64.Planar.HK.S5

end
