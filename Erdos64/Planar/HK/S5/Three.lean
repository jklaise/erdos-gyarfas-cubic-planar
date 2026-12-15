/-
Erdős Problem 64 for cubic planar graphs: Lemma 5.2 for `3`-faces, reduction to outflows.
-/
module

public import Erdos64.Planar.HK.S5.Delta0

/-!
# Lemma 5.2 for `3`-faces: the reduction

For a `3`-face `f = face d₀` the incoming legs vanish (the receiver has length `3 < 7`, and the
direct and link gates of `Tables.lean` give `0`). Hence

  `ch*(f) = 1 - ∑_{j<3} (dir (fdart j) + lnk (spoke j)) + ∑_{j<3} ownAmt (fdart j)`.

The own amount of the vertex `fdart j` is `ownVal 3 (nz j) (nz (j+2)) r`, because `face(rot (rot
(fdart j))) = nbr (j+2)` for a `3`-face. The remaining claim, `∑ own ≤ ∑ out - 1`, is the case
analysis of [blueprint §3.6 (3)] and is not proved here.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical

/-- The modified charge of a `3`-face is `1` minus its outflows plus its own amounts. -/
theorem chStar_three_reduce (H : HK.HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) =
      1 - ∑ j ∈ range 3, (dir H (H.ρ.fdart d₀ j) + lnk H (H.ρ.spoke d₀ j)) +
        ∑ j ∈ range 3, ownAmt H (H.ρ.fdart d₀ j) := by
  have hzero : ∀ j ∈ range 3, ownAmt H (H.ρ.fdart d₀ j) + dir H (H.ρ.fdart d₀ j).symm +
      lnk H (H.ρ.spoke d₀ j).symm = ownAmt H (H.ρ.fdart d₀ j) := by
    intro j _
    have hd : dir H (H.ρ.fdart d₀ j).symm = 0 := by
      apply dir_recv
      rw [Dart.symm_symm, H.ρ.face_fdart, h3]
      norm_num
    have hl : lnk H (H.ρ.spoke d₀ j).symm = 0 := by
      apply lnk_recv
      rw [Dart.symm_symm, rot_rot_spoke, H.ρ.face_fdart, h3]
      norm_num
    rw [hd, hl]
    ring
  rw [chStar_face, h3, Finset.sum_congr rfl hzero]
  push_cast
  ring

/-- The own amount of the vertex `fdart d₀ j` of a `3`-face. -/
theorem ownAmt_three (H : HK.HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) (j : ℕ) :
    ownAmt H (H.ρ.fdart d₀ j) =
      ownVal 3 (nz H d₀ j) (nz H d₀ (j + 2)) (R14b H (H.ρ.fdart d₀ j).fst) := by
  have hj3 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ j)) = 3 := by
    rw [H.ρ.face_fdart]
    exact h3
  have h1 : H.ρ.face (H.ρ.rot (H.ρ.fdart d₀ j)) = H.ρ.nbr d₀ j := H.ρ.face_spoke d₀ j
  have h2 : H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.fdart d₀ j))) = H.ρ.nbr d₀ (j + 2) := by
    rw [← delta0_nbr_two H (H.ρ.fdart d₀ j) hj3, nbr_fdart]
  unfold ownAmt
  rw [H.ρ.face_fdart, h3, h1, h2]
  rfl

end Erdos64.Planar.HK.S5

end
