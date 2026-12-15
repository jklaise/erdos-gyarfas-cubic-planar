/-
Erdős Problem 64 for cubic planar graphs: Lemma 5.2 for `3`-faces, neighbour exclusions.
-/
module

public import Erdos64.Planar.HK.S5.Three

/-!
# Lemma 5.2 for `3`-faces: exclusions of neighbour lengths

For a `3`-face `f = face d₀` with neighbours `nbr d₀ j` (`j` mod `3`):

* the neighbours at a vertex are adjacent (they share the spoke edge there);
* no neighbour is a `3`-face, `4`-, `7`- or `8`-face;
* the sums of the two neighbours at a vertex avoid `11` (`{5,6}`) and `19` (`{9,10}`);
* two `5`-neighbours, and two `9`-neighbours, cannot occur.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical

/-- The face at the second rotation of the first dart of a `3`-face is the neighbour across the
edge `j + 2`. -/
theorem three_face_rot2 (H : HK.HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) (j : ℕ) :
    H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.fdart d₀ j))) = H.ρ.nbr d₀ (j + 2) := by
  have hj3 : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ j)) = 3 := by
    rw [H.ρ.face_fdart]
    exact h3
  rw [← delta0_nbr_two H (H.ρ.fdart d₀ j) hj3, nbr_fdart]

/-- The two neighbours at the vertex `fvert d₀ j` of a `3`-face are adjacent: both contain the
spoke edge there. -/
theorem three_adj_nbr (H : HK.HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) (j : ℕ) :
    H.FaceAdj (H.ρ.nbr d₀ j) (H.ρ.nbr d₀ (j + 2)) := by
  have hs : H.ρ.face (H.ρ.spoke d₀ j).symm = H.ρ.nbr d₀ (j + 2) := by
    rw [← three_face_rot2 H d₀ h3 j, H.ρ.face_rot]
    rfl
  refine ⟨(H.ρ.spoke d₀ j).edge, ?_, ?_⟩
  · have h := H.ρ.edge_mem_faceEdges (H.ρ.spoke d₀ j)
    rwa [H.ρ.face_spoke] at h
  · have h := H.ρ.edge_mem_faceEdges_symm (H.ρ.spoke d₀ j)
    rwa [hs] at h

/-- The two neighbours at a vertex of a `3`-face are distinct. -/
theorem three_nbr_ne (H : HK.HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) (j : ℕ) :
    H.ρ.nbr d₀ j ≠ H.ρ.nbr d₀ (j + 2) := by
  have h := (faces_at_distinct H (H.ρ.fdart d₀ j)).2.2
  have e1 : H.ρ.face (H.ρ.rot (H.ρ.fdart d₀ j)) = H.ρ.nbr d₀ j := H.ρ.face_spoke d₀ j
  rwa [e1, three_face_rot2 H d₀ h3 j] at h

/-- A neighbour of a `3`-face is not a `3`-face. -/
theorem three_nbr_ne_three (H : HK.HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) (j : ℕ) : H.ρ.faceLen (H.ρ.nbr d₀ j) ≠ 3 :=
  fun h => H.item23_one (H.ρ.face d₀) (H.ρ.nbr d₀ j) h3 h (nbr_adj H d₀ j).2 (nbr_adj H d₀ j).1

/-- A neighbour of a `3`-face is not a `4`-face or an `8`-face. -/
theorem three_nbr_ne_four_eight (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    H.ρ.faceLen (H.ρ.nbr d₀ j) ≠ 4 ∧ H.ρ.faceLen (H.ρ.nbr d₀ j) ≠ 8 :=
  ⟨fun h => H.faceLen_notMem_U7 (H.ρ.nbr d₀ j) (by rw [h]; simp [U7]),
    fun h => H.faceLen_notMem_U7 (H.ρ.nbr d₀ j) (by rw [h]; simp [U7])⟩

/-- A neighbour of a `3`-face is not a `7`-face (`item22_one` with `n = 1`, `m = 3`:
`3 + 7 = 2 + 2³`). -/
theorem three_nbr_ne_seven (H : HK.HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) (j : ℕ) : H.ρ.faceLen (H.ρ.nbr d₀ j) ≠ 7 := by
  intro h
  let f : ℕ → H.ρ.Face := fun i => if i = 0 then H.ρ.face d₀ else H.ρ.nbr d₀ j
  have hf0 : f 0 = H.ρ.face d₀ := rfl
  have hf1 : f 1 = H.ρ.nbr d₀ j := rfl
  have hne : H.ρ.face d₀ ≠ H.ρ.nbr d₀ j := (nbr_adj H d₀ j).2
  have hinj : ∀ i ≤ 1, ∀ k ≤ 1, f i = f k → i = k := by
    intro i hi k hk hik
    interval_cases i <;> interval_cases k <;>
      first
        | rfl
        | (rw [hf0, hf1] at hik; exact absurd hik hne)
        | (rw [hf0, hf1] at hik; exact absurd hik.symm hne)
  have htree : ∀ i, 1 ≤ i → i ≤ 1 → ∃! k, k < i ∧ H.FaceAdj (f i) (f k) := by
    intro i hi1 hi
    obtain rfl : i = 1 := by omega
    refine ⟨0, ⟨by norm_num, H.faceAdj_comm (nbr_adj H d₀ j).1⟩, fun y hy => ?_⟩
    obtain ⟨hy1, -⟩ := hy
    omega
  have hsum : ∑ i ∈ Finset.range (1 + 1), H.ρ.faceLen (f i) = 2 * 1 + 2 ^ 3 := by
    norm_num [Finset.sum_range_succ, hf0, hf1, h3, h]
  exact H.item22_one 1 3 (by norm_num) (by norm_num) f hinj htree hsum

/-- The two neighbours at a vertex of a `3`-face avoid the sum `11`, the sum of `{5, 6}`
(`item22_two` with `m = 3`: `3 + 5 + 6 = 6 + 2³`). -/
theorem three_pair_ne (H : HK.HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) (j m : ℕ) (hm2 : 2 ≤ m) (hm7 : m ≤ 7) :
    H.ρ.faceLen (H.ρ.nbr d₀ j) + H.ρ.faceLen (H.ρ.nbr d₀ (j + 2)) ≠ 3 + 2 ^ m := by
  intro hs
  apply H.item22_two m hm2 hm7 (H.ρ.fdart d₀ j)
  rw [H.ρ.face_fdart, h3, show H.ρ.face (H.ρ.rot (H.ρ.fdart d₀ j)) = H.ρ.nbr d₀ j from
    H.ρ.face_spoke d₀ j, three_face_rot2 H d₀ h3 j]
  linarith

/-- Two `5`-neighbours of a `3`-face do not occur (`item23_two`). -/
theorem three_not_55 (H : HK.HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) (j : ℕ)
    (h1 : H.ρ.faceLen (H.ρ.nbr d₀ j) = 5) (h2 : H.ρ.faceLen (H.ρ.nbr d₀ (j + 2)) = 5) :
    False :=
  H.item23_two _ _ h1 h2 (three_nbr_ne H d₀ h3 j) (three_adj_nbr H d₀ h3 j)

/-- Two `9`-neighbours of a `3`-face do not occur (`item23_five`). -/
theorem three_not_99 (H : HK.HKData G) (d₀ : G.Dart)
    (h3 : H.ρ.faceLen (H.ρ.face d₀) = 3) (j : ℕ)
    (h1 : H.ρ.faceLen (H.ρ.nbr d₀ j) = 9) (h2 : H.ρ.faceLen (H.ρ.nbr d₀ (j + 2)) = 9) :
    False :=
  H.item23_five _ _ h1 h2 (three_nbr_ne H d₀ h3 j) (three_adj_nbr H d₀ h3 j)

end Erdos64.Planar.HK.S5

end
