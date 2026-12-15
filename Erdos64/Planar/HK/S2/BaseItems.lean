/-
Erdős Problem 64 for cubic planar graphs: the items 2.2 (1), (2) and 2.3 (0)–(6) of
Heckman–Krakovski, Section 2, under the interface `HKData`.
-/
module

public import Erdos64.Planar.HK.S2.BaseTree
public import Erdos64.Planar.HK.S2.BaseFace

/-!
# Items 2.2 and 2.3 of [HK]

Under the interface `HK.HKData G` (no `3`-connectivity, the exceptional faces `exc` of length at
least `129`):

* `HK.HKData.item22_one` ([HK] 2.2 (1)): the sum of the lengths of a leaf-ordered tree of faces is
  not `2 (k - 1) + 2 ^ m`, for `2 ≤ m ≤ 7`.
* `HK.HKData.item22_two` ([HK] 2.2 (2)): the three faces at a dart do not have total length
  `6 + 2 ^ m`.
* [HK] 2.2 (3) is `HK.HKData.item22_three`, in `Base.lean`.
* `HK.HKData.item23_*` ([HK] 2.3): the consequences listed in items (0)–(6).

Each item of 2.3 is an instance of 2.2 (1) or 2.2 (2) with explicit sizes. The `2 ^ m` are the
forbidden lengths `4, 8, 16, 32, 64, 128` of `HK.U7`.
-/

@[expose] public section

namespace Erdos64.Planar

open SimpleGraph Finset

namespace HK

/-- `2 ^ m` is a forbidden length for `2 ≤ m ≤ 7`. -/
theorem two_pow_mem_U7 {m : ℕ} (hm2 : 2 ≤ m) (hm7 : m ≤ 7) : 2 ^ m ∈ U7 := by
  interval_cases m <;> decide

/-- `2 ^ m ≤ 128` for `m ≤ 7`. -/
theorem two_pow_le_128 {m : ℕ} (hm7 : m ≤ 7) : 2 ^ m ≤ 128 := by
  interval_cases m <;> norm_num

namespace HKData

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (H : HKData G)

/-- [HK] 2.2 (1): for a leaf-ordered tree of faces `f 0, …, f n` (distinct, each `f i` adjacent to
exactly one earlier face), the sum of the lengths is not `2 n + 2 ^ m` for `2 ≤ m ≤ 7`. The
exceptional faces are handled by the size bound, the normal ones by the cycle `exists_isCyc_tree`
(length `∑ |f i| - 2 n`) and `noU7`. -/
theorem item22_one (n m : ℕ) (hm2 : 2 ≤ m) (hm7 : m ≤ 7) (f : ℕ → H.ρ.Face)
    (hinj : ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j)
    (htree : ∀ i, 1 ≤ i → i ≤ n → ∃! j, j < i ∧ H.FaceAdj (f i) (f j)) :
    ∑ i ∈ Finset.range (n + 1), H.ρ.faceLen (f i) ≠ 2 * n + 2 ^ m := by
  intro hsum
  by_cases hA : ∃ i ≤ n, f i ∈ H.exc
  · obtain ⟨i, hi, hexc⟩ := hA
    have h129 : 129 ≤ H.ρ.faceLen (f i) := H.exc_len _ hexc
    have hi' : i ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
    rw [← Finset.add_sum_erase _ _ hi'] at hsum
    have h3 : ∑ j ∈ (Finset.range (n + 1)).erase i, (3 : ℕ) ≤
        ∑ j ∈ (Finset.range (n + 1)).erase i, H.ρ.faceLen (f j) :=
      Finset.sum_le_sum fun j _ => H.three_le_faceLen _
    have hcard : ∑ j ∈ (Finset.range (n + 1)).erase i, (3 : ℕ) = 3 * n := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hi', Finset.card_range]
      omega
    have h128 := two_pow_le_128 hm7
    omega
  · simp only [not_exists, not_and] at hA
    have hnorm : ∀ i ≤ n, H.Normal (f i) := fun i hi => hA i hi
    obtain ⟨l, hl, hlen, -⟩ := H.exists_isCyc_tree n f hinj hnorm htree
    have hl' : l.length = 2 ^ m := by omega
    exact H.noU7 l hl (by rw [hl']; exact two_pow_mem_U7 hm2 hm7)

/-- [HK] 2.2 (2): the three faces at a dart `d` (at the vertex `d.fst`) have total length
different from `6 + 2 ^ m`, for `2 ≤ m ≤ 7`. -/
theorem item22_two (m : ℕ) (hm2 : 2 ≤ m) (hm7 : m ≤ 7) (d : G.Dart) :
    H.ρ.faceLen (H.ρ.face d) + H.ρ.faceLen (H.ρ.face (H.ρ.rot d)) +
      H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) ≠ 6 + 2 ^ m := by
  intro hsum
  have h3p := H.three_le_faceLen (H.ρ.face d)
  have h3q := H.three_le_faceLen (H.ρ.face (H.ρ.rot d))
  have h3r := H.three_le_faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d)))
  have h128 := two_pow_le_128 hm7
  by_cases hp : H.Normal (H.ρ.face d)
  · by_cases hq : H.Normal (H.ρ.face (H.ρ.rot d))
    · obtain ⟨l, hl, hlen, -⟩ := H.exists_isCyc_three_faces d hp hq
      have hl' : l.length = 2 ^ m := by omega
      exact H.noU7 l hl (by rw [hl']; exact two_pow_mem_U7 hm2 hm7)
    · have hexc : H.ρ.face (H.ρ.rot d) ∈ H.exc := by simpa [HKData.Normal] using hq
      have := H.exc_len _ hexc
      omega
  · have hexc : H.ρ.face d ∈ H.exc := by simpa [HKData.Normal] using hp
    have := H.exc_len _ hexc
    omega

/-- Two distinct faces with `|f| + |g| = 2 + 2 ^ m` (`2 ≤ m ≤ 7`) are not adjacent: if they
were, the two faces would form a tree whose boundary has length `|f| + |g| - 2 = 2 ^ m`, which is
forbidden. -/
theorem not_faceAdj_of_sum (m : ℕ) (hm2 : 2 ≤ m) (hm7 : m ≤ 7) (f g : H.ρ.Face) (hfg : f ≠ g)
    (hsum : H.ρ.faceLen f + H.ρ.faceLen g = 2 + 2 ^ m) : ¬ H.FaceAdj f g := by
  intro hadj
  let F : ℕ → H.ρ.Face := fun i => if i = 0 then f else g
  have F0 : F 0 = f := rfl
  have F1 : F 1 = g := rfl
  have hinj : ∀ i ≤ 1, ∀ j ≤ 1, F i = F j → i = j := by
    intro i hi j hj hij
    interval_cases i <;> interval_cases j
    · rfl
    · rw [F0, F1] at hij
      exact absurd hij hfg
    · rw [F1, F0] at hij
      exact absurd hij.symm hfg
    · rfl
  have htree : ∀ i, 1 ≤ i → i ≤ 1 → ∃! j, j < i ∧ H.FaceAdj (F i) (F j) := by
    intro i h1 hi
    interval_cases i
    refine ⟨0, ⟨by norm_num, ?_⟩, fun j hj => ?_⟩
    · rw [F1, F0]
      exact H.faceAdj_comm hadj
    · have hj0 : j < 1 := hj.1
      omega
  have := H.item22_one 1 m hm2 hm7 F hinj htree
  apply this
  rw [Finset.sum_range_succ, Finset.sum_range_one, F0, F1]
  omega

include H in
/-- [HK] 2.3 (0): there are no cycles of length `4`, `8` or `16`. -/
theorem item23_zero (l : List V) (hl : Erdos64.IsCyc G.Adj l) :
    l.length ≠ 4 ∧ l.length ≠ 8 ∧ l.length ≠ 16 := by
  have hU : ∀ n, n ∈ U7 → l.length ≠ n := fun n hn h => H.noU7 l hl (by rw [h]; exact hn)
  exact ⟨hU 4 (by decide), hU 8 (by decide), hU 16 (by decide)⟩

/-- [HK] 2.3 (1): no two `3`-faces are adjacent. -/
theorem item23_one (f g : H.ρ.Face) (hf : H.ρ.faceLen f = 3) (hg : H.ρ.faceLen g = 3)
    (hfg : f ≠ g) : ¬ H.FaceAdj f g :=
  H.not_faceAdj_of_sum 2 (by norm_num) (by norm_num) f g hfg (by rw [hf, hg]; norm_num)

/-- [HK] 2.3 (2): no two `5`-faces are adjacent. -/
theorem item23_two (f g : H.ρ.Face) (hf : H.ρ.faceLen f = 5) (hg : H.ρ.faceLen g = 5)
    (hfg : f ≠ g) : ¬ H.FaceAdj f g :=
  H.not_faceAdj_of_sum 3 (by norm_num) (by norm_num) f g hfg (by rw [hf, hg]; norm_num)

/-- [HK] 2.3 (3): a `6`-face is adjacent to at most one `3`-face. The two `3`-faces `g`, `h` (if
distinct) are not adjacent by 2.3 (1), so `g – f – h` is a path of faces with boundary of length
`3 + 6 + 3 - 4 = 8`. -/
theorem item23_three (f g h : H.ρ.Face) (hf6 : H.ρ.faceLen f = 6) (hg3 : H.ρ.faceLen g = 3)
    (hh3 : H.ρ.faceLen h = 3) (hfg : H.FaceAdj f g) (hfh : H.FaceAdj f h) : g = h := by
  by_contra hgh
  have hfg' : f ≠ g := fun e => by
    rw [e] at hf6
    omega
  have hfh' : f ≠ h := fun e => by
    rw [e] at hf6
    omega
  have hnot : ¬ H.FaceAdj g h := H.item23_one g h hg3 hh3 hgh
  let F : ℕ → H.ρ.Face := fun i => if i = 0 then g else if i = 1 then f else h
  have F0 : F 0 = g := rfl
  have F1 : F 1 = f := rfl
  have F2 : F 2 = h := rfl
  have hinj : ∀ i ≤ 2, ∀ j ≤ 2, F i = F j → i = j := by
    intro i hi j hj hij
    interval_cases i <;> interval_cases j
    · rfl
    · rw [F0, F1] at hij
      exact absurd hij.symm hfg'
    · rw [F0, F2] at hij
      exact absurd hij hgh
    · rw [F1, F0] at hij
      exact absurd hij hfg'
    · rfl
    · rw [F1, F2] at hij
      exact absurd hij hfh'
    · rw [F2, F0] at hij
      exact absurd hij.symm hgh
    · rw [F2, F1] at hij
      exact absurd hij.symm hfh'
    · rfl
  have htree : ∀ i, 1 ≤ i → i ≤ 2 → ∃! j, j < i ∧ H.FaceAdj (F i) (F j) := by
    intro i h1 hi
    interval_cases i
    · refine ⟨0, ⟨by norm_num, ?_⟩, fun j hj => ?_⟩
      · rw [F1, F0]
        exact hfg
      · have hj0 : j < 1 := hj.1
        omega
    · refine ⟨1, ⟨by norm_num, ?_⟩, fun j hj => ?_⟩
      · rw [F2, F1]
        exact H.faceAdj_comm hfh
      · obtain ⟨hj2, hadj⟩ := hj
        interval_cases j
        · rw [F2, F0] at hadj
          exact absurd (H.faceAdj_comm hadj) hnot
        · rfl
  have := H.item22_one 2 3 (by norm_num) (by norm_num) F hinj htree
  apply this
  simp [Finset.sum_range_succ, F0, F1, F2, hf6, hg3, hh3]

/-- [HK] 2.3 (4): no vertex has three faces of lengths `3`, `5`, `6` (in the cyclic order of the
rotation at the dart `d`): the total length of the three faces is not `14 = 6 + 2 ^ 3`. For the
other rotation orders, use `item22_two 3 d` directly, which is order-independent. -/
theorem item23_four (d : G.Dart) :
    ¬ (H.ρ.faceLen (H.ρ.face d) = 3 ∧ H.ρ.faceLen (H.ρ.face (H.ρ.rot d)) = 5 ∧
      H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) = 6) := by
  rintro ⟨h1, h2, h3⟩
  exact H.item22_two 3 (by norm_num) (by norm_num) d (by rw [h1, h2, h3]; norm_num)

/-- [HK] 2.3 (5): no two `9`-faces are adjacent. -/
theorem item23_five (f g : H.ρ.Face) (hf : H.ρ.faceLen f = 9) (hg : H.ρ.faceLen g = 9)
    (hfg : f ≠ g) : ¬ H.FaceAdj f g :=
  H.not_faceAdj_of_sum 4 (by norm_num) (by norm_num) f g hfg (by rw [hf, hg]; norm_num)

/-- [HK] 2.3 (6): no vertex has three faces of lengths `9`, `3`, `10` (in the cyclic order of the
rotation at the dart `d`): the total length `22 = 6 + 2 ^ 4` is excluded. For the other rotation
orders, use `item22_two 4 d` directly, which is order-independent. -/
theorem item23_six (d : G.Dart) :
    ¬ (H.ρ.faceLen (H.ρ.face d) = 9 ∧ H.ρ.faceLen (H.ρ.face (H.ρ.rot d)) = 3 ∧
      H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) = 10) := by
  rintro ⟨h1, h2, h3⟩
  exact H.item22_two 4 (by norm_num) (by norm_num) d (by rw [h1, h2, h3]; norm_num)

end HKData

end HK

end Erdos64.Planar
