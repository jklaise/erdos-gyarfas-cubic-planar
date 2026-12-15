/-
Erdős Problem 64, arithmetic part: the set `U`, the gaps and the set `S*`.
This file does not use Mathlib.
-/
module

/-!
# The set `U`, the gaps and the set `S*`

Source: `CORE_2026-11-12.md`, §1.2 and §4.1.

* `U` is the set of the integers `l ≥ 3` such that `[2l, 3l]` contains a power of `2`.
* The gap `G_K` is `[2^(K-1) + 1, ⌈2^(K+1)/3⌉ - 1]`. Each integer `l ≥ 3` is in `U` or in
  exactly one gap `G_K` with `K ≥ 3`.
* `S*` is the set of the `d` such that `d + 2` is in a gap. It is the union of the levels
  `J_k = [a_k, b_k]`, `k ≥ 3`, with `a_k = 2^(k-1) - 1` and `b_k = ⌈2^(k+1)/3⌉ - 3`.

## Main results

* `Erdos64.inU_or_inGap`, `Erdos64.not_inU_of_inGap`: zones and gaps.
* `Erdos64.inGap_add_iff`: for `m = 2^(K-1)`, `m + t` is in `G_K` exactly if `1 ≤ t` and
  `3 t + 1 ≤ m`.
* `Erdos64.inS_iff_not_inU`: `d` is in `S*` exactly if `d + 2` is not in `U` (for `d ≥ 1`).
* `Erdos64.inS_iff_lev`: `d` is in `S*` exactly if `d ≤ b_k` for `k = lev d`, and `k ≥ 3`.
* `Erdos64.lev_add_of_lt`, `Erdos64.lev_add_of_eq`: the level of a sum (source: Lemma 4.1).
-/

@[expose] public section

namespace Erdos64

/-! ### The set `U` and the gaps -/

/-- `InU l`: `l ≥ 3` and the interval `[2l, 3l]` contains a power of `2`. -/
def InU (l : Nat) : Prop := 3 ≤ l ∧ ∃ j, 2 * l ≤ 2 ^ j ∧ 2 ^ j ≤ 3 * l

/-- `InGap K l`: `l` is in the gap `G_K = [2^(K-1) + 1, ⌈2^(K+1)/3⌉ - 1]`. -/
def InGap (K l : Nat) : Prop := 2 ^ (K - 1) + 1 ≤ l ∧ l ≤ (2 ^ (K + 1) + 2) / 3 - 1

theorem inU_iff_log2 (l : Nat) : InU l ↔ 3 ≤ l ∧ 2 * l ≤ 2 ^ Nat.log2 (3 * l) := by
  constructor
  · rintro ⟨h3, j, h1, h2⟩
    have hj : j ≤ Nat.log2 (3 * l) := (Nat.le_log2 (by omega)).2 h2
    have := Nat.pow_le_pow_right (n := 2) (by decide) hj
    exact ⟨h3, by omega⟩
  · rintro ⟨h3, h⟩
    exact ⟨h3, _, h, Nat.log2_self_le (by omega)⟩

instance : DecidablePred InU := fun l => decidable_of_iff _ (inU_iff_log2 l).symm

instance (K : Nat) : DecidablePred (InGap K) := fun l =>
  inferInstanceAs (Decidable (2 ^ (K - 1) + 1 ≤ l ∧ l ≤ (2 ^ (K + 1) + 2) / 3 - 1))

/-- Each integer `l ≥ 3` is in `U` or in a gap `G_K` with `K ≥ 3`. -/
theorem inU_or_inGap {l : Nat} (h : 3 ≤ l) : InU l ∨ ∃ K, 3 ≤ K ∧ InGap K l := by
  have h1 : 2 ^ Nat.log2 l ≤ l := Nat.log2_self_le (by omega)
  have h2 : l < 2 ^ (Nat.log2 l + 1) := Nat.lt_log2_self
  generalize Nat.log2 l = p at h1 h2
  by_cases he : l = 2 ^ p
  · exact .inl ⟨h, p + 1, by omega, by omega⟩
  · by_cases hg : l ≤ (2 ^ (p + 1 + 1) + 2) / 3 - 1
    · have hp : 2 ≤ p := by
        refine Nat.le_of_not_gt fun hp => ?_
        have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_lt_succ hp)
        omega
      refine .inr ⟨p + 1, by omega, ?_, hg⟩
      rw [Nat.add_sub_cancel]
      omega
    · exact .inl ⟨h, p + 1 + 1, by omega, by omega⟩

/-- An integer in a gap is not in `U`. -/
theorem not_inU_of_inGap {K l : Nat} (h : InGap K l) : ¬ InU l := by
  obtain ⟨h1, h2⟩ := h
  rintro ⟨-, j, hj1, hj2⟩
  cases K with
  | zero => simp at h1 h2; omega
  | succ k =>
    rw [Nat.add_sub_cancel] at h1
    have hpos := Nat.two_pow_pos k
    by_cases hjk : j ≤ k + 1
    · have := Nat.pow_le_pow_right (n := 2) (by decide) hjk
      omega
    · have := Nat.pow_le_pow_right (n := 2) (by decide) (show k + 1 + 1 ≤ j by omega)
      omega

/-- The gaps are disjoint. -/
theorem inGap_unique {K K' l : Nat} (h : InGap K l) (h' : InGap K' l) (hK : 1 ≤ K)
    (hK' : 1 ≤ K') : K = K' := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', K' = k' + 1 := ⟨K' - 1, by omega⟩
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  rw [Nat.add_sub_cancel] at h1 h1'
  have hpos := Nat.two_pow_pos k
  have hpos' := Nat.two_pow_pos k'
  refine Nat.le_antisymm ?_ ?_
  · refine Nat.le_of_not_gt fun hlt => ?_
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show k' + 1 ≤ k by omega)
    omega
  · refine Nat.le_of_not_gt fun hlt => ?_
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show k + 1 ≤ k' by omega)
    omega

/-- The notation of the source for a length in the gap `G_K`: with `m = 2^(K-1)`, the length
`m + t` is in `G_K` exactly if `1 ≤ t` and `3 t + 1 ≤ m`. -/
theorem inGap_add_iff {K : Nat} (hK : 1 ≤ K) (t : Nat) :
    InGap K (2 ^ (K - 1) + t) ↔ 1 ≤ t ∧ 3 * t + 1 ≤ 2 ^ (K - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  have hpos := Nat.two_pow_pos k
  simp only [InGap, Nat.add_sub_cancel]
  omega

/-- A power of `2` is not a multiple of `3`. -/
theorem two_pow_mod_three (k : Nat) : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
  induction k with
  | zero => decide
  | succ k ih => omega

/-! ### The levels of the set `S*` -/

/-- The lower end `a_k = 2^(k-1) - 1` of the level `J_k` of the set `S*`. -/
def aLev (k : Nat) : Nat := 2 ^ (k - 1) - 1

/-- The upper end `b_k = ⌈2^(k+1)/3⌉ - 3` of the level `J_k` of the set `S*`. -/
def bLev (k : Nat) : Nat := (2 ^ (k + 1) + 2) / 3 - 3

/-- The `k` with `a_k ≤ D < a_(k+1)`. If `D` is in `S*`, this is the level of `D`. -/
def lev (D : Nat) : Nat := Nat.log2 (D + 1) + 1

/-- `InS d`: `d` is in the set `S*`, the union of the levels `[a_k, b_k]`, `k ≥ 3`. -/
def InS (d : Nat) : Prop := ∃ k, 3 ≤ k ∧ aLev k ≤ d ∧ d ≤ bLev k

theorem aLev_lev_le (D : Nat) : aLev (lev D) ≤ D := by
  have h := Nat.log2_self_le (n := D + 1) (by omega)
  simp only [aLev, lev, Nat.add_sub_cancel]
  omega

theorem lt_aLev_lev_succ (D : Nat) : D < aLev (lev D + 1) := by
  have h := Nat.lt_log2_self (n := D + 1)
  simp only [aLev, lev, Nat.add_sub_cancel]
  omega

theorem one_le_lev (D : Nat) : 1 ≤ lev D := Nat.le_add_left 1 _

/-- `lev D` is the only `k ≥ 1` with `a_k ≤ D < a_(k+1)`. -/
theorem lev_eq_of_le_of_lt {D k : Nat} (hk : 1 ≤ k) (h1 : aLev k ≤ D) (h2 : D < aLev (k + 1)) :
    lev D = k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [aLev, Nat.add_sub_cancel] at h1 h2
  have hj : j ≤ Nat.log2 (D + 1) := (Nat.le_log2 (by omega)).2 (by omega)
  have hj' : Nat.log2 (D + 1) < j + 1 := (Nat.log2_lt (by omega)).2 (by omega)
  simp only [lev]
  omega

theorem three_le_aLev_lev {D : Nat} (h : 3 ≤ D) : 3 ≤ aLev (lev D) := by
  have h2 : 2 ≤ Nat.log2 (D + 1) := (Nat.le_log2 (by omega)).2 (by omega)
  have h4 : 2 ^ 2 ≤ 2 ^ Nat.log2 (D + 1) := Nat.pow_le_pow_right (by decide) h2
  simp only [aLev, lev, Nat.add_sub_cancel]
  omega

theorem three_le_lev {D : Nat} (h : 3 ≤ D) : 3 ≤ lev D := by
  have h2 : 2 ≤ Nat.log2 (D + 1) := (Nat.le_log2 (by omega)).2 (by omega)
  simp only [lev]
  omega

theorem aLev_mono {j k : Nat} (h : j ≤ k) : aLev j ≤ aLev k := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) (show j - 1 ≤ k - 1 by omega)
  simp only [aLev]
  omega

theorem bLev_mono {j k : Nat} (h : j ≤ k) : bLev j ≤ bLev k := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) (show j + 1 ≤ k + 1 by omega)
  simp only [bLev]
  omega

/-- Each `k ≥ 3` is `j + 1 + 1 + 1`. With this form `omega` expands the powers of `2`. -/
private theorem exists_eq_add_three {k : Nat} (hk : 3 ≤ k) : ∃ j, k = j + 1 + 1 + 1 :=
  ⟨k - 3, by omega⟩

/-- The inequalities (4.1) of the source, for a level `k ≥ 3`. -/
theorem bLev_lt_aLev_succ {k : Nat} (hk : 3 ≤ k) : bLev k < aLev (k + 1) := by
  obtain ⟨j, rfl⟩ := exists_eq_add_three hk
  have := Nat.two_pow_pos j
  simp only [aLev, bLev, Nat.add_sub_cancel]
  omega

theorem bLev_lt_two_mul_aLev {k : Nat} (hk : 3 ≤ k) : bLev k < 2 * aLev k := by
  obtain ⟨j, rfl⟩ := exists_eq_add_three hk
  have := Nat.two_pow_pos j
  simp only [aLev, bLev, Nat.add_sub_cancel]
  omega

/-- A sharper form of `bLev_lt_two_mul_aLev`. Equality holds for `k = 3`. -/
theorem bLev_add_three_le {k : Nat} (hk : 3 ≤ k) : bLev k + 3 ≤ 2 * aLev k := by
  obtain ⟨j, rfl⟩ := exists_eq_add_three hk
  have := Nat.two_pow_pos j
  simp only [aLev, bLev, Nat.add_sub_cancel]
  omega

/-- If `D ≥ a_k` with `k ≥ 4` and `D ≤ 2 b_(k-1)`, then `2 D + 11 ≤ 3 a_k`. For `k = 4` there is
no such `D`. -/
theorem two_mul_add_eleven_le {k D : Nat} (hk : 4 ≤ k) (ha : aLev k ≤ D)
    (hD : D ≤ 2 * bLev (k - 1)) : 2 * D + 11 ≤ 3 * aLev k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 + 1 + 1 + 1 := ⟨k - 4, by omega⟩
  have := Nat.two_pow_pos j
  simp only [aLev, bLev, Nat.add_sub_cancel] at ha hD ⊢
  omega

theorem bLev_pred_add_bLev_lt {k : Nat} (hk : 3 ≤ k) : bLev (k - 1) + bLev k < aLev (k + 1) := by
  obtain ⟨j, rfl⟩ := exists_eq_add_three hk
  have := Nat.two_pow_pos j
  simp only [aLev, bLev, Nat.add_sub_cancel]
  omega

/-- A sharper form of `bLev_pred_add_bLev_lt`. -/
theorem bLev_pred_add_bLev_lt_two_mul {k : Nat} (hk : 3 ≤ k) :
    bLev (k - 1) + bLev k < 2 * aLev k := by
  obtain ⟨j, rfl⟩ := exists_eq_add_three hk
  have := Nat.two_pow_pos j
  simp only [aLev, bLev, Nat.add_sub_cancel]
  omega

/-- An element `d` of `S*` with `d > b_(k-1)` has `d ≥ a_k`. -/
theorem aLev_le_of_bLev_lt {d k : Nat} (hd : InS d) (h : bLev (k - 1) < d) : aLev k ≤ d := by
  obtain ⟨j, -, hja, hjb⟩ := hd
  by_cases hk : k ≤ j
  · have := aLev_mono hk
    omega
  · have := bLev_mono (show j ≤ k - 1 by omega)
    omega

theorem lev_lt_of_lt_aLev {d k : Nat} (h : d < aLev k) : lev d < k := by
  refine Nat.lt_of_not_ge fun hk => ?_
  have h1 := aLev_mono hk
  have h2 := aLev_lev_le d
  omega

theorem two_mul_bLev_lt {k : Nat} (hk : 3 ≤ k) : 2 * bLev k < aLev (k + 2) := by
  obtain ⟨j, rfl⟩ := exists_eq_add_three hk
  have := Nat.two_pow_pos j
  show 2 * bLev (j + 1 + 1 + 1) < aLev (j + 1 + 1 + 1 + 1 + 1)
  simp only [aLev, bLev, Nat.add_sub_cancel]
  omega

/-- `aLev (k + 1) = 2 * aLev k + 1` for `k ≥ 1`. -/
theorem aLev_succ {k : Nat} (hk : 1 ≤ k) : aLev (k + 1) = 2 * aLev k + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := Nat.two_pow_pos j
  simp only [aLev, Nat.add_sub_cancel]
  omega

/-- The level of an element of `S*` is `lev`. -/
theorem lev_eq_of_inS {d k : Nat} (hk : 3 ≤ k) (h1 : aLev k ≤ d) (h2 : d ≤ bLev k) :
    lev d = k :=
  lev_eq_of_le_of_lt (by omega) h1 (Nat.lt_of_le_of_lt h2 (bLev_lt_aLev_succ hk))

theorem inS_iff_lev (d : Nat) : InS d ↔ 3 ≤ lev d ∧ d ≤ bLev (lev d) := by
  constructor
  · rintro ⟨k, hk, h1, h2⟩
    rw [lev_eq_of_inS hk h1 h2]
    exact ⟨hk, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨lev d, h1, aLev_lev_le d, h2⟩

instance : DecidablePred InS := fun d => decidable_of_iff _ (inS_iff_lev d).symm

/-- `d` is in the level `J_k` exactly if `d + 2` is in the gap `G_k`. -/
theorem inGap_add_two_iff {k d : Nat} (hk : 3 ≤ k) :
    InGap k (d + 2) ↔ aLev k ≤ d ∧ d ≤ bLev k := by
  obtain ⟨j, rfl⟩ := exists_eq_add_three hk
  have := Nat.two_pow_pos j
  simp only [InGap, aLev, bLev, Nat.add_sub_cancel]
  omega

/-- `S*` is the set of the gap values minus `2`. -/
theorem inS_iff_not_inU {d : Nat} (hd : 1 ≤ d) : InS d ↔ ¬ InU (d + 2) := by
  constructor
  · rintro ⟨k, hk, h⟩
    exact not_inU_of_inGap ((inGap_add_two_iff hk).2 h)
  · intro h
    rcases inU_or_inGap (show 3 ≤ d + 2 by omega) with hU | ⟨K, hK, hG⟩
    · exact absurd hU h
    · exact ⟨K, hK, (inGap_add_two_iff hK).1 hG⟩

/-! ### The level of a sum (source: Lemma 4.1) -/

/-- If `x`, `y` and `x + y` are in `S*` and the level of `x` is below the level of `y`, then
`x + y` has the level of `y`. -/
theorem lev_add_of_lt {x y : Nat} (hx : InS x) (hy : InS y) (h : lev x < lev y) :
    lev (x + y) = lev y := by
  obtain ⟨hx3, hxb⟩ := (inS_iff_lev x).1 hx
  obtain ⟨hy3, hyb⟩ := (inS_iff_lev y).1 hy
  have h1 := aLev_lev_le y
  have h2 : bLev (lev x) ≤ bLev (lev y - 1) := bLev_mono (by omega)
  have h3 := bLev_pred_add_bLev_lt hy3
  exact lev_eq_of_le_of_lt (by omega) (by omega) (by omega)

/-- If `x`, `y` and `x + y` are in `S*` and `x`, `y` have the same level `j`, then `x + y` has the
level `j + 1`. -/
theorem lev_add_of_eq {x y : Nat} (hx : InS x) (hy : InS y) (hxy : InS (x + y))
    (h : lev x = lev y) : lev (x + y) = lev y + 1 := by
  obtain ⟨hx3, hxb⟩ := (inS_iff_lev x).1 hx
  obtain ⟨hy3, hyb⟩ := (inS_iff_lev y).1 hy
  obtain ⟨k, hk, hk1, hk2⟩ := hxy
  have hl := lev_eq_of_inS hk hk1 hk2
  have ha := aLev_lev_le x
  have ha' := aLev_lev_le y
  have h1 := bLev_lt_two_mul_aLev hy3
  have h2 := two_mul_bLev_lt hy3
  rw [h] at hxb ha
  -- `b_j < x + y < a_(j+2)` and `x + y` is in `J_k`: thus `k = j + 1`.
  have hk3 : lev y < k := by
    refine Nat.lt_of_not_ge fun hle => ?_
    have := bLev_mono hle
    omega
  have hk4 : k < lev y + 2 := by
    refine Nat.lt_of_not_ge fun hle => ?_
    have := aLev_mono hle
    omega
  omega

end Erdos64
