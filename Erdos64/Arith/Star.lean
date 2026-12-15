/-
Erdős Problem 64, arithmetic part: the cluster bound and the inequality (★).
This file does not use Mathlib.
-/
module

public import Erdos64.Arith.Gplus

/-!
# The cluster bound and the inequality (★)

Source: `CORE_2026-11-12.md`, (2.1), the cluster bound of §3 and §5.4.

Let `V = m + t` be in the gap `G_K`, with `m = 2^(K-1)`. The source defines `c_K = ⌈2m/3⌉`,
`2w = min(t, 2 c_K - 4 - V)` and the cluster bound `r(V)`. A cycle of length `V` with no hole in a
`U`-free diagram needs `4 m < 16 r(V) + 5 t`. Thus the inequality

  (★)  `16 r(V) + 5 t ≤ 4 m`

gives Theorem H for the length `V`.

## Main definitions

* `Erdos64.cZone`: `c_K` as a function of `m`.
* `Erdos64.twoW`: `2w` as a function of `m` and `t`.
* `Erdos64.clusterBound`: `r(V)` as a function of `m` and `t`, with a function `g` in the place of
  `G⁺`.

## Main results

* `Erdos64.star`: (★) for each `m` and each `t` with `3 t + 1 ≤ m`.
* `Erdos64.star_twelve`: the second form `12 r(V) + 5 t ≤ 3 m`, for a covering lemma with the
  ratio `3/8`.
* `Erdos64.star_prod`: the product form `12 G⁺(t + 1) G⁺(2w) + 5 t + 7 ≤ 3 m`. The proof of
  Theorem H for diagrams (`Erdos64.Core.Main`) uses this form.

## Implementation notes

The proof of the source has three parts: a table of `gplus` on `[0, 269]`, a power bound with the
real exponent `0.45`, and a hand calculation for `K = 5, 6, 7`. The proof in this file is
different. It uses only the square bound `gplus_mul_self_le`. Let `a = t + 2` and `b = 2w + 1`.
Then `r(V) ^ 2 ≤ a b`, thus `16 r(V) ≤ 7 a + 12 b` (inequality of the arithmetic and the geometric
mean). The definition of `2w` gives `3 (a + b) ≤ m + 1`, thus `7 a + 12 b + 6 ≤ 4 m - 5 t`.
This proof does not use that `m` is a power of `2`.
-/

@[expose] public section

namespace Erdos64

/-- `c_K = ⌈2m/3⌉`, the least value of the zone `Z_K`, as a function of `m = 2^(K-1)`. -/
def cZone (m : Nat) : Nat := (2 * m + 2) / 3

/-- The number `2w` of the source, (2.1), for the length `V = m + t`. -/
def twoW (m t : Nat) : Nat := min t (2 * cZone m - 4 - (m + t))

/-- The cluster bound `r(V)` of the source for the length `V = m + t`, with the function `g` in
the place of `G⁺`. -/
def clusterBound (g : Nat → Nat) (m t : Nat) : Nat :=
  if 2 * cZone m - 4 < m + t then 0
  else min ((t + 1 + twoW m t) / 2 + 1) (g (t + 1) * g (twoW m t))

theorem twoW_le (m t : Nat) : twoW m t ≤ t := Nat.min_le_left _ _

/-- `clusterBound g m t` uses `g` only at `t + 1` and at `twoW m t`, and it is monotone in `g`. -/
theorem clusterBound_mono {g g' : Nat → Nat} {m t : Nat} (h1 : g (t + 1) ≤ g' (t + 1))
    (h2 : g (twoW m t) ≤ g' (twoW m t)) : clusterBound g m t ≤ clusterBound g' m t := by
  unfold clusterBound
  by_cases h : 2 * cZone m - 4 < m + t
  · rw [ite_eq_left h, ite_eq_left h]
    exact Nat.le_refl 0
  · rw [ite_eq_right h, ite_eq_right h]
    have hmul := Nat.mul_le_mul h1 h2
    omega

/-- The lengths `n` with `m / 3 ≤ n ≤ m / 2` are in `U`, for `m = 2 ^ j`. -/
theorem inU_of_pow_le_of_le_pow {j n : Nat} (h3 : 3 ≤ n) (h1 : 2 ^ j ≤ 3 * n)
    (h2 : 2 * n ≤ 2 ^ j) : InU n :=
  ⟨h3, j, h2, h1⟩

/-- The zone `Z_K = [c_K, m]` is in `U`, for `m = 2 ^ j`. -/
theorem inU_of_cZone_le {j n : Nat} (h3 : 3 ≤ n) (h1 : cZone (2 ^ j) ≤ n) (h2 : n ≤ 2 ^ j) :
    InU n := by
  unfold cZone at h1
  refine ⟨h3, j + 1, ?_, ?_⟩ <;> rw [Nat.pow_succ] <;> omega

/-- If a long chord is possible (`m + t ≤ 2 c_K - 4`), then `3 t + 3 (2w) + 8 ≤ m`. -/
theorem three_mul_twoW_le {m t : Nat} (hm : 3 * t + 1 ≤ m) (h : m + t ≤ 2 * cZone m - 4) :
    3 * t + 3 * twoW m t + 8 ≤ m := by
  have hc : 3 * cZone m ≤ 2 * m + 2 := by
    unfold cZone
    omega
  have hw : twoW m t ≤ 2 * cZone m - 4 - (m + t) := Nat.min_le_right _ _
  omega

/-- The parameter `t` of a length in the gap `G_K`. -/
theorem exists_of_inGap {K n : Nat} (hK : 1 ≤ K) (h : InGap K n) :
    ∃ t, n = 2 ^ (K - 1) + t ∧ 1 ≤ t ∧ 3 * t + 1 ≤ 2 ^ (K - 1) := by
  have h1 : 2 ^ (K - 1) + 1 ≤ n := h.1
  have hn : n = 2 ^ (K - 1) + (n - 2 ^ (K - 1)) := by omega
  refine ⟨n - 2 ^ (K - 1), hn, ?_⟩
  rw [hn] at h
  exact (inGap_add_iff hK _).1 h

/-- If `r ^ 2 ≤ a b`, then `16 r ≤ 7 a + 12 b`. -/
theorem sixteen_mul_le {r a b : Nat} (h : r * r ≤ a * b) : 16 * r ≤ 7 * a + 12 * b := by
  refine Nat.le_of_not_gt fun hlt => ?_
  have h1 := Nat.mul_self_lt_mul_self hlt
  have h2 : (7 * a + 12 * b) * (7 * a + 12 * b) = 49 * (a * a) + 168 * (a * b) + 144 * (b * b) := by
    grind
  have h3 : 16 * r * (16 * r) = 256 * (r * r) := by grind
  have h4 := two_mul_mul_le (7 * a) (12 * b)
  have h5 : 7 * a * (12 * b) = 84 * (a * b) := by grind
  have h6 : 7 * a * (7 * a) = 49 * (a * a) := by grind
  have h7 : 12 * b * (12 * b) = 144 * (b * b) := by grind
  omega

/-- The inequality (★): `16 r(V) + 5 t ≤ 4 m` for `V = m + t` with `3 t + 1 ≤ m`. -/
theorem star {m t : Nat} (hm : 3 * t + 1 ≤ m) :
    16 * clusterBound gplus m t + 5 * t ≤ 4 * m := by
  unfold clusterBound
  by_cases h : 2 * cZone m - 4 < m + t
  · rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    have hc : 3 * cZone m ≤ 2 * m + 2 := by
      unfold cZone
      omega
    have hw : twoW m t ≤ 2 * cZone m - 4 - (m + t) := Nat.min_le_right _ _
    have hpq : gplus (t + 1) * gplus (twoW m t) * (gplus (t + 1) * gplus (twoW m t)) ≤
        (t + 1 + 1) * (twoW m t + 1) := by
      rw [Nat.mul_mul_mul_comm]
      exact Nat.mul_le_mul (gplus_mul_self_le _) (gplus_mul_self_le _)
    have key := sixteen_mul_le hpq
    have hmin := Nat.min_le_right ((t + 1 + twoW m t) / 2 + 1)
      (gplus (t + 1) * gplus (twoW m t))
    omega

/-- If `r ^ 2 ≤ a b`, then `12 r ≤ 4 a + 9 b`. -/
theorem twelve_mul_le {r a b : Nat} (h : r * r ≤ a * b) : 12 * r ≤ 4 * a + 9 * b := by
  refine Nat.le_of_not_gt fun hlt => ?_
  have h1 := Nat.mul_self_lt_mul_self hlt
  have h2 : (4 * a + 9 * b) * (4 * a + 9 * b) = 16 * (a * a) + 72 * (a * b) + 81 * (b * b) := by
    grind
  have h3 : 12 * r * (12 * r) = 144 * (r * r) := by grind
  have h4 := two_mul_mul_le (4 * a) (9 * b)
  have h5 : 4 * a * (9 * b) = 36 * (a * b) := by grind
  have h6 : 4 * a * (4 * a) = 16 * (a * a) := by grind
  have h7 : 9 * b * (9 * b) = 81 * (b * b) := by grind
  omega

/-- The product form of (★) for the covering ratio `3/8`. If a long chord is possible
(`m + t ≤ 2 c_K - 4`), then `12 G⁺(t + 1) G⁺(2w) + 5 t + 7 ≤ 3 m`. -/
theorem star_prod {m t : Nat} (hm : 3 * t + 1 ≤ m) (h : m + t ≤ 2 * cZone m - 4) :
    12 * (gplus (t + 1) * gplus (twoW m t)) + 5 * t + 7 ≤ 3 * m := by
  have hc : 3 * cZone m ≤ 2 * m + 2 := by
    unfold cZone
    omega
  have hw : twoW m t ≤ 2 * cZone m - 4 - (m + t) := Nat.min_le_right _ _
  have hpq : gplus (t + 1) * gplus (twoW m t) * (gplus (t + 1) * gplus (twoW m t)) ≤
      (t + 1 + 1) * (twoW m t + 1) := by
    rw [Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul (gplus_mul_self_le _) (gplus_mul_self_le _)
  have key := twelve_mul_le hpq
  omega

/-- A second form of (★), for a covering lemma with the ratio `3/8` in the place of `4/9`:
`12 r(V) + 5 t ≤ 3 m` for `V = m + t` with `3 t + 1 ≤ m`. -/
theorem star_twelve {m t : Nat} (hm : 3 * t + 1 ≤ m) :
    12 * clusterBound gplus m t + 5 * t ≤ 3 * m := by
  unfold clusterBound
  by_cases h : 2 * cZone m - 4 < m + t
  · rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    have hc : 3 * cZone m ≤ 2 * m + 2 := by
      unfold cZone
      omega
    have hw : twoW m t ≤ 2 * cZone m - 4 - (m + t) := Nat.min_le_right _ _
    have hpq : gplus (t + 1) * gplus (twoW m t) * (gplus (t + 1) * gplus (twoW m t)) ≤
        (t + 1 + 1) * (twoW m t + 1) := by
      rw [Nat.mul_mul_mul_comm]
      exact Nat.mul_le_mul (gplus_mul_self_le _) (gplus_mul_self_le _)
    have key := twelve_mul_le hpq
    have hmin := Nat.min_le_right ((t + 1 + twoW m t) / 2 + 1)
      (gplus (t + 1) * gplus (twoW m t))
    omega

/-- The inequality (★) in the notation of the source: for each `n` in a gap `G_K`. -/
theorem star_of_inGap {K n : Nat} (hK : 1 ≤ K) (h : InGap K n) :
    16 * clusterBound gplus (2 ^ (K - 1)) (n - 2 ^ (K - 1)) + 5 * (n - 2 ^ (K - 1)) ≤
      4 * 2 ^ (K - 1) := by
  obtain ⟨t, hn, -, ht⟩ := exists_of_inGap hK h
  have e : n - 2 ^ (K - 1) = t := by omega
  rw [e]
  exact star ht

end Erdos64
