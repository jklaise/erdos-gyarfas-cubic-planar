/-
Erdős Problem 64, arithmetic part: the recursion `gplus` and the square bound.
This file does not use Mathlib.
-/
module

public import Erdos64.Arith.Basic

/-!
# The recursion `gplus`

Source: `CORE_2026-11-12.md`, §4.3 (the recursion `G⁺`).

The set `S*` is the union of the levels `J_k = [a_k, b_k]`, `k ≥ 3` (file `Basic`). The function
`gplus` is an upper bound for the size of a set of integers whose differences are all in `S*`
(that proof is not in this file).

## Main definitions

* `Erdos64.gStep`: one step of the recursion. `gStep g D` uses `g` only at arguments below `D`.
* `Erdos64.gplus`: the function with `gplus D = gStep gplus D` (`Erdos64.gplus_eq`).

## Main results

* `Erdos64.gplus_le_of_gStep_le`: a function `B` with `gStep B D ≤ B D` for all `D ≤ N` is an
  upper bound of `gplus` on `[0, N]`.
* `Erdos64.gplus_sq_le`: `gplus D ^ 2 ≤ D + 1` for each `D`.

## Implementation notes

`gplus` is not made for evaluation. The source has the bound `gplus x ≤ 1.08 * (x + 1) ^ 0.45`
(Lemma 4.4), with real powers and a table of `gplus` on `[0, 269]`. The square bound
`gplus_sq_le` is weaker, but its proof is an induction in `Nat` with no table. The square bound is
sufficient for the inequality (★) of the file `Star`.
-/

@[expose] public section

namespace Erdos64

/-- `maxUpTo n f` is the largest of the values `f 0, …, f n`. -/
def maxUpTo : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | n + 1, f => max (maxUpTo n f) (f (n + 1))

theorem le_maxUpTo {n i : Nat} (f : Nat → Nat) (h : i ≤ n) : f i ≤ maxUpTo n f := by
  induction n with
  | zero =>
    have hi : i = 0 := by omega
    subst hi
    exact Nat.le_refl _
  | succ n ih =>
    simp only [maxUpTo]
    by_cases hi : i ≤ n
    · have := ih hi
      omega
    · have hi' : i = n + 1 := by omega
      subst hi'
      omega

theorem maxUpTo_mono {n : Nat} {f f' : Nat → Nat} (h : ∀ i, i ≤ n → f i ≤ f' i) :
    maxUpTo n f ≤ maxUpTo n f' := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    have h1 := ih fun i hi => h i (Nat.le_succ_of_le hi)
    have h2 := h (n + 1) (Nat.le_refl _)
    simp only [maxUpTo]
    omega

/-- The term `T2` of the recursion: the largest value of `g l + g (s - l)` for `l ≤ s`. -/
def pairMax (g : Nat → Nat) (s : Nat) : Nat :=
  maxUpTo s fun l => g l + g (s - l)

/-- The term `T3` of the recursion: the largest value of `g u + pairMax g (s - u)` for
`u ≤ min b s`. -/
def tripleMax (g : Nat → Nat) (s b : Nat) : Nat :=
  maxUpTo (min b s) fun u => g u + pairMax g (s - u)

theorem pairMax_mono {g g' : Nat → Nat} {s : Nat} (h : ∀ i, i ≤ s → g i ≤ g' i) :
    pairMax g s ≤ pairMax g' s :=
  maxUpTo_mono fun l hl => Nat.add_le_add (h l hl) (h (s - l) (Nat.sub_le s l))

theorem tripleMax_mono {g g' : Nat → Nat} {s : Nat} (b : Nat) (h : ∀ i, i ≤ s → g i ≤ g' i) :
    tripleMax g s b ≤ tripleMax g' s b :=
  maxUpTo_mono fun u hu =>
    Nat.add_le_add (h u (Nat.le_trans hu (Nat.min_le_right b s)))
      (pairMax_mono fun i hi => h i (Nat.le_trans hi (Nat.sub_le s u)))

/-- One step of the recursion `G⁺` of the source (§4.3), with the function `g` for the smaller
arguments. With `K = lev D`:
* `gStep g D = 1` for `D ≤ 2`.
* `gStep g D = g (D - 1)` if `D` is not in `S*`.
* If `D` is in `J_K`, `gStep g D` is the largest of `g (D - 1)`, `pairMax g (D - a_K)` and, if
  `K ≥ 4` and `D ≤ 2 b_(K-1)`, `tripleMax g (D - a_K + 1) (2 b_(K-1) - D)`. -/
def gStep (g : Nat → Nat) (D : Nat) : Nat :=
  if D ≤ 2 then 1
  else if D ≤ bLev (lev D) then
    max (g (D - 1)) (max (pairMax g (D - aLev (lev D)))
      (if 4 ≤ lev D ∧ D ≤ 2 * bLev (lev D - 1) then
        tripleMax g (D - aLev (lev D) + 1) (2 * bLev (lev D - 1) - D)
      else 0))
  else g (D - 1)

/-- `gStep g D` uses `g` only at arguments below `D`, and it is monotone in `g`. -/
theorem gStep_mono {g g' : Nat → Nat} {D : Nat} (h : ∀ i, i < D → g i ≤ g' i) :
    gStep g D ≤ gStep g' D := by
  unfold gStep
  by_cases h2 : D ≤ 2
  · rw [ite_eq_left h2, ite_eq_left h2]
    exact Nat.le_refl 1
  · have ha := three_le_aLev_lev (D := D) (by omega)
    have h1 : g (D - 1) ≤ g' (D - 1) := h _ (by omega)
    rw [ite_eq_right h2, ite_eq_right h2]
    by_cases hb : D ≤ bLev (lev D)
    · rw [ite_eq_left hb, ite_eq_left hb]
      have hp : pairMax g (D - aLev (lev D)) ≤ pairMax g' (D - aLev (lev D)) :=
        pairMax_mono fun i hi => h i (by omega)
      by_cases hc : 4 ≤ lev D ∧ D ≤ 2 * bLev (lev D - 1)
      · rw [ite_eq_left hc, ite_eq_left hc]
        have ht : tripleMax g (D - aLev (lev D) + 1) (2 * bLev (lev D - 1) - D) ≤
            tripleMax g' (D - aLev (lev D) + 1) (2 * bLev (lev D - 1) - D) :=
          tripleMax_mono _ fun i hi => h i (by omega)
        omega
      · rw [ite_eq_right hc, ite_eq_right hc]
        omega
    · rw [ite_eq_right hb, ite_eq_right hb]
      exact h1

theorem gStep_congr {g g' : Nat → Nat} {D : Nat} (h : ∀ i, i < D → g i = g' i) :
    gStep g D = gStep g' D :=
  Nat.le_antisymm (gStep_mono fun i hi => Nat.le_of_eq (h i hi))
    (gStep_mono fun i hi => Nat.le_of_eq (h i hi).symm)

/-- `gApprox n` agrees with `gplus` below `n`. -/
def gApprox : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, D => gStep (gApprox n) D

/-- The function `G⁺` of the source (§4.3). See `gplus_eq` for the recursion. -/
def gplus (D : Nat) : Nat := gApprox (D + 1) D

theorem gApprox_eq_gplus (D : Nat) : ∀ n, D < n → gApprox n D = gplus D := by
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    show gStep (gApprox k) D = gStep (gApprox D) D
    exact gStep_congr fun i hi => by rw [ih i hi k (by omega), ih i hi D hi]

/-- The recursion of `gplus`. -/
theorem gplus_eq (D : Nat) : gplus D = gStep gplus D :=
  show gStep (gApprox D) D = gStep gplus D from
    gStep_congr fun i hi => gApprox_eq_gplus i D hi

theorem gplus_of_le_two {D : Nat} (h : D ≤ 2) : gplus D = 1 := by
  rw [gplus_eq, gStep, ite_eq_left h]

theorem gplus_le_succ (D : Nat) : gplus D ≤ gplus (D + 1) := by
  by_cases h2 : D + 1 ≤ 2
  · rw [gplus_of_le_two h2, gplus_of_le_two (by omega)]
    exact Nat.le_refl 1
  · rw [gplus_eq (D + 1), gStep, ite_eq_right h2, Nat.add_sub_cancel]
    by_cases hb : D + 1 ≤ bLev (lev (D + 1))
    · rw [ite_eq_left hb]
      exact Nat.le_max_left _ _
    · rw [ite_eq_right hb]
      exact Nat.le_refl _

theorem gplus_mono {x y : Nat} (h : x ≤ y) : gplus x ≤ gplus y := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (gplus_le_succ _)

/-- A function `B` with `gStep B D ≤ B D` for all `D ≤ N` is an upper bound of `gplus` on
`[0, N]`. -/
theorem gplus_le_of_gStep_le {B : Nat → Nat} {N : Nat} (h : ∀ D, D ≤ N → gStep B D ≤ B D)
    (D : Nat) : D ≤ N → gplus D ≤ B D := by
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro hD
    rw [gplus_eq]
    exact Nat.le_trans (gStep_mono fun i hi => ih i hi (by omega)) (h D hD)

/-! ### The square bound -/

/-- `maxUpTo n f` is one of the values `f 0, …, f n`. -/
theorem exists_eq_maxUpTo (n : Nat) (f : Nat → Nat) : ∃ i, i ≤ n ∧ maxUpTo n f = f i := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl 0, rfl⟩
  | succ n ih =>
    obtain ⟨i, hi, h⟩ := ih
    by_cases hle : maxUpTo n f ≤ f (n + 1)
    · refine ⟨n + 1, Nat.le_refl _, ?_⟩
      simp only [maxUpTo]
      omega
    · refine ⟨i, by omega, ?_⟩
      simp only [maxUpTo]
      omega

theorem two_mul_mul_le (x y : Nat) : 2 * (x * y) ≤ x * x + y * y := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    grind

private theorem add_mul_self_le (x y : Nat) : (x + y) * (x + y) ≤ 2 * (x * x + y * y) := by
  have h := two_mul_mul_le x y
  grind

private theorem add_add_mul_self_le (x y z : Nat) :
    (x + (y + z)) * (x + (y + z)) ≤ 3 * (x * x + y * y + z * z) := by
  have h1 := two_mul_mul_le x y
  have h2 := two_mul_mul_le x z
  have h3 := two_mul_mul_le y z
  grind

private theorem max_mul_self_le {a b c : Nat} (ha : a * a ≤ c) (hb : b * b ≤ c) :
    max a b * max a b ≤ c := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.max_eq_right h]
    exact hb
  · rw [Nat.max_eq_left h]
    exact ha

theorem pairMax_mul_self_le {g : Nat → Nat} {s : Nat} (h : ∀ i, i ≤ s → g i * g i ≤ i + 1) :
    pairMax g s * pairMax g s ≤ 2 * (s + 2) := by
  obtain ⟨l, hl, e⟩ := exists_eq_maxUpTo s fun l => g l + g (s - l)
  have e' : pairMax g s = g l + g (s - l) := e
  rw [e']
  have h1 := add_mul_self_le (g l) (g (s - l))
  have h2 := h l hl
  have h3 := h (s - l) (Nat.sub_le s l)
  omega

theorem tripleMax_mul_self_le {g : Nat → Nat} {s : Nat} (b : Nat)
    (h : ∀ i, i ≤ s → g i * g i ≤ i + 1) :
    tripleMax g s b * tripleMax g s b ≤ 3 * (s + 3) := by
  obtain ⟨u, hu, e⟩ := exists_eq_maxUpTo (min b s) fun u => g u + pairMax g (s - u)
  have e' : tripleMax g s b = g u + pairMax g (s - u) := e
  obtain ⟨l, hl, e2⟩ := exists_eq_maxUpTo (s - u) fun l => g l + g (s - u - l)
  have e2' : pairMax g (s - u) = g l + g (s - u - l) := e2
  rw [e', e2']
  have hus : u ≤ s := Nat.le_trans hu (Nat.min_le_right b s)
  have h1 := add_add_mul_self_le (g u) (g l) (g (s - u - l))
  have h2 := h u hus
  have h3 := h l (by omega)
  have h4 := h (s - u - l) (by omega)
  omega

/-- One step of the recursion keeps the bound `g x ^ 2 ≤ x + 1`. -/
theorem gStep_mul_self_le {g : Nat → Nat} {D : Nat} (h : ∀ i, i < D → g i * g i ≤ i + 1) :
    gStep g D * gStep g D ≤ D + 1 := by
  unfold gStep
  by_cases h2 : D ≤ 2
  · rw [ite_eq_left h2]
    omega
  · rw [ite_eq_right h2]
    have h1 : g (D - 1) * g (D - 1) ≤ D + 1 := Nat.le_trans (h (D - 1) (by omega)) (by omega)
    by_cases hb : D ≤ bLev (lev D)
    · rw [ite_eq_left hb]
      have ha := aLev_lev_le D
      have ha3 := three_le_aLev_lev (D := D) (by omega)
      have hba := bLev_add_three_le (three_le_lev (D := D) (by omega))
      refine max_mul_self_le h1 (max_mul_self_le ?_ ?_)
      · have hp := pairMax_mul_self_le (g := g) (s := D - aLev (lev D)) fun i hi =>
          h i (by omega)
        omega
      · by_cases hc : 4 ≤ lev D ∧ D ≤ 2 * bLev (lev D - 1)
        · rw [ite_eq_left hc]
          have h3 := two_mul_add_eleven_le hc.1 ha hc.2
          have ht := tripleMax_mul_self_le (g := g) (s := D - aLev (lev D) + 1)
            (2 * bLev (lev D - 1) - D) fun i hi => h i (by omega)
          omega
        · rw [ite_eq_right hc]
          omega
    · rw [ite_eq_right hb]
      exact h1

theorem gplus_mul_self_le (D : Nat) : gplus D * gplus D ≤ D + 1 := by
  induction D using Nat.strongRecOn with
  | ind D ih =>
    rw [gplus_eq]
    exact gStep_mul_self_le ih

/-- The square bound: `gplus D ≤ √(D + 1)`. Equality holds for `D = 0` and for `D = 3`. -/
theorem gplus_sq_le (D : Nat) : gplus D ^ 2 ≤ D + 1 := by
  rw [Nat.pow_two]
  exact gplus_mul_self_le D

end Erdos64
