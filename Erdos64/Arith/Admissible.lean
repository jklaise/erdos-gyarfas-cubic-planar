/-
Erdős Problem 64, arithmetic part: admissible sets (source: Lemmas 4.2 and 4.3).
This file does not use Mathlib.
-/
module

public import Erdos64.Arith.Gplus

/-!
# Admissible sets

Source: `CORE_2026-11-12.md`, §4.2 (the 3-block lemma) and §4.3 (Lemma 4.3).

A set of integers is *admissible* if each difference of two different elements is in `S*`. This
file uses an increasing sequence `z 0 < z 1 < … < z (n - 1)` of natural numbers for a set with `n`
elements.

## Main definitions

* `Erdos64.IsAdm z n`: the numbers `z 0, …, z (n - 1)` increase, and each difference is in `S*`.

## Main results

* `Erdos64.IsAdm.succ_le_gplus`: an admissible set with `n + 1` elements has
  `n + 1 ≤ gplus (z n - z 0)`. This is Lemma 4.3 of the source (`g ≤ G⁺`).
* `Erdos64.IsAdm.succ_mul_self_le`: `(n + 1) ^ 2 ≤ z n - z 0 + 1`. An admissible set with span `D`
  has at most `√(D + 1)` elements.

## Implementation notes

Let `D = z n - z 0` be in the level `J_K`, and let `A = a_K`. The three blocks of the source are
ranges of indices: `L = [0, p)` (the `i` with `z i + A ≤ z n`), `R = [q, n]` (the `i` with
`z 0 + A ≤ z i`) and `M = [p, q)`.
-/

@[expose] public section

namespace Erdos64

/-- `IsAdm z n`: `z 0 < z 1 < … < z (n - 1)`, and each difference `z j - z i` with `i < j < n` is
in `S*`. -/
def IsAdm (z : Nat → Nat) (n : Nat) : Prop :=
  ∀ i j, i < j → j < n → z i < z j ∧ InS (z j - z i)

/-- The first index at which a property fails. -/
theorem exists_first_not (P : Nat → Prop) (n : Nat) (hn : ¬ P n) :
    ∃ p, p ≤ n ∧ ¬ P p ∧ ∀ i, i < p → P i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∀ i, i < n → P i
    · exact ⟨n, Nat.le_refl n, hn, h⟩
    · obtain ⟨i, hi⟩ := Classical.not_forall.1 h
      obtain ⟨hin, hPi⟩ := Classical.not_imp.1 hi
      obtain ⟨p, hp, h1, h2⟩ := ih i hin hPi
      exact ⟨p, by omega, h1, h2⟩

/-! ### The terms of the recursion -/

theorem add_le_pairMax {g : Nat → Nat} (hg : ∀ x y, x ≤ y → g x ≤ g y) {l r s : Nat}
    (h : l + r ≤ s) : g l + g r ≤ pairMax g s :=
  Nat.le_trans (Nat.add_le_add_left (hg r (s - l) (by omega)) (g l))
    (le_maxUpTo (fun l => g l + g (s - l)) (show l ≤ s by omega))

theorem add_add_le_tripleMax {g : Nat → Nat} (hg : ∀ x y, x ≤ y → g x ≤ g y) {l u r s b : Nat}
    (h : l + u + r ≤ s) (hu : u ≤ b) : g l + g u + g r ≤ tripleMax g s b := by
  have h1 : g u + pairMax g (s - u) ≤ tripleMax g s b :=
    le_maxUpTo (fun u => g u + pairMax g (s - u)) (show u ≤ min b s by omega)
  have h2 := add_le_pairMax hg (show l + r ≤ s - u by omega)
  omega

theorem pairMax_le_gStep (g : Nat → Nat) {D : Nat} (h3 : 3 ≤ D) (hb : D ≤ bLev (lev D)) :
    pairMax g (D - aLev (lev D)) ≤ gStep g D := by
  unfold gStep
  rw [ite_eq_right (show ¬ D ≤ 2 by omega), ite_eq_left hb]
  omega

theorem tripleMax_le_gStep (g : Nat → Nat) {D : Nat} (h3 : 3 ≤ D) (hb : D ≤ bLev (lev D))
    (h4 : 4 ≤ lev D) (h2 : D ≤ 2 * bLev (lev D - 1)) :
    tripleMax g (D - aLev (lev D) + 1) (2 * bLev (lev D - 1) - D) ≤ gStep g D := by
  unfold gStep
  rw [ite_eq_right (show ¬ D ≤ 2 by omega), ite_eq_left hb, ite_eq_left ⟨h4, h2⟩]
  omega

/-! ### Levels in an admissible set -/

/-- The middle block: if `x + y = D`, all three numbers are in `S*`, and `x`, `y` are less than
`a_K` for the level `K` of `D`, then `x` and `y` have the level `K - 1`. -/
theorem lev_succ_eq_of_lt {x y D : Nat} (hx : InS x) (hy : InS y) (hD : InS D) (e : x + y = D)
    (h1 : x < aLev (lev D)) (h2 : y < aLev (lev D)) : lev x + 1 = lev D ∧ lev y + 1 = lev D := by
  subst e
  have hx' := lev_lt_of_lt_aLev h1
  have hy' := lev_lt_of_lt_aLev h2
  rcases Nat.lt_trichotomy (lev x) (lev y) with h | h | h
  · have := lev_add_of_lt hx hy h
    omega
  · have := lev_add_of_eq hx hy hD h
    omega
  · have := lev_add_of_lt hy hx h
    rw [Nat.add_comm] at this
    omega

/-- The distance between two blocks: if `d + y = e`, `d` and `y` are in `S*`, `y` has the level
`K - 1` and `e` is in the level `J_K`, then `d ≥ a_(K-1)`. -/
theorem aLev_pred_le_of_add {d y e K : Nat} (hd : InS d) (hy : InS y) (he : d + y = e)
    (hK : lev y + 1 = K) (h1 : aLev K ≤ e) (h2 : e ≤ bLev K) : aLev (K - 1) ≤ d := by
  subst he
  have hy3 := ((inS_iff_lev y).1 hy).1
  have hl := lev_eq_of_inS (show 3 ≤ K by omega) h1 h2
  have hdy : lev y ≤ lev d := by
    refine Nat.le_of_not_gt fun h => ?_
    have := lev_add_of_lt hd hy h
    omega
  have := aLev_mono (show K - 1 ≤ lev d by omega)
  have := aLev_lev_le d
  omega

/-! ### Lemma 4.3 -/

theorem IsAdm.mono {z : Nat → Nat} {n n' : Nat} (h : IsAdm z n) (hn : n' ≤ n) : IsAdm z n' :=
  fun i j hij hj => h i j hij (by omega)

theorem IsAdm.shift {z : Nat → Nat} {n : Nat} (h : IsAdm z n) (k : Nat) :
    IsAdm (fun i => z (i + k)) (n - k) :=
  fun i j hij hj => h (i + k) (j + k) (by omega) (by omega)

theorem IsAdm.le {z : Nat → Nat} {n : Nat} (h : IsAdm z n) {i j : Nat} (hij : i ≤ j)
    (hj : j < n) : z i ≤ z j := by
  by_cases e : i = j
  · rw [e]
    exact Nat.le_refl _
  · exact Nat.le_of_lt (h i j (by omega) hj).1

/-- Lemma 4.3 of the source: an admissible set with `n + 1` elements and span `D = z n - z 0` has
`n + 1 ≤ gplus D`. -/
theorem IsAdm.succ_le_gplus : ∀ (n : Nat) (z : Nat → Nat), IsAdm z (n + 1) →
    n + 1 ≤ gplus (z n - z 0) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z h
    by_cases hn : n = 0
    · subst hn
      rw [gplus_of_le_two (by omega)]
      exact Nat.le_refl 1
    · obtain ⟨h0n, hS⟩ := h 0 n (by omega) (by omega)
      obtain ⟨hK3, hDb⟩ := (inS_iff_lev _).1 hS
      have hA := aLev_lev_le (z n - z 0)
      have hA3 : aLev 3 ≤ aLev (lev (z n - z 0)) := aLev_mono hK3
      have hA3' : aLev 3 = 3 := by decide
      have h2A := bLev_lt_two_mul_aLev hK3
      have hD3 : 3 ≤ z n - z 0 := by omega
      -- the index `p`: the block `L` is `[0, p)`
      obtain ⟨p, hpn, hp1, hp2⟩ :=
        exists_first_not (fun i => z i + aLev (lev (z n - z 0)) ≤ z n) n (by omega)
      have hp1' : ¬ z p + aLev (lev (z n - z 0)) ≤ z n := hp1
      have hp2' : ∀ i, i < p → z i + aLev (lev (z n - z 0)) ≤ z n := hp2
      have hp0 : 1 ≤ p := by
        refine Nat.lt_of_not_ge fun h0 => ?_
        have e : p = 0 := by omega
        rw [e] at hp1'
        omega
      -- the index `q`: the block `R` is `[q, n]`
      obtain ⟨q, hqn, hq1, hq2⟩ :=
        exists_first_not (fun i => z i < z 0 + aLev (lev (z n - z 0))) n (by omega)
      have hq1' : ¬ z q < z 0 + aLev (lev (z n - z 0)) := hq1
      have hq2' : ∀ i, i < q → z i < z 0 + aLev (lev (z n - z 0)) := hq2
      have hq0 : 1 ≤ q := by
        refine Nat.lt_of_not_ge fun h0 => ?_
        have e : q = 0 := by omega
        rw [e] at hq1'
        omega
      have hpq : p ≤ q := by
        refine Nat.le_of_not_gt fun hlt => ?_
        have := hp2' q hlt
        omega
      -- the induction hypothesis for the blocks `L` and `R`
      have hL : p - 1 + 1 ≤ gplus (z (p - 1) - z 0) :=
        ih (p - 1) (by omega) z (h.mono (by omega))
      have hR : n - q + 1 ≤ gplus (z (n - q + q) - z (0 + q)) :=
        ih (n - q) (by omega) (fun i => z (i + q)) ((h.shift q).mono (by omega))
      rw [Nat.sub_add_cancel hqn, Nat.zero_add] at hR
      have hz0p := h.le (Nat.zero_le (p - 1)) (show p - 1 < n + 1 by omega)
      have hzqn := h.le hqn (show n < n + 1 by omega)
      have hLn := hp2' (p - 1) (by omega)
      obtain ⟨hpp, hSp⟩ := h (p - 1) p (by omega) (by omega)
      rw [gplus_eq (z n - z 0)]
      by_cases hpq' : p = q
      · -- no middle block
        subst hpq'
        have hd : aLev (lev (z n - z 0)) ≤ z p - z (p - 1) :=
          aLev_le_of_bLev_lt hSp (by
            have := bLev_pred_add_bLev_lt_two_mul hK3
            omega)
        have h1 := add_le_pairMax (g := gplus) (fun _ _ hxy => gplus_mono hxy)
          (show (z (p - 1) - z 0) + (z n - z p) ≤ z n - z 0 - aLev (lev (z n - z 0)) by omega)
        have h2 := pairMax_le_gStep gplus hD3 hDb
        omega
      · -- a middle block `[p, q)`
        have hmid : ∀ i, p ≤ i → i < q →
            (lev (z i - z 0) + 1 = lev (z n - z 0) ∧ lev (z n - z i) + 1 = lev (z n - z 0)) ∧
            InS (z i - z 0) ∧ InS (z n - z i) ∧ z 0 < z i ∧ z i < z n := by
          intro i hpi hiq
          obtain ⟨hlt1, hS1⟩ := h 0 i (by omega) (by omega)
          obtain ⟨hlt2, hS2⟩ := h i n (by omega) (by omega)
          have hpi' := h.le hpi (show i < n + 1 by omega)
          have hxi := hq2' i hiq
          exact ⟨lev_succ_eq_of_lt hS1 hS2 hS (by omega) (by omega) (by omega), hS1, hS2, hlt1,
            hlt2⟩
        obtain ⟨⟨hxp, hyp⟩, hSxp, hSyp, hp_lt1, hp_lt2⟩ := hmid p (Nat.le_refl p) (by omega)
        obtain ⟨⟨hxq, hyq⟩, hSxq, hSyq, hq_lt1, hq_lt2⟩ := hmid (q - 1) (by omega) (by omega)
        have hxpb := ((inS_iff_lev _).1 hSxp).2
        have hypb := ((inS_iff_lev _).1 hSyp).2
        have hxqb := ((inS_iff_lev _).1 hSxq).2
        have hxp3 := ((inS_iff_lev _).1 hSxp).1
        have e1 : lev (z p - z 0) = lev (z n - z 0) - 1 := by omega
        have e2 : lev (z n - z p) = lev (z n - z 0) - 1 := by omega
        have e3 : lev (z (q - 1) - z 0) = lev (z n - z 0) - 1 := by omega
        rw [e1] at hxpb
        rw [e2] at hypb
        rw [e3] at hxqb
        have hzpq := h.le (show p ≤ q - 1 by omega) (show q - 1 < n + 1 by omega)
        obtain ⟨hqq, hSq⟩ := h (q - 1) q (by omega) (by omega)
        -- the distances between the blocks
        have hg1 : aLev (lev (z n - z 0) - 1) ≤ z p - z (p - 1) :=
          aLev_pred_le_of_add hSp hSyp (show z p - z (p - 1) + (z n - z p) = z n - z (p - 1) by
            omega) hyp (by omega) (by omega)
        have hg2 : aLev (lev (z n - z 0) - 1) ≤ z q - z (q - 1) :=
          aLev_pred_le_of_add hSq hSxq (show z q - z (q - 1) + (z (q - 1) - z 0) = z q - z 0 by
            omega) hxq (by omega) (by omega)
        have hsucc := aLev_succ (show 1 ≤ lev (z n - z 0) - 1 by omega)
        rw [show lev (z n - z 0) - 1 + 1 = lev (z n - z 0) by omega] at hsucc
        -- the induction hypothesis for the block `M`
        have hM : q - p - 1 + 1 ≤ gplus (z (q - p - 1 + p) - z (0 + p)) :=
          ih (q - p - 1) (by omega) (fun i => z (i + p)) ((h.shift p).mono (by omega))
        rw [show q - p - 1 + p = q - 1 by omega, Nat.zero_add] at hM
        have h1 := add_add_le_tripleMax (g := gplus) (fun _ _ hxy => gplus_mono hxy)
          (show (z (p - 1) - z 0) + (z (q - 1) - z p) + (z n - z q) ≤
            z n - z 0 - aLev (lev (z n - z 0)) + 1 by omega)
          (show z (q - 1) - z p ≤ 2 * bLev (lev (z n - z 0) - 1) - (z n - z 0) by omega)
        have h2 := tripleMax_le_gStep gplus hD3 hDb (by omega) (by omega)
        omega

/-- An admissible set with `n + 1` elements and span at most `D` has at most `gplus D`
elements. -/
theorem IsAdm.succ_le_gplus_of_le {z : Nat → Nat} {n D : Nat} (h : IsAdm z (n + 1))
    (hD : z n - z 0 ≤ D) : n + 1 ≤ gplus D :=
  Nat.le_trans (IsAdm.succ_le_gplus n z h) (gplus_mono hD)

/-- An admissible set with `n + 1` elements has `(n + 1) ^ 2 ≤ z n - z 0 + 1`. -/
theorem IsAdm.succ_mul_self_le {z : Nat → Nat} {n : Nat} (h : IsAdm z (n + 1)) :
    (n + 1) * (n + 1) ≤ z n - z 0 + 1 :=
  Nat.le_trans (Nat.mul_self_le_mul_self (IsAdm.succ_le_gplus n z h)) (gplus_mul_self_le _)

end Erdos64
