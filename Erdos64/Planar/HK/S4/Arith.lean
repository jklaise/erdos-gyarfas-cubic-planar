/-
Erdős Problem 64 for cubic planar graphs: the integer arithmetic of Heckman–Krakovski, Section 4.
Track H4a. Source: Heckman and Krakovski, Electron. J. Combin. 20(2) (2013) #P7 ([HK]); blueprint
`BLUEPRINT_HK_S45_2026-11-29.md`, Section 2.
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

/-!
# The integer arithmetic of [HK] Section 4

Heckman and Krakovski bound the lengths of cycles in a cubic plane graph with a power of two `α`,
a bound `β` (Corollary 4.5), and sumsets of the extension values of clusters (Lemmas 4.1–4.3).
This file proves the arithmetic that Section 5 uses. No graph appears in it.

* `alpha x`: the least power of two greater than `x`, for `x ≠ 0`; it is `2 ^ (Nat.log 2 x + 1)`.
* `beta a₀ l`: `min l.sum ((alpha a₀ - a₀) / 6)`, the bound `β(a₀; a₁, …, aₙ)`, where
  `l = [a₁, …, aₙ]`.
* Lemma 4.2′, the replacement for [HK] Lemma 4.2 (which is false as stated, see
  `lemma42_counterexample`): for every list of at least two of the thirty types `ℑ_F`, the sumset of
  their extension sets is the interval `[0, Σ M]`, see `sumset_types`. The general form, with the
  hypotheses that make it true, is `sum_eq_Icc_of_admissible`.
* Corollary 4.4 (the direction used): if a set `S` contains `[0, L]` and `alpha n - n ≤ L`, then
  `n + d = alpha n` for some `d ∈ S`; see `exists_add_eq_alpha` and
  `exists_mem_sumset_add_eq_alpha`. With witnesses (one value per type, as in the proof of Lemma
  4.3), see `exists_values_alpha`, which uses the decomposition `mem_list_sum_iff`.

The extension sets are the text values of [HK] Lemma 4.1 (items 1–15). Lemma 4.2′ is a statement
about these sets only. That each value is realized by a cycle is the geometric input of Lemma 4.1
(blueprint §2.3) and is not proved in this file.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S4

open scoped Pointwise

/-! ### The power of two `α` -/

/-- `alpha x = 2 ^ (⌊log₂ x⌋ + 1)`, the least power of two greater than `x` when `x ≠ 0`. -/
def alpha (x : ℕ) : ℕ := 2 ^ (Nat.log 2 x + 1)

/-- If `2 ^ k ≤ x < 2 ^ (k + 1)`, then `alpha x = 2 ^ (k + 1)`. -/
theorem alpha_eq_of_sandwich {x k : ℕ} (h₁ : 2 ^ k ≤ x) (h₂ : x < 2 ^ (k + 1)) :
    alpha x = 2 ^ (k + 1) := by
  rw [alpha, Nat.log_eq_of_pow_le_of_lt_pow h₁ h₂]

/-- `x < alpha x` for every `x`. -/
theorem lt_alpha (x : ℕ) : x < alpha x :=
  Nat.lt_pow_succ_log_self (by norm_num) x

/-- `alpha x ≤ 2 x` for `x ≠ 0`. -/
theorem alpha_le_two_mul {x : ℕ} (hx : x ≠ 0) : alpha x ≤ 2 * x := by
  have h := Nat.pow_log_le_self 2 hx
  rw [alpha, pow_succ]
  exact (Nat.mul_le_mul_right 2 h).trans (le_of_eq (Nat.mul_comm x 2))

/-- Minimality: if `x ≠ 0` and `x < 2 ^ k`, then `alpha x ≤ 2 ^ k`. -/
theorem alpha_le_pow_of_lt {x k : ℕ} (hx : x ≠ 0) (hk : x < 2 ^ k) : alpha x ≤ 2 ^ k := by
  have h := Nat.log_lt_of_lt_pow hx hk
  rw [alpha]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `alpha x` is a power of two. -/
theorem alpha_isPowerOfTwo (x : ℕ) : ∃ k, alpha x = 2 ^ k :=
  ⟨_, rfl⟩

/-- For `9 ≤ x ≤ 127`, `3 ≤ ⌊log₂ x⌋ ≤ 6`; equivalently `4 ≤ log₂ x + 1 ≤ 7`. -/
theorem log_bounds {x : ℕ} (h₁ : 9 ≤ x) (h₂ : x ≤ 127) :
    3 ≤ Nat.log 2 x ∧ Nat.log 2 x ≤ 6 := by
  refine ⟨(Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by norm_num; omega), ?_⟩
  have h : Nat.log 2 x < 7 := Nat.log_lt_of_lt_pow (by omega) (by norm_num; omega)
  omega

/-- For `9 ≤ x ≤ 127`, `alpha x` is one of `16, 32, 64, 128`. -/
theorem alpha_mem {x : ℕ} (h₁ : 9 ≤ x) (h₂ : x ≤ 127) :
    alpha x = 16 ∨ alpha x = 32 ∨ alpha x = 64 ∨ alpha x = 128 := by
  obtain ⟨l₁, l₂⟩ := log_bounds h₁ h₂
  rw [alpha]
  generalize Nat.log 2 x = k at l₁ l₂ ⊢
  interval_cases k <;> norm_num

/-! ### The bound `β` -/

/-- `beta a₀ l = min l.sum ((alpha a₀ - a₀) / 6)`: the bound `β(a₀; a₁, …, aₙ)` of [HK] Section 4,
where `l = [a₁, …, aₙ]`. -/
def beta (a₀ : ℕ) (l : List ℕ) : ℕ := min l.sum ((alpha a₀ - a₀) / 6)

/-- `beta a₀ l` is the largest `m` with `m ≤ Σ aᵢ` and `6 m ≤ alpha a₀ - a₀`. -/
theorem isGreatest_beta (a₀ : ℕ) (l : List ℕ) :
    IsGreatest {m : ℕ | m ≤ l.sum ∧ 6 * m ≤ alpha a₀ - a₀} (beta a₀ l) := by
  refine ⟨⟨min_le_left _ _, ?_⟩, fun m hm => ?_⟩
  · unfold beta
    exact le_trans (Nat.mul_le_mul_left 6 (min_le_right _ _)) (Nat.mul_div_le _ _)
  · obtain ⟨h₁, h₂⟩ := hm
    unfold beta
    exact le_min h₁ ((Nat.le_div_iff_mul_le (by norm_num)).2 (by omega))

/-- `beta a₀ l ≤ Σ aᵢ`. -/
theorem beta_le_sum (a₀ : ℕ) (l : List ℕ) : beta a₀ l ≤ l.sum :=
  (isGreatest_beta a₀ l).1.1

/-- `6 · beta a₀ l ≤ alpha a₀ - a₀`. -/
theorem six_mul_beta_le (a₀ : ℕ) (l : List ℕ) : 6 * beta a₀ l ≤ alpha a₀ - a₀ :=
  (isGreatest_beta a₀ l).1.2

/-! ### Admissible extension sets -/

/-- An extension set `Ω ⊆ ℕ` with top `M` is *admissible* when `1 ≤ M`, `0 ∈ Ω`, `M ∈ Ω`,
`Ω ⊆ [0, M]`, and no two consecutive integers of `[0, M]` are both missing from `Ω`. These are the
hypotheses (P1) and (P2) of Lemma 4.2′ (blueprint §2.2). -/
structure Admissible (Ω : Set ℕ) (M : ℕ) : Prop where
  one_le : 1 ≤ M
  zero_mem : 0 ∈ Ω
  top_mem : M ∈ Ω
  subset_Icc : Ω ⊆ Set.Icc 0 M
  gap : ∀ x < M, x ∈ Ω ∨ x + 1 ∈ Ω

/-- Adding an admissible set to an interval `[0, s]` with `s ≥ 1` gives the interval `[0, s + M]`.
This is the induction step of Lemma 4.2′. -/
theorem Admissible.add_Icc {Ω : Set ℕ} {M : ℕ} (h : Admissible Ω M) {s : ℕ} (hs : 1 ≤ s) :
    Set.Icc 0 s + Ω = Set.Icc 0 (s + M) := by
  ext d
  simp only [Set.mem_add, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht₀, hts⟩, x, hx, rfl⟩
    have hx' := h.subset_Icc hx
    simp only [Set.mem_Icc] at hx'
    omega
  · rintro ⟨hd₀, hdM⟩
    by_cases hds : d ≤ s
    · exact ⟨d, ⟨Nat.zero_le _, hds⟩, 0, h.zero_mem, by omega⟩
    · rcases Nat.lt_or_ge (d - s) M with hlt | hge
      · rcases h.gap (d - s) hlt with hmem | hmem
        · exact ⟨s, ⟨Nat.zero_le _, le_rfl⟩, d - s, hmem, by omega⟩
        · exact ⟨s - 1, ⟨Nat.zero_le _, by omega⟩, d - s + 1, hmem, by omega⟩
      · exact ⟨s, ⟨Nat.zero_le _, le_rfl⟩, M, h.top_mem, by omega⟩

/-- Folding admissible sets into an interval `[0, s]`, `s ≥ 1`: the sumset is `[0, s + Σ M]`. -/
theorem Icc_add_list_sum {ι : Type*} {Ω : ι → Set ℕ} {M : ι → ℕ}
    (hadm : ∀ i, Admissible (Ω i) (M i)) (l : List ι) :
    ∀ s : ℕ, 1 ≤ s → Set.Icc 0 s + (l.map Ω).sum = Set.Icc 0 (s + (l.map M).sum) := by
  induction l with
  | nil => intro s _; simp
  | cons X l ih =>
    intro s hs
    simp only [List.map_cons, List.sum_cons]
    rw [← add_assoc (Set.Icc 0 s) (Ω X), (hadm X).add_Icc hs, ih (s + M X) (by omega), add_assoc]

/-- Lemma 4.2′ in general form. If each `Ω i` is admissible with top `M i`, and each pair sums to
the interval `[0, M i + M j]`, then for every list of at least two indices the sumset of the `Ω`s
is the interval `[0, Σ M]`. -/
theorem sum_eq_Icc_of_admissible {ι : Type*} {Ω : ι → Set ℕ} {M : ι → ℕ}
    (hadm : ∀ i, Admissible (Ω i) (M i))
    (hpair : ∀ i j, Ω i + Ω j = Set.Icc 0 (M i + M j)) (Xs : List ι) (h : 2 ≤ Xs.length) :
    (Xs.map Ω).sum = Set.Icc 0 (Xs.map M).sum := by
  match Xs, h with
  | [], h => simp at h
  | [_], h => simp at h
  | X :: Y :: l, _ =>
    have hpos : 1 ≤ M X + M Y := by
      have := (hadm X).one_le
      omega
    simp only [List.map_cons, List.sum_cons]
    rw [← add_assoc (Ω X) (Ω Y), hpair X Y, Icc_add_list_sum hadm l (M X + M Y) hpos, add_assoc]

/-! ### The thirty types of `ℑ_F` -/

/-- The set `[0, M] \ H` of a shape `(M, H)`, where `H` is the list of holes. -/
def shapeSet (r : ℕ × List ℕ) : Set ℕ := {x | x ≤ r.1 ∧ x ∉ r.2}

/-- A shape `(M, H)` gives an admissible set when `1 ≤ M`, `M ∉ H`, `0 ∉ H`, and no hole `x`
has `x + 1` a hole. -/
theorem admissible_shapeSet {r : ℕ × List ℕ} (h₁ : 1 ≤ r.1) (h₂ : r.1 ∉ r.2) (h₃ : 0 ∉ r.2)
    (h₄ : ∀ x ∈ r.2, x + 1 ∉ r.2) : Admissible (shapeSet r) r.1 where
  one_le := h₁
  zero_mem := ⟨Nat.zero_le _, h₃⟩
  top_mem := ⟨le_rfl, h₂⟩
  subset_Icc := fun _ hx => ⟨Nat.zero_le _, hx.1⟩
  gap := by
    intro x hx
    by_cases hxH : x ∈ r.2
    · exact Or.inr ⟨by omega, h₄ x hxH⟩
    · exact Or.inl ⟨by omega, hxH⟩

/-- The twelve distinct shapes `(M, H)` that occur in the table `shape`. -/
def shapes : List (ℕ × List ℕ) :=
  [(1, []), (3, []), (4, []), (4, [2]), (5, [2]), (6, [2]), (6, []), (7, [2, 5]), (8, [5]),
    (9, [2]), (10, []), (14, [])]

/-- The thirty types of `ℑ_F` (blueprint §2.2), with the text values `[0, M] \ H` of [HK] Lemma 4.1.
The comments give the type and the item of Lemma 4.1. The six types left out of `ℑ_F` are `(5)`,
`(6³6)`, `(6³6,5)`, `(6³6)*` and the two types `(6⁶5⁶6)`. Their text sets are not admissible
(for example `{0, 3}` or `{0}`), so Lemma 4.2′ does not apply to them. -/
def shape : Fin 30 → ℕ × List ℕ := ![
  (1, []),      -- 0: (3)                          item 1: {0,1}
  (3, []),      -- 1: (3,5)                        item 3: [0,3]
  (3, []),      -- 2: (3,5,3)                      item 3
  (4, []),      -- 3: (3,5³)                       item 5: [0,4]
  (4, [2]),     -- 4: (3,6)                        item 4: [0,4]\{2}
  (4, [2]),     -- 5: (6,3,6)                      item 4
  (5, [2]),     -- 6: (3,5,6,3)                    item 6: [0,5]\{2}
  (5, [2]),     -- 7: (3,6,5)                      item 6
  (6, [2]),     -- 8: (6,3,6,5)                    item 7: [0,6]\{2}
  (6, []),      -- 9: (3,6,6,3)                    item 8: [0,6]
  (7, [2, 5]),  -- 10: (6,3,6,5,3)                 item 10: [0,7]\{2,5}
  (7, [2, 5]),  -- 11: (3,9,3,5)                   item 10
  (7, [2, 5]),  -- 12: (5,3,9,3,5)                 item 10
  (7, [2, 5]),  -- 13: (9,3,6)                     item 10
  (7, [2, 5]),  -- 14: (3,9,3,6)                   item 10
  (7, [2, 5]),  -- 15: (5,9,3,5³)                  item 10
  (8, [5]),     -- 16: (6,3,6,6,3)                 item 12: [0,8]\{5}
  (8, [5]),     -- 17: (3,6,5,6,3)                 item 12
  (8, [5]),     -- 18: (6³6,5,3)                   item 12
  (8, [5]),     -- 19: (9,3,5,3)                   item 12
  (8, [5]),     -- 20: (3,9,3,5,3)                 item 12
  (8, [5]),     -- 21: (9,3,5³)                    item 12
  (8, [5]),     -- 22: (3,9,3,5³)                  item 12
  (8, [5]),     -- 23: (5,3,9,3,5³)                item 12
  (8, [5]),     -- 24: (9,5³,3)                    item 12
  (9, [2]),     -- 25: (6³6,6,3)                   item 13: [0,9]\{2}
  (9, [2]),     -- 26: (3,9,5³,3)                  item 13
  (9, [2]),     -- 27: (5³,3,9,3,5³)               item 13
  (10, []),     -- 28: (3,6,6,3,6,6,3)             item 14: [0,10]
  (14, [])      -- 29: (5³,3,9,5,9,3,5³)           item 15: [0,14]
]

/-- The extension set of the `i`-th type of `ℑ_F` (text value). -/
def extSet (i : Fin 30) : Set ℕ := shapeSet (shape i)

/-- The top `M` of the `i`-th type of `ℑ_F` (text value; `M = max` of `extSet i`). -/
def extM (i : Fin 30) : ℕ := (shape i).1

/-- Every shape of the table is one of `shapes`. -/
theorem shape_mem : ∀ i : Fin 30, shape i ∈ shapes := by
  decide

/-- The shapes of `shapes` satisfy the hypotheses of `admissible_shapeSet`. -/
theorem shapes_ok : ∀ r ∈ shapes, 1 ≤ r.1 ∧ r.1 ∉ r.2 ∧ 0 ∉ r.2 ∧ ∀ x ∈ r.2, x + 1 ∉ r.2 := by
  decide

/-- The pair condition on `shapes`: every `d ≤ M + M'` is `a + b` with `a` in the first set and
`b` in the second. This finite check (144 ordered pairs of shapes) is the base case of
Lemma 4.2′. -/
theorem shapes_pairs : ∀ r ∈ shapes, ∀ s ∈ shapes, ∀ d ≤ r.1 + s.1,
    ∃ a ≤ d, (a ≤ r.1 ∧ a ∉ r.2) ∧ (d - a ≤ s.1 ∧ d - a ∉ s.2) := by
  decide

/-- The sumset of two shape sets, when every `d ≤ M + M'` is such a sum, is `[0, M + M']`. -/
theorem shapeSet_add_eq {r s : ℕ × List ℕ}
    (h : ∀ d ≤ r.1 + s.1, ∃ a ≤ d, (a ≤ r.1 ∧ a ∉ r.2) ∧ (d - a ≤ s.1 ∧ d - a ∉ s.2)) :
    shapeSet r + shapeSet s = Set.Icc 0 (r.1 + s.1) := by
  ext d
  simp only [Set.mem_add, Set.mem_Icc, shapeSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hx₁, _⟩, y, ⟨hy₁, _⟩, rfl⟩
    exact ⟨Nat.zero_le _, by omega⟩
  · rintro ⟨-, hd⟩
    obtain ⟨a, ha, hx, hy⟩ := h d hd
    exact ⟨a, hx, d - a, hy, by omega⟩

/-- The admissibility of every extension set of `ℑ_F`. -/
theorem admissible_extSet (i : Fin 30) : Admissible (extSet i) (extM i) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := shapes_ok _ (shape_mem i)
  exact admissible_shapeSet h₁ h₂ h₃ h₄

/-- The pair identity for the extension sets of `ℑ_F`: `Ω_i + Ω_j = [0, M_i + M_j]`. -/
theorem pair_extSet (i j : Fin 30) :
    extSet i + extSet j = Set.Icc 0 (extM i + extM j) :=
  shapeSet_add_eq (shapes_pairs (shape i) (shape_mem i) (shape j) (shape_mem j))

/-- An element of a sumset is a sum of one element from each summand: `d ∈ Ss.sum` if and only if
there is a list `w`, with `ωᵢ ∈ Sᵢ` for the `i`-th pair, and `w.sum = d`. -/
theorem mem_list_sum_iff (Ss : List (Set ℕ)) (d : ℕ) :
    d ∈ Ss.sum ↔ ∃ w : List ℕ, List.Forall₂ (fun S ω => ω ∈ S) Ss w ∧ w.sum = d := by
  induction Ss generalizing d with
  | nil =>
    constructor
    · intro h
      rw [List.sum_nil, Set.mem_zero] at h
      exact ⟨[], List.Forall₂.nil, h.symm⟩
    · rintro ⟨w, hw, hsum⟩
      cases hw
      rw [List.sum_nil, Set.mem_zero]
      exact hsum.symm
  | cons S Ss ih =>
    rw [List.sum_cons, Set.mem_add]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨w, hw, hwb⟩ := (ih b).1 hb
      exact ⟨a :: w, List.Forall₂.cons ha hw, by rw [List.sum_cons, hwb]⟩
    · rintro ⟨w, hw, hsum⟩
      cases hw with
      | cons ha hw' =>
        rw [List.sum_cons] at hsum
        exact ⟨_, ha, _, (ih _).2 ⟨_, hw', rfl⟩, hsum⟩

/-! ### Lemma 4.2′ and Corollary 4.4 -/

/-- Lemma 4.2′ (the replacement for [HK] Lemma 4.2; blueprint §2.2). For every list of at least two
types of `ℑ_F`, the sumset of their extension sets is the interval `[0, Σ M]`. Repetitions are
allowed. -/
theorem sumset_types (Xs : List (Fin 30)) (h : 2 ≤ Xs.length) :
    (Xs.map extSet).sum = Set.Icc 0 (Xs.map extM).sum :=
  sum_eq_Icc_of_admissible admissible_extSet pair_extSet Xs h

/-- Corollary 4.4, the direction used ([HK] Section 4; blueprint §2.5). If a set `S` contains
`[0, L]` and `alpha n - n ≤ L`, then `n + d = alpha n` for some `d ∈ S`. -/
theorem exists_add_eq_alpha {S : Set ℕ} {L n : ℕ} (hS : Set.Icc 0 L ⊆ S)
    (hL : alpha n - n ≤ L) : ∃ d ∈ S, n + d = alpha n :=
  ⟨alpha n - n, hS ⟨Nat.zero_le _, hL⟩, by have := lt_alpha n; omega⟩

/-- Corollary 4.4 for the sumset of a list of at least two types of `ℑ_F`: if `α n - n` is at most
the sum of the `M`s, then some sum of extension values is `α n - n`. -/
theorem exists_mem_sumset_add_eq_alpha (Xs : List (Fin 30)) (h : 2 ≤ Xs.length) {n : ℕ}
    (hL : alpha n - n ≤ (Xs.map extM).sum) :
    ∃ d ∈ (Xs.map extSet).sum, n + d = alpha n :=
  exists_add_eq_alpha (by rw [sumset_types Xs h]) hL

/-- Corollary 4.4 with witnesses, the form used when a cycle is built from the clusters. For a
list `Xs` of at least two types of `ℑ_F` with `alpha n - n ≤ Σ M`, there are values `ωᵢ` in the
extension set of the `i`-th type with `Σ ωᵢ = alpha n - n`. -/
theorem exists_values_alpha (Xs : List (Fin 30)) (h : 2 ≤ Xs.length) {n : ℕ}
    (hL : alpha n - n ≤ (Xs.map extM).sum) :
    ∃ w : List ℕ, List.Forall₂ (fun X ω => ω ∈ extSet X) Xs w ∧ w.sum = alpha n - n := by
  obtain ⟨d, hd, hnd⟩ := exists_mem_sumset_add_eq_alpha Xs h hL
  obtain ⟨w, hw, hwd⟩ := (mem_list_sum_iff _ d).1 hd
  exact ⟨w, List.forall₂_map_left_iff.1 hw, by omega⟩

/-- The counterexample to [HK] Lemma 4.2 as printed (blueprint E1). With `y₁ = 6` and `b₁ = 2`, the
set is `Y₁ = [0, 6] \ {2, 5} = {0, 1, 3, 4, 6}` and `r = 12`; the integer `11 ≤ r` is not a sum of
two elements of `Y₁`. -/
theorem lemma42_counterexample :
    ¬ ∃ a ∈ ({0, 1, 3, 4, 6} : Finset ℕ), ∃ b ∈ ({0, 1, 3, 4, 6} : Finset ℕ), a + b = 11 := by
  decide

/-- The hypothesis (P2) cannot be dropped from `sum_eq_Icc_of_admissible`: the text set `{0, 3}` of
type `(5)` misses `1` and `2`, and `{0, 3} + {0, 3} = {0, 3, 6}` is not `[0, 6]`. -/
example : ¬ (({0, 3} : Set ℕ) + {0, 3} = Set.Icc 0 6) := by
  intro h
  have h1 : (1 : ℕ) ∈ Set.Icc 0 6 := by norm_num
  rw [← h, Set.mem_add] at h1
  obtain ⟨x, hx, y, hy, hxy⟩ := h1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  omega

end Erdos64.Planar.HK.S4
