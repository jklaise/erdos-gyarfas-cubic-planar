/-
Erdős Problem 64, chord-diagram core: short chords and the covering lemma.
This file does not use Mathlib.
-/
module

public import Erdos64.Core.Rot
public import Erdos64.Core.Select

/-!
# Short chords and the covering lemma

Source: `BLUEPRINT_CORE_2026-11-24.md`, §8.

* `Erdos64.Setting.longEnd_of_not_shortCov`: a position with a chord, in no short arc, is an end
  of a long chord.
* `Erdos64.Setting.short_main`: `3 V + 8 ≤ 3 |Y| + 8 t`, where `Y` is the set of the positions
  in no short arc.

The helpers are in `Erdos64.Short`. The main step is a selection of disjoint linear arcs
(`exists_disjoint_cover`) for a rotation `τ` of the diagram, with the bound of the arcs from the
`Cons.multi` field.
-/

@[expose] public section

namespace Erdos64

namespace Short

/-! ### Arithmetic of `m = 2 ^ j` -/

/-- `m = 2 ^ j` with `j ≥ 3` gives `8 ≤ m`. -/
theorem eight_le {m : Nat} (hm : ∃ j, 3 ≤ j ∧ m = 2 ^ j) : 8 ≤ m := by
  obtain ⟨j, hj, rfl⟩ := hm
  have h1 : 2 ^ 3 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
  have h2 : (2 : Nat) ^ 3 = 8 := by decide
  omega

/-- `m = 2 ^ j` with `j ≥ 3` is even. -/
theorem even_of_pow {m : Nat} (hm : ∃ j, 3 ≤ j ∧ m = 2 ^ j) : m % 2 = 0 := by
  obtain ⟨j, hj, rfl⟩ := hm
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [Nat.pow_succ]
  omega

/-- The zone `[cZone m, m]` is in `U`. -/
theorem inU_of_zone {m n : Nat} (hm : ∃ j, 3 ≤ j ∧ m = 2 ^ j) (h1 : cZone m ≤ n)
    (h2 : n ≤ m) (h3 : 3 ≤ n) : InU n := by
  obtain ⟨j, -, rfl⟩ := hm
  exact inU_of_cZone_le h3 h1 h2

/-- The interval `[m / 3, m / 2]` (for `m = 2 ^ j`) is in `U`. -/
theorem inU_of_pow {m n : Nat} (hm : ∃ j, 3 ≤ j ∧ m = 2 ^ j) (h3 : 3 ≤ n) (h1 : m ≤ 3 * n)
    (h2 : 2 * n ≤ m) : InU n := by
  obtain ⟨j, -, rfl⟩ := hm
  exact inU_of_pow_le_of_le_pow h3 h1 h2

/-- A window of weights: `V - W` with `t ≤ W ≤ 2 t - 2` is in `U`. -/
theorem inU_window {V m t W : Nat} (hm : ∃ j, 3 ≤ j ∧ m = 2 ^ j) (hV : V = m + t)
    (hmt : 3 * t + 1 ≤ m) (h1 : t ≤ W) (h2 : W ≤ 2 * t - 2) : InU (V - W) := by
  have hc3 : 3 * cZone m ≤ 2 * m + 2 := by unfold cZone; omega
  have hc6 : 3 ≤ cZone m := by
    have := eight_le hm
    unfold cZone
    omega
  exact inU_of_zone hm (by omega) (by omega) (by omega)

/-- `InU 3`: the interval `[6, 9]` contains the power `8`. -/
theorem inU_three : InU 3 := by
  unfold InU
  exact ⟨by decide, 3, by decide, by decide⟩

/-- `InU 4`: the interval `[8, 12]` contains the power `8`. -/
theorem inU_four : InU 4 := by
  unfold InU
  exact ⟨by decide, 3, by decide, by decide⟩

/-! ### Long chords -/

/-- The arithmetic of a long chord: if `L` and `s` are the two sides of a chord with `L` the
larger, both out of `U`, then `m + t ≤ 2 c - 4` and `L - s ≤ 2w`. -/
theorem long_pair {m t L s : Nat} (hm : ∃ j, 3 ≤ j ∧ m = 2 ^ j)
    (hsL : s ≤ L) (hsum : L + s = m + t + 2) (hLm : L ≤ m) (hLU : ¬ InU L) (hsU : ¬ InU s)
    (h3s : 3 ≤ s) : m + t ≤ 2 * cZone m - 4 ∧ L - s ≤ twoW m t := by
  have hm8 := eight_le hm
  have hpar := even_of_pow hm
  have hc3 : 3 * cZone m ≤ 2 * m + 2 := by unfold cZone; omega
  have hc6 : 3 ≤ cZone m := by unfold cZone; omega
  have hLc : L < cZone m := by
    refine Nat.lt_of_not_ge fun hle => hLU ?_
    exact inU_of_zone hm hle hLm (by omega)
  have h2s : m + 2 ≤ 2 * s := by
    refine Classical.byContradiction fun hcon =>
      hsU (inU_of_pow hm h3s (by omega) (by omega))
  refine ⟨by omega, ?_⟩
  unfold twoW
  exact Nat.le_min.2 ⟨by omega, by omega⟩

/-- A chord `{p, q}` (with `σ p = q`) of a long length is long: `IsLongLen V m t (q - p)`. -/
theorem isLongLen_of_chord {V m t p q : Nat} {σ : Nat → Nat} (h : Setting V m t σ)
    (hpq : p < q) (hq : q < V) (hσ : σ p = q) (h1 : t + 1 ≤ q - p)
    (h2 : t + 1 ≤ V - (q - p)) : IsLongLen V m t (q - p) := by
  obtain ⟨hA, hB⟩ := h.cons_self.one p q hpq hq hσ
  have hV := h.hV
  have hmt := h.hmt
  have ht := h.ht
  have hm := h.hm
  unfold IsLongLen
  rcases Nat.le_total (q - p + 1) (V - (q - p) + 1) with hle | hle
  · obtain ⟨k1, k2⟩ := long_pair (t := t) hm hle (by omega) (by omega) hB hA (by omega)
    exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨k1, k2⟩ := long_pair (t := t) hm hle (by omega) (by omega) hA hB (by omega)
    exact ⟨by omega, by omega, by omega⟩

/-- The two ends of a chord `p < q` (with `σ p = q`) have the bounds of a long chord if no short
arc covers the end `x` (`x = p` or `x = q`). -/
theorem chord_bounds {V t x p q : Nat} {σ : Nat → Nat} (hpq : p < q) (hq : q < V)
    (hσ : σ p = q) (hx : x = p ∨ x = q) (hs : shortCov V σ t x = false) :
    t + 1 ≤ q - p ∧ t + 1 ≤ V - (q - p) := by
  have hnot : ¬ (p < σ p ∧ ((σ p - p ≤ t ∧ p ≤ x ∧ x ≤ σ p) ∨
      (V - (σ p - p) ≤ t ∧ (x ≤ p ∨ σ p ≤ x)))) := by
    intro hh
    have htrue : shortCov V σ t x = true := by
      unfold shortCov
      rw [List.any_eq_true]
      exact ⟨p, List.mem_range.2 (by omega), decide_eq_true hh⟩
    rw [hs] at htrue
    simp at htrue
  rw [hσ] at hnot
  constructor
  · refine Classical.byContradiction fun hc =>
      hnot ⟨hpq, Or.inl ⟨by omega, by omega, by omega⟩⟩
  · refine Classical.byContradiction fun hc =>
      hnot ⟨hpq, Or.inr ⟨by omega, by omega⟩⟩

/-! ### Linear arcs of a rotation -/

/-- A linear arc of `τ`: a chord `p < τ p` with `τ p - p ≤ t` and `p < V`. -/
def isLin (V t : Nat) (τ : Nat → Nat) (p : Nat) : Bool :=
  decide (p < V ∧ p < τ p ∧ τ p - p ≤ t)

/-- The characterisation of a linear arc. -/
theorem isLin_iff {V t : Nat} {τ : Nat → Nat} {p : Nat} :
    isLin V t τ p = true ↔ p < V ∧ p < τ p ∧ τ p - p ≤ t := by
  unfold isLin
  exact decide_eq_true_iff

/-- The position `x` is covered by a linear arc of `τ`. -/
def linAt (V t : Nat) (τ : Nat → Nat) (x : Nat) : Bool :=
  (List.range V).any fun p => isLin V t τ p && decide (p ≤ x) && decide (x ≤ τ p)

/-- The number of positions covered by a linear arc of `τ`. -/
def linCount (V t : Nat) (τ : Nat → Nat) : Nat :=
  (List.range V).countP (linAt V t τ)

/-- A linear arc `p` with `p ≤ x ≤ τ p` covers `x`. -/
theorem linAt_of {V t : Nat} {τ : Nat → Nat} {x p : Nat} (hp : p < V) (hlt : p < τ p)
    (hd : τ p - p ≤ t) (h1 : p ≤ x) (h2 : x ≤ τ p) : linAt V t τ x = true := by
  have hl : isLin V t τ p = true := isLin_iff.2 ⟨hp, hlt, hd⟩
  unfold linAt
  rw [List.any_eq_true]
  exact ⟨p, List.mem_range.2 hp, by simp [hl, h1, h2]⟩

/-- A rotation with no short arc at position `0` has the same short arcs as its linear arcs. -/
theorem shortCov_iff_linAt {V t x : Nat} {τ : Nat → Nat} (h0 : shortCov V τ t 0 = false) :
    shortCov V τ t x = true ↔ linAt V t τ x = true := by
  have hout : ∀ p, p < V → p < τ p → ¬ (V - (τ p - p) ≤ t) := by
    intro p hp hlt hc
    have h1 : shortCov V τ t 0 = true := by
      unfold shortCov
      rw [List.any_eq_true]
      exact ⟨p, List.mem_range.2 hp,
        decide_eq_true ⟨hlt, Or.inr ⟨hc, Or.inl (Nat.zero_le p)⟩⟩⟩
    rw [h0] at h1
    simp at h1
  constructor
  · intro hs
    unfold shortCov at hs
    rw [List.any_eq_true] at hs
    obtain ⟨p, hpmem, hd⟩ := hs
    rw [List.mem_range] at hpmem
    rw [decide_eq_true_eq] at hd
    obtain ⟨hlt, hor⟩ := hd
    rcases hor with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact linAt_of hpmem hlt h1 h2 h3
    · exact absurd h1 (hout p hpmem hlt)
  · intro hl
    unfold linAt at hl
    rw [List.any_eq_true] at hl
    obtain ⟨p, hpmem, hd⟩ := hl
    rw [List.mem_range] at hpmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨⟨hi, h1⟩, h2⟩ := hd
    have hi' := isLin_iff.1 hi
    unfold shortCov
    rw [List.any_eq_true]
    exact ⟨p, List.mem_range.2 hpmem,
      decide_eq_true ⟨hi'.2.1, Or.inl ⟨hi'.2.2, h1, h2⟩⟩⟩

/-! ### Counting -/

/-- The count of the `¬ p` entries of a list, plus the count of the `p` entries, is its length. -/
theorem countP_not_add {α : Type} (p : α → Bool) (l : List α) :
    l.countP (fun x => !p x) + l.countP p = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    by_cases hpa : p a = true
    · simp [hpa]
      omega
    · simp [hpa]
      omega

/-- The number of `x < n` with `k ≤ x` is `n - k`. -/
theorem countP_ge_range (k n : Nat) :
    (List.range n).countP (fun x => decide (k ≤ x)) = n - k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases hk : k ≤ n
    · simp [hk]
      omega
    · simp [hk]
      omega

/-! ### The selection bound for linear arcs -/

/-- The chord length of a linear arc is at least `4` (the case `1` is `simple`, the cases `2`
and `3` are `InU 3` and `InU 4`). -/
theorem chord_len_ge_four {V m t : Nat} {τ : Nat → Nat} (h : Setting V m t τ) {p q : Nat}
    (hpq : p < q) (hq : q < V) (hσ : τ p = q) : p + 4 ≤ q := by
  have hs : τ p ≠ p + 1 := h.diag.simple p (by omega)
  have hn := (h.cons_self.one p q hpq hq hσ).1
  refine Classical.byContradiction fun hc => ?_
  rcases (by omega : q = p + 1 ∨ q - p + 1 = 3 ∨ q - p + 1 = 4) with e | e | e
  · exact hs (hσ.trans e)
  · rw [e] at hn
    exact hn inU_three
  · rw [e] at hn
    exact hn inU_four

/-- The sum of the weights of pairwise disjoint linear arcs is at most `t - 1`. -/
theorem wsum_le {V m t : Nat} {τ : Nat → Nat} (h : Setting V m t τ) (S : List Nat) :
    (∀ p ∈ S, p < τ p ∧ τ p < V ∧ τ p - p ≤ t) →
      S.Pairwise (fun p p' => τ p < p') → (S.map fun p => τ p - p - 1).sum ≤ t - 1 := by
  induction S with
  | nil => intro _ _; simp
  | cons a S ih =>
    intro hS hP
    have hP' := List.pairwise_cons.1 hP
    have hS' : ∀ p ∈ S, p < τ p ∧ τ p < V ∧ τ p - p ≤ t :=
      fun p hp => hS p (List.mem_cons_of_mem a hp)
    have ih' := ih hS' hP'.2
    have ha := hS a (by simp)
    simp only [List.map_cons, List.sum_cons]
    refine Classical.byContradiction fun hcon => ?_
    have hall : ∀ p ∈ a :: S, p < τ p ∧ τ p < V := by
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact ⟨ha.1, ha.2.1⟩
      · exact ⟨(hS' p hp').1, (hS' p hp').2.1⟩
    have hnI := (h.cons_self).multi (a :: S) hall hP
    apply hnI
    have hW : wsum τ (a :: S) = (τ a - a - 1) + (S.map fun p => τ p - p - 1).sum := by
      simp [wsum]
    rw [hW]
    exact inU_window h.hm h.hV h.hmt (by omega) (by omega)

/-- The covering bound for the linear arcs of a diagram `τ` (the selection lemma with `N = V`,
`q = τ`, and the bound `wsum_le`). -/
theorem cover_bound {V m t : Nat} {τ : Nat → Nat} (h : Setting V m t τ) :
    3 * linCount V t τ ≤ 8 * (t - 1) := by
  obtain ⟨S, hS, hP, hcov⟩ := exists_disjoint_cover V τ (isLin V t τ)
    (fun p hp => by
      have hp' := isLin_iff.1 hp
      have hq := h.diag.lt p hp'.1
      exact ⟨chord_len_ge_four h hp'.2.1 hq rfl, hq⟩)
    (fun p p' hp hp' heq => by
      have hp1 := isLin_iff.1 hp
      have hp2 := isLin_iff.1 hp'
      have e : τ p' = p := by
        rw [← heq]
        exact h.diag.invol p hp1.1
      omega)
  have hw := wsum_le h S (fun p hp => by
      have hp' := isLin_iff.1 (hS p hp)
      exact ⟨hp'.2.1, h.diag.lt p hp'.1, hp'.2.2⟩) hP
  exact Nat.le_trans hcov (Nat.mul_le_mul_left 8 hw)

/-! ### Rotations at position `0` -/

/-- Position `0` rotated by `c < V` is `c`. -/
theorem addMod_zero_left {V c : Nat} (hc : c < V) : addMod V 0 c = c := by
  unfold addMod
  split <;> omega

/-- The image of position `0` under the rotation by `c < V`. -/
theorem rot_zero_apply {V c : Nat} {σ : Nat → Nat} (hc : c < V) :
    rot V σ c 0 = addMod V (σ c) (V - c) := by
  unfold rot
  rw [addMod_zero_left hc]

/-- The rotation at a chord `c < σ c` puts the short side at `[0, σ c - c]`. -/
theorem rot_zero_inner {V c : Nat} {σ : Nat → Nat} (hc : c < V) (hlt : c < σ c) :
    rot V σ c 0 = σ c - c := by
  rw [rot_zero_apply hc]
  unfold addMod
  split <;> omega

/-! ### The maximal short side -/

/-- An argmax of a bounded predicate on `ℕ`, found by induction on the distance to the bound. -/
theorem exists_max_bdd (P : Nat → Prop) (t : Nat) (hbd : ∀ L, P L → L ≤ t) :
    ∀ n a, t - a ≤ n → P a → ∃ ℓ, P ℓ ∧ ∀ L, P L → L ≤ ℓ := by
  intro n
  induction n with
  | zero =>
    intro a ha hPa
    refine ⟨a, hPa, fun L hL => ?_⟩
    have h1 := hbd a hPa
    have h2 := hbd L hL
    omega
  | succ n ih =>
    intro a ha hPa
    by_cases hex : ∃ L, P L ∧ a < L
    · obtain ⟨L, hL, haL⟩ := hex
      have hLt : t - L ≤ n := by
        have := hbd L hL
        omega
      exact ih L hLt hL
    · refine ⟨a, hPa, fun L hL => ?_⟩
      exact Nat.not_lt.1 fun hlt => hex ⟨L, hL, hlt⟩

/-- The contradiction of Case 2 for a rotation `τ` with `τ 0 = ℓ` the largest short side. -/
theorem case2_core {V m t : Nat} {τ : Nat → Nat} (h : Setting V m t τ) (ℓ : Nat)
    (hℓ0 : τ 0 = ℓ) (hℓpos : 0 < ℓ) (hℓt : ℓ ≤ t)
    (hmax : ∀ p, p < V → p < τ p → V - (τ p - p) ≤ t → V - (τ p - p) ≤ ℓ)
    (hall : ∀ x, x < V → shortCov V τ t x = true) : False := by
  have hV := h.hV
  have hmt := h.hmt
  have ht := h.ht
  have hV0 : 0 < V := by omega
  have hcov := cover_bound h
  have hunc : ∀ x, x < V → linAt V t τ x = false → V - t + 1 ≤ x := by
    intro x hxV hfalse
    have hs := hall x hxV
    unfold shortCov at hs
    rw [List.any_eq_true] at hs
    obtain ⟨p, hpmem, hd⟩ := hs
    rw [List.mem_range] at hpmem
    rw [decide_eq_true_eq] at hd
    obtain ⟨hlt, hor⟩ := hd
    rcases hor with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · have := linAt_of hpmem hlt h1 h2 h3
      rw [hfalse] at this
      simp at this
    · have hp_le := hmax p hpmem hlt h1
      have hq := h.diag.lt p hpmem
      rcases Nat.eq_zero_or_pos p with hp0 | hp1
      · subst hp0
        rw [hℓ0] at hp_le h1
        omega
      · rcases h2 with hxp | hxq
        · exfalso
          have := linAt_of (τ := τ) (x := x) hV0 (by rw [hℓ0]; exact hℓpos)
            (by rw [hℓ0]; omega) (Nat.zero_le x) (by rw [hℓ0]; omega)
          rw [hfalse] at this
          simp at this
        · omega
  have hid := countP_not_add (linAt V t τ) (List.range V)
  rw [List.length_range] at hid
  have hbound : (List.range V).countP (fun x => !linAt V t τ x)
      ≤ (List.range V).countP (fun x => decide (V - t + 1 ≤ x)) := by
    apply List.countP_mono_left
    intro x hx hnot
    rw [List.mem_range] at hx
    have hf : linAt V t τ x = false := by simpa using hnot
    exact decide_eq_true (hunc x hx hf)
  rw [countP_ge_range] at hbound
  unfold linCount at hcov
  omega

/-- The rotation argument: if every position is covered by a short arc, a contradiction. -/
theorem case2_false {V m t : Nat} {σ : Nat → Nat} (h : Setting V m t σ)
    (hall : ∀ x, x < V → shortCov V σ t x = true) : False := by
  have hV := h.hV
  have hmt := h.hmt
  have ht := h.ht
  have hV0 : 0 < V := by omega
  have hP : ∃ L, ∃ c, c < V ∧ rot V σ c 0 = L ∧ 0 < L ∧ L ≤ t := by
    have h0 := hall 0 hV0
    unfold shortCov at h0
    rw [List.any_eq_true] at h0
    obtain ⟨p, hpmem, hd⟩ := h0
    rw [List.mem_range] at hpmem
    rw [decide_eq_true_eq] at hd
    obtain ⟨hlt, hor⟩ := hd
    have hsl := h.diag.lt p hpmem
    rcases hor with ⟨hin, -, -⟩ | ⟨hout, -⟩
    · exact ⟨σ p - p, p, hpmem, rot_zero_inner hpmem hlt, by omega, hin⟩
    · refine ⟨V - (σ p - p), σ p, hsl, ?_, by omega, hout⟩
      rw [rot_zero_apply hsl, h.diag.invol p hpmem]
      unfold addMod
      split <;> omega
  obtain ⟨L0, hL0⟩ := hP
  obtain ⟨ℓ, hℓP, hℓmax⟩ := exists_max_bdd
    (fun L => ∃ c, c < V ∧ rot V σ c 0 = L ∧ 0 < L ∧ L ≤ t) t
    (fun L hL => by
      obtain ⟨c, -, -, -, hh⟩ := hL
      exact hh)
    (t - L0) L0 (Nat.le_refl _) hL0
  obtain ⟨c0, hc0V, hc0ℓ, hℓpos, hℓt⟩ := hℓP
  have hτ := h.rot hc0V
  refine case2_core hτ ℓ hc0ℓ hℓpos hℓt ?_ ?_
  · intro p hpV hlt hout
    apply hℓmax
    have hq := hτ.diag.lt p hpV
    refine ⟨addMod V c0 (rot V σ c0 p), addMod_lt hc0V (Nat.le_of_lt hq), ?_, by omega, hout⟩
    rw [← rot_rot hc0V hq h.diag hV0, rot_zero_apply hq, hτ.diag.invol p hpV]
    unfold addMod
    split <;> omega
  · intro x hx
    rw [shortCov_rot hc0V h.diag hx]
    exact hall _ (addMod_lt hx (Nat.le_of_lt hc0V))

end Short

/-- A position with a chord and in no short arc is an end of a long chord (source (2.2)). -/
theorem Setting.longEnd_of_not_shortCov {V m t x : Nat} {σ : Nat → Nat} (h : Setting V m t σ)
    (hx : x < V) (hne : σ x ≠ x) (hs : shortCov V σ t x = false) :
    isLongEnd V σ m t x = true := by
  have hinv : σ (σ x) = x := h.diag.invol x hx
  have hlt : σ x < V := h.diag.lt x hx
  simp only [isLongEnd, decide_eq_true_eq]
  refine ⟨hne, ?_⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt
  · have hb := Short.chord_bounds (p := σ x) (q := x) (σ := σ) hlt' hx hinv (Or.inr rfl) hs
    have e : σ x - x + (x - σ x) = x - σ x := by omega
    rw [e]
    exact Short.isLongLen_of_chord h hlt' hx hinv hb.1 hb.2
  · have hb := Short.chord_bounds (p := x) (q := σ x) (σ := σ) hgt hlt rfl (Or.inl rfl) hs
    have e : σ x - x + (x - σ x) = σ x - x := by omega
    rw [e]
    exact Short.isLongLen_of_chord h hgt hlt rfl hb.1 hb.2

/-- The covering lemma (source Lemma 2.6, with the ratio `3/8`): the positions in no short arc. -/
theorem Setting.short_main {V m t : Nat} {σ : Nat → Nat} (h : Setting V m t σ) :
    3 * V + 8 ≤ 3 * (List.range V).countP (fun x => !shortCov V σ t x) + 8 * t := by
  by_cases hY : ∃ y, y < V ∧ shortCov V σ t y = false
  · obtain ⟨y, hyV, hy⟩ := hY
    have hV0 : 0 < V := by
      have := h.hV
      have := h.hmt
      have := h.ht
      omega
    have h0 : shortCov V (Erdos64.rot V σ y) t 0 = false := by
      rw [shortCov_rot hyV h.diag hV0, Short.addMod_zero_left hyV]
      exact hy
    have hC : (List.range V).countP (shortCov V (Erdos64.rot V σ y) t)
        = Short.linCount V t (Erdos64.rot V σ y) :=
      List.countP_congr fun x _ => Short.shortCov_iff_linAt (x := x) h0
    have hcov := Short.cover_bound (h.rot hyV)
    have hid := Short.countP_not_add (shortCov V (Erdos64.rot V σ y) t) (List.range V)
    rw [List.length_range] at hid
    have hYY : (List.range V).countP (fun x => !shortCov V (Erdos64.rot V σ y) t x)
        = (List.range V).countP (fun x => !shortCov V σ t x) := by
      have e1 : (List.range V).countP (fun x => !shortCov V (Erdos64.rot V σ y) t x)
          = (List.range V).countP (fun i => !shortCov V σ t (addMod V i y)) := by
        apply List.countP_congr
        intro x hx
        rw [List.mem_range] at hx
        rw [shortCov_rot hyV h.diag hx]
      rw [e1]
      exact countP_addMod (fun x => !shortCov V σ t x) hyV
    have ht := h.ht
    omega
  · exfalso
    apply Short.case2_false h
    intro x hx
    cases hc : shortCov V σ t x
    · exact absurd ⟨x, hx, hc⟩ hY
    · rfl

end Erdos64
