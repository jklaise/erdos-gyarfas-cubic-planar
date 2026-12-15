/-
Erdős Problem 64, chord-diagram core: disjoint arcs that cover with the ratio 3/8.
This file does not use Mathlib.
-/
module

@[expose] public section

namespace Erdos64

namespace Select

/-- Bounded argmax: if some `p < n` satisfies `P`, then some such `p` maximises `f`
among all `p' < n` that satisfy `P`. -/
theorem argmax : ∀ (n : Nat) (P : Nat → Prop) (f : Nat → Nat), (∃ p, p < n ∧ P p) →
    ∃ p, p < n ∧ P p ∧ ∀ p', p' < n → P p' → f p' ≤ f p
  | 0, _, _, ⟨p, hp, _⟩ => absurd hp (Nat.not_lt_zero p)
  | n + 1, P, f, h => by
    by_cases hprev : ∃ p, p < n ∧ P p
    · obtain ⟨p0, hp0n, hp0P, hmax⟩ := argmax n P f hprev
      by_cases hn : P n
      · by_cases hlt : f p0 < f n
        · refine ⟨n, by omega, hn, fun p' hp' hP' => ?_⟩
          rcases Nat.lt_or_ge p' n with h1 | h1
          · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hmax p' h1 hP') hlt)
          · have e1 : p' = n := by omega
            exact Nat.le_of_eq (congrArg f e1)
        · refine ⟨p0, by omega, hp0P, fun p' hp' hP' => ?_⟩
          rcases Nat.lt_or_ge p' n with h1 | h1
          · exact hmax p' h1 hP'
          · have e1 : p' = n := by omega
            rw [e1]
            omega
      · refine ⟨p0, by omega, hp0P, fun p' hp' hP' => ?_⟩
        rcases Nat.lt_or_ge p' n with h1 | h1
        · exact hmax p' h1 hP'
        · have e1 : p' = n := by omega
          rw [e1] at hP'
          exact absurd hP' hn
    · obtain ⟨p, hp, hPp⟩ := h
      have e1 : p = n := by
        rcases Nat.lt_or_ge p n with h1 | h1
        · exact (hprev ⟨p, h1, hPp⟩).elim
        · omega
      refine ⟨p, hp, hPp, fun p' hp' hP' => ?_⟩
      rcases Nat.lt_or_ge p' n with h1 | h1
      · exact (hprev ⟨p', h1, hP'⟩).elim
      · have e2 : p' = p := by omega
        exact Nat.le_of_eq (congrArg f e2)

/-- The number of `x` with `P x` among `0 .. n-1`, for a Boolean predicate `P` on positions. -/
theorem countP_or_le (p r : Nat → Bool) : ∀ l : List Nat,
    l.countP (fun x => p x || r x) ≤ l.countP p + l.countP r
  | [] => by simp
  | a :: l => by
    have ih := countP_or_le p r l
    rw [List.countP_cons, List.countP_cons, List.countP_cons]
    cases hp : p a <;> cases hr : r a <;> simp [*] <;> omega

/-- The count of an interval `[a, e]` among `0 .. n-1` is at most `min n (e+1) - a`. -/
theorem countP_interval (a e : Nat) : ∀ n : Nat,
    (List.range n).countP (fun x => decide (a ≤ x ∧ x ≤ e)) ≤ min n (e + 1) - a
  | 0 => by simp
  | n + 1 => by
    have ih := countP_interval a e n
    rw [List.range_succ, List.countP_append, List.countP_singleton]
    split
    · rename_i hc
      have hc' : a ≤ n ∧ n ≤ e := by simpa using hc
      omega
    · omega

/-- The set of positions covered by an arc whose left end is at least `lo`. -/
def covB (N : Nat) (q : Nat → Nat) (isArc : Nat → Bool) (lo x : Nat) : Bool :=
  (List.range N).any fun p => isArc p && decide (lo ≤ p) && decide (p ≤ x) && decide (x ≤ q p)

theorem covB_iff (N : Nat) (q : Nat → Nat) (isArc : Nat → Bool)
    (h4 : ∀ p, isArc p = true → p + 4 ≤ q p ∧ q p < N) (lo x : Nat) :
    covB N q isArc lo x = true ↔
      ∃ p, isArc p = true ∧ lo ≤ p ∧ p ≤ x ∧ x ≤ q p := by
  unfold covB
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨p, _, ⟨⟨⟨ha, hl⟩, hpx⟩, hxq⟩⟩
    exact ⟨p, ha, hl, hpx, hxq⟩
  · rintro ⟨p, ha, hl, hpx, hxq⟩
    have := h4 p ha
    exact ⟨p, by omega, ⟨⟨⟨ha, hl⟩, hpx⟩, hxq⟩⟩

/-- Covering positions from a bound `e` on: the part `[lo, e]` plus the part from `e+1`. -/
theorem covcount (N : Nat) (q : Nat → Nat) (isArc : Nat → Bool)
    (h4 : ∀ p, isArc p = true → p + 4 ≤ q p ∧ q p < N)
    (lo e : Nat) (hcl : ∀ a, isArc a = true → lo ≤ a → a ≤ e → q a ≤ e) :
    (List.range N).countP (covB N q isArc lo) ≤
      (e + 1 - lo) + (List.range N).countP (covB N q isArc (e + 1)) := by
  have h1 : (List.range N).countP (covB N q isArc lo) ≤
      (List.range N).countP
        (fun x => decide (lo ≤ x ∧ x ≤ e) || covB N q isArc (e + 1) x) := by
    apply List.countP_mono_left
    intro x _ hx
    rw [covB_iff N q isArc h4] at hx
    obtain ⟨p, hp, hlp, hpx, hxq⟩ := hx
    by_cases hxe : x ≤ e
    · simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inl ⟨by omega, hxe⟩
    · simp only [Bool.or_eq_true, decide_eq_true_eq]
      refine Or.inr ?_
      rw [covB_iff N q isArc h4]
      refine ⟨p, hp, ?_, hpx, hxq⟩
      by_cases hpe : e + 1 ≤ p
      · exact hpe
      · have := hcl p hp hlp (by omega)
        omega
  have h2 : (List.range N).countP
      (fun x => decide (lo ≤ x ∧ x ≤ e) || covB N q isArc (e + 1) x)
      ≤ (List.range N).countP (fun x => decide (lo ≤ x ∧ x ≤ e)) +
        (List.range N).countP (covB N q isArc (e + 1)) :=
    countP_or_le _ _ _
  have h3 := countP_interval lo e N
  omega

/-- Chain lemma: the component that starts at `cur`. Output: an end `e` and two lists `S1`
(starting with `cur`) and `S2`, each pairwise disjoint, lying in `[lo, e]`, with the count bound. -/
theorem chain (N : Nat) (q : Nat → Nat) (isArc : Nat → Bool)
    (h4 : ∀ p, isArc p = true → p + 4 ≤ q p ∧ q p < N)
    (hne : ∀ p p', isArc p = true → isArc p' = true → q p ≠ p') :
    ∀ k lo cur b, N - q cur ≤ k → isArc cur = true → lo ≤ cur →
      (∀ a, isArc a = true → lo ≤ a → a < b → q a ≤ q cur) →
      ∃ e : Nat, ∃ S1 S2 : List Nat, q cur ≤ e ∧ e < N ∧
        (∀ a, isArc a = true → lo ≤ a → a ≤ e → q a ≤ e) ∧
        (∃ S1' : List Nat, S1 = cur :: S1' ∧ ∀ p ∈ S1', q cur < p) ∧
        (∀ p ∈ S1, isArc p = true ∧ lo ≤ p ∧ q p ≤ e) ∧
        (∀ p ∈ S2, isArc p = true ∧ lo ≤ p ∧ b ≤ p ∧ q p ≤ e) ∧
        S1.Pairwise (fun p p' => q p < p') ∧ S2.Pairwise (fun p p' => q p < p') ∧
        e + 1 ≤ cur + (S1.map (fun p => q p - p - 1)).sum +
          (S2.map (fun p => q p - p - 1)).sum + 2 := by
  intro k
  induction k with
  | zero =>
    intro lo cur b hf hcur _ _
    have := h4 cur hcur
    omega
  | succ k ih =>
    intro lo cur b hf hcur hlo hinv
    have hc := h4 cur hcur
    by_cases hex : ∃ a, a < N ∧ (isArc a = true ∧ lo ≤ a ∧ a ≤ q cur ∧ q cur < q a)
    · obtain ⟨nxt, hnN, ⟨hn1, hn2, hn3, hn4⟩, hmax⟩ :=
        argmax N (fun a => isArc a = true ∧ lo ≤ a ∧ a ≤ q cur ∧ q cur < q a) q hex
      have hnc := hne cur nxt hcur hn1
      have hlt : nxt < q cur := by omega
      have hb : b ≤ nxt := by
        by_cases hcon : b ≤ nxt
        · exact hcon
        · have := hinv nxt hn1 hn2 (by omega)
          omega
      have hn' := h4 nxt hn1
      have hinv' : ∀ a, isArc a = true → lo ≤ a → a < q cur + 1 → q a ≤ q nxt := by
        intro a ha hla hab
        by_cases hqa : q cur < q a
        · exact hmax a (by omega) ⟨ha, hla, by omega, hqa⟩
        · omega
      obtain ⟨e, T1, T2, he1, he2, hcl, ⟨T1', hT1, hT1'⟩, hm1, hm2, hpw1, hpw2, hcnt⟩ :=
        ih lo nxt (q cur + 1) (by omega) hn1 hn2 hinv'
      refine ⟨e, cur :: T2, T1, by omega, he2, hcl, ⟨T2, rfl, fun p hp => ?_⟩, ?_, ?_, ?_,
        ?_, ?_⟩
      · have := (hm2 p hp).2.2.1
        omega
      · intro p hp
        rcases List.mem_cons.1 hp with h | h
        · rw [h]
          exact ⟨hcur, hlo, by omega⟩
        · have := hm2 p h
          exact ⟨this.1, this.2.1, this.2.2.2⟩
      · intro p hp
        have hm := hm1 p hp
        refine ⟨hm.1, hm.2.1, ?_, hm.2.2⟩
        rw [hT1] at hp
        rcases List.mem_cons.1 hp with h | h
        · rw [h]
          exact hb
        · have := hT1' p h
          omega
      · refine List.pairwise_cons.2 ⟨fun a' ha' => ?_, hpw2⟩
        show q cur < a'
        have := (hm2 a' ha').2.2.1
        omega
      · exact hpw1
      · simp only [List.map_cons, List.sum_cons]
        omega
    · have hcl : ∀ a, isArc a = true → lo ≤ a → a ≤ q cur → q a ≤ q cur := by
        intro a ha hla hae
        by_cases hcon : q a ≤ q cur
        · exact hcon
        · have := h4 a ha
          exact (hex ⟨a, by omega, ha, hla, hae, by omega⟩).elim
      refine ⟨q cur, [cur], [], Nat.le_refl _, hc.2, hcl,
        ⟨[], rfl, fun p hp => by simp at hp⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rw [List.mem_singleton.1 hp]
        exact ⟨hcur, hlo, Nat.le_refl _⟩
      · intro p hp
        simp at hp
      · simp
      · simp
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega

/-- Outer induction: the covered positions with left end at least `lo`. -/
theorem outer (N : Nat) (q : Nat → Nat) (isArc : Nat → Bool)
    (h4 : ∀ p, isArc p = true → p + 4 ≤ q p ∧ q p < N)
    (hne : ∀ p p', isArc p = true → isArc p' = true → q p ≠ p') :
    ∀ k lo, N - lo ≤ k → ∃ S : List Nat, (∀ p ∈ S, isArc p = true ∧ lo ≤ p) ∧
      S.Pairwise (fun p p' => q p < p') ∧
      3 * (List.range N).countP (covB N q isArc lo) ≤ 8 * (S.map fun p => q p - p - 1).sum := by
  intro k
  induction k with
  | zero =>
    intro lo hf
    refine ⟨[], fun p hp => by simp at hp, by simp, ?_⟩
    have h0 : (List.range N).countP (covB N q isArc lo) = 0 := by
      rw [List.countP_eq_zero]
      intro x _ hcov
      rw [covB_iff N q isArc h4] at hcov
      obtain ⟨p, hp, hlp, _, _⟩ := hcov
      have := h4 p hp
      omega
    rw [h0]
    simp
  | succ k ih =>
    intro lo hf
    by_cases hal : isArc lo = true
    · have hc := h4 lo hal
      obtain ⟨e, S1, S2, he1, he2, hcl, ⟨S1', hS1, hS1'⟩, hm1, hm2, hpw1, hpw2, hcnt⟩ :=
        chain N q isArc h4 hne N lo lo lo (by omega) hal (Nat.le_refl _)
          (fun a _ hla hab => by omega)
      have hW1 : 3 ≤ (S1.map fun p => q p - p - 1).sum := by
        rw [hS1]
        simp only [List.map_cons, List.sum_cons]
        omega
      obtain ⟨S', hS'1, hS'2, hS'3⟩ := ih (e + 1) (by omega)
      obtain ⟨L, hL1, hL2, hL3⟩ : ∃ L : List Nat,
          (∀ p ∈ L, isArc p = true ∧ lo ≤ p ∧ q p ≤ e) ∧
          L.Pairwise (fun p p' => q p < p') ∧
          3 * (e + 1) ≤ 3 * lo + 8 * (L.map fun p => q p - p - 1).sum := by
        by_cases hW : (S2.map fun p => q p - p - 1).sum ≤ (S1.map fun p => q p - p - 1).sum
        · exact ⟨S1, hm1, hpw1, by omega⟩
        · refine ⟨S2, fun p hp => ⟨(hm2 p hp).1, (hm2 p hp).2.1, (hm2 p hp).2.2.2⟩,
            hpw2, ?_⟩
          omega
      refine ⟨L ++ S', ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.1 hp with h | h
        · exact ⟨(hL1 p h).1, (hL1 p h).2.1⟩
        · have := (hS'1 p h).2
          exact ⟨(hS'1 p h).1, by omega⟩
      · refine List.pairwise_append.2 ⟨hL2, hS'2, fun a ha b hb => ?_⟩
        show q a < b
        have := (hL1 a ha).2.2
        have := (hS'1 b hb).2
        omega
      · rw [List.map_append, List.sum_append]
        have hcov := covcount N q isArc h4 lo e hcl
        omega
    · have hal' : isArc lo = false := by simpa using hal
      have hc : (List.range N).countP (covB N q isArc lo) =
          (List.range N).countP (covB N q isArc (lo + 1)) := by
        apply List.countP_congr
        intro x _
        rw [covB_iff N q isArc h4, covB_iff N q isArc h4]
        constructor
        · rintro ⟨p, hp, h1, h2, h3⟩
          have hpl : p ≠ lo := by
            intro h
            rw [h, hal'] at hp
            exact Bool.false_ne_true hp
          exact ⟨p, hp, by omega, h2, h3⟩
        · rintro ⟨p, hp, h1, h2, h3⟩
          exact ⟨p, hp, by omega, h2, h3⟩
      obtain ⟨S, hS1, hS2, hS3⟩ := ih (lo + 1) (by omega)
      refine ⟨S, fun p hp => ⟨(hS1 p hp).1, by have := (hS1 p hp).2; omega⟩, hS2, ?_⟩
      rw [hc]
      exact hS3

end Select

/-- The selection lemma (ratio `3/8`). A family of arcs is given by its left ends (`isArc p`) and
the right end `q p` of the arc with the left end `p`. Each arc has at least 5 positions, and no
right end is a left end. Then there are pairwise disjoint arcs, in increasing order, whose total
weight `∑ (q p - p - 1)` is at least `3/8` of the number of positions that the family covers. -/
theorem exists_disjoint_cover (N : Nat) (q : Nat → Nat) (isArc : Nat → Bool)
    (h4 : ∀ p, isArc p = true → p + 4 ≤ q p ∧ q p < N)
    (hne : ∀ p p', isArc p = true → isArc p' = true → q p ≠ p') :
    ∃ S : List Nat, (∀ p, p ∈ S → isArc p = true) ∧ S.Pairwise (fun p p' => q p < p') ∧
      3 * (List.range N).countP (fun x =>
          (List.range N).any fun p => isArc p && decide (p ≤ x) && decide (x ≤ q p)) ≤
        8 * (S.map fun p => q p - p - 1).sum := by
  obtain ⟨S, hS1, hS2, hS3⟩ := Select.outer N q isArc h4 hne N 0 (by omega)
  refine ⟨S, fun p hp => (hS1 p hp).1, hS2, ?_⟩
  have hc : (List.range N).countP (fun x =>
      (List.range N).any fun p => isArc p && decide (p ≤ x) && decide (x ≤ q p)) =
      (List.range N).countP (Select.covB N q isArc 0) := by
    apply List.countP_congr
    intro x _
    simp [Select.covB]
  rw [hc]
  exact hS3

end Erdos64
