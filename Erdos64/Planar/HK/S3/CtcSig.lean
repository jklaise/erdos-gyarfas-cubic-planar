/-
Erdős Problem 64 for cubic planar graphs: a closed form of the shortened length (Track CTC).
-/
module

public import Erdos64.Planar.HK.S3.TreeShortenCompose

/-!
# A closed form of `sig`

The weight `wt U x` of the shortening is `1` exactly when `x ≤ 1`, or one of the positions `x - 1`, `x`, `x + 1` is
used (`ctc_wt_eq`). So `sig U q` counts the positions below `q` that are next to a used position
(`ctc_sig_card`). Consequences:

* `ctc_sig_mono`: a larger used set gives a larger or equal shortened length.
* `ctc_sig_window`: if every counted position of `U` is a counted position of `E` or lies in one of the windows
  `[k - 1, k + 2]` (`k ∈ ks`), then `sig U q ≤ sig E q + 4 * ks.length`.
* `ctc_sig_tail`: a run of `d` used positions from `p` adds `d`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree.Shorten

/-- The position `x` is next to a used position: `x ≤ 1`, or `x - 1`, `x` or `x + 1` is used. -/
def ctcNb (U : ℕ → Bool) (x : ℕ) : Bool :=
  decide (x ≤ 1) || U (x - 1) || U x || U (x + 1)

theorem ctc_lastUsed_close (U : ℕ → Bool) (x : ℕ) (hx : U x = false) :
    x - lastUsed U x ≤ 1 ↔ (x ≤ 1 ∨ U (x - 1) = true) := by
  cases x with
  | zero => simp [lastUsed]
  | succ y =>
    rw [lastUsed_succ_of_unused hx]
    cases y with
    | zero => simp [lastUsed]
    | succ z =>
      have hsub : z + 1 + 1 - 1 = z + 1 := by omega
      rw [hsub]
      by_cases hz : U (z + 1) = true
      · rw [lastUsed_of_used hz]
        constructor
        · intro _
          exact Or.inr hz
        · intro _
          omega
      · have hz' : U (z + 1) = false := by simpa using hz
        rw [lastUsed_succ_of_unused hz']
        have hle := lastUsed_le (used := U) z
        constructor
        · intro h
          omega
        · rintro (h | h)
          · omega
          · exact absurd h hz

/-- **The weight in closed form.** -/
theorem ctc_wt_eq (U : ℕ → Bool) (x : ℕ) : wt U x = if ctcNb U x = true then 1 else 0 := by
  have key : (U x = true ∨ (x - lastUsed U x ≤ 1 ∨ U (x + 1) = true)) ↔ ctcNb U x = true := by
    unfold ctcNb
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases hx : U x = true
    · constructor
      · intro _
        exact Or.inl (Or.inr hx)
      · intro _
        exact Or.inl hx
    · have hx' : U x = false := by simpa using hx
      rw [ctc_lastUsed_close U x hx']
      constructor
      · rintro (h | (h | h) | h)
        · exact absurd h hx
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inr h
      · rintro (((h | h) | h) | h)
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inl (Or.inr h))
        · exact absurd h hx
        · exact Or.inr (Or.inr h)
  unfold wt
  by_cases hx : U x = true
  · rw [if_pos hx, if_pos (key.1 (Or.inl hx))]
  · rw [if_neg hx]
    by_cases h2 : (x - lastUsed U x ≤ 1 ∨ U (x + 1) = true)
    · rw [if_pos h2, if_pos (key.1 (Or.inr h2))]
    · rw [if_neg h2, if_neg]
      intro h
      rcases key.2 h with h' | h'
      · exact hx h'
      · exact h2 h'

/-- **The shortened length in closed form**: the number of positions below `q` next to a used position. -/
theorem ctc_sig_card (U : ℕ → Bool) :
    ∀ q, sig U q = ((Finset.range q).filter (fun x => ctcNb U x = true)).card
  | 0 => by simp [sig_zero]
  | q + 1 => by
    rw [sig_succ, ctc_sig_card U q, Finset.range_add_one, Finset.filter_insert, ctc_wt_eq]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp

theorem ctcNb_mono {U U' : ℕ → Bool} (h : ∀ x, U x = true → U' x = true) (x : ℕ)
    (hx : ctcNb U x = true) : ctcNb U' x = true := by
  unfold ctcNb at hx ⊢
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hx ⊢
  rcases hx with ((h1 | h1) | h1) | h1
  · exact Or.inl (Or.inl (Or.inl h1))
  · exact Or.inl (Or.inl (Or.inr (h _ h1)))
  · exact Or.inl (Or.inr (h _ h1))
  · exact Or.inr (h _ h1)

/-- **Monotonicity**: a larger used set gives a larger or equal shortened length. -/
theorem ctc_sig_mono {U U' : ℕ → Bool} (h : ∀ x, U x = true → U' x = true) (q : ℕ) :
    sig U q ≤ sig U' q := by
  rw [ctc_sig_card, ctc_sig_card]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, ctcNb_mono h x hx.2⟩

theorem ctc_window_card (q k : ℕ) :
    ((Finset.range q).filter (fun x => k ≤ x + 1 ∧ x ≤ k + 2)).card ≤ 4 := by
  calc ((Finset.range q).filter (fun x => k ≤ x + 1 ∧ x ≤ k + 2)).card
      ≤ (Finset.Icc (k - 1) (k + 2)).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at hx
        simp only [Finset.mem_Icc]
        omega
    _ ≤ 4 := by
        rw [Nat.card_Icc]
        omega

theorem ctc_windows_card (q : ℕ) :
    ∀ ks : List ℕ, ((Finset.range q).filter (fun x => ∃ k ∈ ks, k ≤ x + 1 ∧ x ≤ k + 2)).card ≤
      4 * ks.length
  | [] => by simp
  | k :: ks => by
    have hs : (Finset.range q).filter (fun x => ∃ k' ∈ k :: ks, k' ≤ x + 1 ∧ x ≤ k' + 2) ⊆
        (Finset.range q).filter (fun x => k ≤ x + 1 ∧ x ≤ k + 2) ∪
          (Finset.range q).filter (fun x => ∃ k' ∈ ks, k' ≤ x + 1 ∧ x ≤ k' + 2) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, List.mem_cons] at hx ⊢
      obtain ⟨hxq, k', hk', hk1, hk2⟩ := hx
      rcases hk' with rfl | hk'
      · exact Or.inl ⟨hxq, hk1, hk2⟩
      · exact Or.inr ⟨hxq, k', hk', hk1, hk2⟩
    have h1 := Finset.card_le_card hs
    have h2 := Finset.card_union_le ((Finset.range q).filter (fun x => k ≤ x + 1 ∧ x ≤ k + 2))
      ((Finset.range q).filter (fun x => ∃ k' ∈ ks, k' ≤ x + 1 ∧ x ≤ k' + 2))
    have h3 := ctc_window_card q k
    have h4 := ctc_windows_card q ks
    simp only [List.length_cons]
    omega

/-- **The window bound.** If every position below `q` next to a used position of `U` is next to a used position of
`E` or lies in a window `[k - 1, k + 2]` with `k ∈ ks`, then `sig U q ≤ sig E q + 4 * ks.length`. -/
theorem ctc_sig_window {U E : ℕ → Bool} (q : ℕ) (ks : List ℕ)
    (h : ∀ x, x < q → ctcNb U x = true →
      ctcNb E x = true ∨ ∃ k ∈ ks, k ≤ x + 1 ∧ x ≤ k + 2) :
    sig U q ≤ sig E q + 4 * ks.length := by
  rw [ctc_sig_card, ctc_sig_card]
  have hsub : (Finset.range q).filter (fun x => ctcNb U x = true) ⊆
      (Finset.range q).filter (fun x => ctcNb E x = true) ∪
        (Finset.range q).filter (fun x => ∃ k ∈ ks, k ≤ x + 1 ∧ x ≤ k + 2) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hx ⊢
    rcases h x hx.1 hx.2 with h1 | h1
    · exact Or.inl ⟨hx.1, h1⟩
    · exact Or.inr ⟨hx.1, h1⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((Finset.range q).filter (fun x => ctcNb E x = true))
    ((Finset.range q).filter (fun x => ∃ k ∈ ks, k ≤ x + 1 ∧ x ≤ k + 2))
  have h3 := ctc_windows_card q ks
  omega

/-- **A run of used positions** adds its length. -/
theorem ctc_sig_tail {U : ℕ → Bool} (p : ℕ) :
    ∀ d, (∀ i, i < d → U (p + i) = true) → sig U (p + d) = sig U p + d
  | 0, _ => rfl
  | d + 1, h => by
    have ih := ctc_sig_tail p d (fun i hi => h i (by omega))
    rw [show p + (d + 1) = p + d + 1 by omega, sig_succ, ih, wt_of_used (h d (by omega))]
    omega

#print axioms ctc_sig_card
#print axioms ctc_sig_mono
#print axioms ctc_sig_window
#print axioms ctc_sig_tail

end Erdos64.Planar.HK.S3.Tree.Shorten
