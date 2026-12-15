/-
Erdős Problem 64 for cubic planar graphs: the assembly lemmas of the size-17 tree production, abstract form (agent
R10F, 2026-12-10). The chunk theorems of `R10FC17c` (`certRange`) cover ranges of template indices. The pieces of
`R10FC17d` (`certPrefix`) cover the subtrees below gap-value prefixes of one template. The lemmas here are generic in
the predicate that a chunk theorem gives (`P` for a template index, `Q` for a prefix).
-/
module

public import Erdos64.Planar.Top.R10FCert17c

/-!
# Assembly of the tree production (abstract)

* `rangesOK k rs N`: the ranges `rs` are consecutive from `k`, and the last end is at least `N`.
  `cover_ranges`: then `P` on every range gives `P j` for all `k ≤ j < N`.
* `gapVals = [6, 7, 9, 10, 0]` (the 5 children of a branch record, in its order).
  `pcover S d vs`: `vs ∈ S`, or (depth `d > 0`) all 5 children `vs ++ [v]` are covered.
  `cover_prefix`: a branch step for `Q` and `Q` on `S` give `Q vs` for every covered `vs`.
  `cover_prefix_len`: the same for `Q vs := |vs| ≤ n ∧ Q' vs` (`n` = the number of gaps of the template). The branch
  step of `Q'` is needed only for `|vs| < n`: a covered child gives `|vs| + 1 ≤ n`. Without the length condition a
  prefix that is too long would make `Q` hold with no content, and the branch step would be false.
* `fold_none`, `fold_some`: a fold of a code-consuming check over a list of templates that ends in `some` accepts every
  template of the list with some code.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

/-- The ranges `rs` are consecutive from `k`, and the last end is at least `N`. -/
def rangesOK : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | k, [], N => decide (N ≤ k)
  | k, r :: rs, N => r.1 == k && rangesOK r.2 rs N

/-- **Cover by ranges.** -/
theorem cover_ranges (P : ℕ → Prop) :
    ∀ (rs : List (ℕ × ℕ)) (k N : ℕ), rangesOK k rs N = true →
      (∀ r ∈ rs, ∀ j, r.1 ≤ j → j < r.2 → P j) → ∀ j, k ≤ j → j < N → P j := by
  intro rs
  induction rs with
  | nil =>
    intro k N h _ j hk hN
    simp only [rangesOK, decide_eq_true_eq] at h
    omega
  | cons r rs ih =>
    intro k N h hP j hk hN
    simp only [rangesOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    by_cases hj : j < r.2
    · exact hP r (List.mem_cons.2 (Or.inl rfl)) j (by omega) hj
    · exact ih r.2 N h2 (fun r' hr' => hP r' (List.mem_cons.2 (Or.inr hr'))) j (by omega) hN

/-- The 5 gap values of a branch record, in its order. -/
def gapVals : List ℕ := [6, 7, 9, 10, 0]

/-- The prefix set `S` covers the subtree below `vs`, to depth `d`. -/
def pcover (S : List (List ℕ)) : ℕ → List ℕ → Bool
  | 0, vs => decide (vs ∈ S)
  | d + 1, vs => decide (vs ∈ S) || gapVals.all fun v => pcover S d (vs ++ [v])

/-- **Cover by prefixes.** -/
theorem cover_prefix (Q : List ℕ → Prop) (hbr : ∀ vs, (∀ v ∈ gapVals, Q (vs ++ [v])) → Q vs)
    (S : List (List ℕ)) (hS : ∀ vs ∈ S, Q vs) : ∀ d vs, pcover S d vs = true → Q vs := by
  intro d
  induction d with
  | zero =>
    intro vs h
    simp only [pcover, decide_eq_true_eq] at h
    exact hS vs h
  | succ d ih =>
    intro vs h
    simp only [pcover, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    rcases h with h | h
    · exact hS vs h
    · exact hbr vs (fun v hv => ih _ (h v hv))

/-- **Cover by prefixes, with the length condition** `|vs| ≤ n` in the predicate. -/
theorem cover_prefix_len (n : ℕ) (Q' : List ℕ → Prop)
    (hbr : ∀ vs, vs.length < n → (∀ v ∈ gapVals, Q' (vs ++ [v])) → Q' vs)
    (S : List (List ℕ)) (hS : ∀ vs ∈ S, vs.length ≤ n ∧ Q' vs) (d : ℕ) (vs : List ℕ)
    (h : pcover S d vs = true) : vs.length ≤ n ∧ Q' vs := by
  refine cover_prefix (fun vs => vs.length ≤ n ∧ Q' vs) ?_ S hS d vs h
  intro vs hc
  have h6 := (hc 6 (by decide)).1
  simp only [List.length_append, List.length_singleton] at h6
  exact ⟨by omega, hbr vs (by omega) (fun v hv => (hc v hv).2)⟩

/-- A fold of a code-consuming check that starts from `none` ends in `none`. -/
theorem fold_none {α : Type} (f : α → List ℕ → Option (List ℕ)) :
    ∀ ts : List α, ts.foldl (fun acc t => acc.bind (f t)) none = none
  | [] => rfl
  | _ :: ts => fold_none f ts

/-- **A successful fold accepts every template of the list** with some code. -/
theorem fold_some {α : Type} (f : α → List ℕ → Option (List ℕ)) :
    ∀ (ts : List α) (c r : List ℕ), ts.foldl (fun acc t => acc.bind (f t)) (some c) = some r →
      ∀ t ∈ ts, ∃ c' r', f t c' = some r' := by
  intro ts
  induction ts with
  | nil => intro c r _ t ht; cases ht
  | cons t0 ts ih =>
    intro c r h t ht
    have h' : ts.foldl (fun acc t => acc.bind (f t)) (f t0 c) = some r := h
    cases hf : f t0 c with
    | none =>
      rw [hf, fold_none f ts] at h'
      cases h'
    | some c1 =>
      rw [hf] at h'
      rcases List.mem_cons.1 ht with rfl | ht'
      · exact ⟨c, c1, hf⟩
      · exact ih c1 r h' t ht'

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Arr17C.cover_ranges
#print axioms Erdos64.Planar.Top.R10F.Arr17C.cover_prefix
#print axioms Erdos64.Planar.Top.R10F.Arr17C.cover_prefix_len
#print axioms Erdos64.Planar.Top.R10F.Arr17C.fold_none
#print axioms Erdos64.Planar.Top.R10F.Arr17C.fold_some
