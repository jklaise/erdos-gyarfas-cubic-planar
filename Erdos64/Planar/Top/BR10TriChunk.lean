/-
Erdős Problem 64 for cubic planar graphs: the triple exclusion, chunk lemmas for the per-size data checks (agent BR10).
-/
module

/-!
# Chunked data checks

A data check `∀ e ∈ l, f e = true` over a long class list is split into chunks
`((l.drop a).take b).all f = true` (the last chunk: `(l.drop a).all f = true`), one `decide +kernel` each, so that
the kernel memory of one check stays small. `triChunk_start` and `triChunk_step` join the chunks.
-/

@[expose] public section

namespace Erdos64.Planar.Top.BR10

/-- Join one chunk: the chunk at the offset `a` of length `b`, and the rest from the offset `c = a + b`. -/
theorem triChunk_step {α : Type} {f : α → Bool} {l : List α} (a b c : Nat) (hc : a + b = c)
    (h1 : ((l.drop a).take b).all f = true) (h2 : (l.drop c).all f = true) :
    (l.drop a).all f = true := by
  subst hc
  have e := List.take_append_drop b (l.drop a)
  rw [List.drop_drop] at e
  rw [← e, List.all_append, h1, h2]
  all_goals rfl

/-- Start: the check from the offset `0` gives the membership form. -/
theorem triChunk_start {α : Type} {f : α → Bool} {l : List α} (h : (l.drop 0).all f = true) :
    ∀ e ∈ l, f e = true := by
  rw [List.drop_zero, List.all_eq_true] at h
  exact h

end Erdos64.Planar.Top.BR10

end

#print axioms Erdos64.Planar.Top.BR10.triChunk_step
#print axioms Erdos64.Planar.Top.BR10.triChunk_start
