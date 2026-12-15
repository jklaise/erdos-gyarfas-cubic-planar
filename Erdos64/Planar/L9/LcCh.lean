/-
Erdős Problem 64 for cubic planar graphs: what the L11 bridge needs from the certificate states (agent R3P,
2026-12-11): the `ch` invariant of the states along the true path, and the face-index bounds of the UNC order.
-/
module

public import Erdos64.Planar.L9.LmReal

/-!
# The `ch` invariant and the order bounds

* `ChInv Rl s`: every entry of `s.ch` is `(fcp i, fcp j)`, both nonzero, for two distinct model faces `i`, `j`
  (indices below the number of faces) that are adjacent in the realisation `Rl`.
* `chInv_toPS`, `chInv_setNon`, `chInv_umerge`, `chInv_chordPost`: the invariant holds at the root and is kept by
  the state steps; `chInv_chordPre`: kept by the chord step of an adjacent pair of distinct faces.
* `foldl_unc_sub`, `order_bounds`: every pair `(i, j)` of the order of a model with `lmPrep m = some pre` has
  `i < j < m.faces.length`.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The `ch` invariant** (for the L11 bridge). -/
def ChInv {H : HK.HKData G} {m : LModel} (Rl : LmReal H m) (s : PS) : Prop :=
  ∀ e ∈ s.ch, ∃ i j, i < m.faces.length ∧ j < m.faces.length ∧ i ≠ j ∧
    m.fcp.getD i 0 = e.1 ∧ m.fcp.getD j 0 = e.2 ∧ e.1 ≠ 0 ∧ e.2 ≠ 0 ∧
    H.FaceAdj (H.ρ.face (Rl.Df i)) (H.ρ.face (Rl.Df j))

theorem chInv_toPS {H : HK.HKData G} {m : LModel} (Rl : LmReal H m) (st : LS) : ChInv Rl (toPS st) := by
  intro e he
  simp [toPS] at he

theorem chInv_setNon {H : HK.HKData G} {m : LModel} (Rl : LmReal H m) {s : PS} (h : ChInv Rl s) (p : ℕ × ℕ) :
    ChInv Rl (setNon s p) := h

theorem umerge_ch (s : PS) (a b : ℕ) : (umerge s a b).ch = s.ch := by
  unfold umerge
  dsimp only
  split <;> rfl

theorem chInv_umerge {H : HK.HKData G} {m : LModel} (Rl : LmReal H m) {s : PS} (h : ChInv Rl s) (a b : ℕ) :
    ChInv Rl (umerge s a b) := by
  intro e he
  rw [umerge_ch] at he
  exact h e he

theorem chInv_chordPost {H : HK.HKData G} {m : LModel} (Rl : LmReal H m) {s : PS} (h : ChInv Rl s)
    (ab : (ℕ × ℕ) × (ℕ × ℕ)) : ChInv Rl (chordPost s ab) :=
  chInv_umerge Rl (chInv_umerge Rl h _ _) _ _

/-- **The chord step of an adjacent pair keeps the invariant.** -/
theorem chInv_chordPre {H : HK.HKData G} {m : LModel} (Rl : LmReal H m) {s : PS} (h : ChInv Rl s)
    {p : ℕ × ℕ} (ab : (ℕ × ℕ) × (ℕ × ℕ)) (hi : p.1 < m.faces.length) (hj : p.2 < m.faces.length)
    (hne : p.1 ≠ p.2) (hadj : H.FaceAdj (H.ρ.face (Rl.Df p.1)) (H.ρ.face (Rl.Df p.2))) :
    ChInv Rl (chordPre m s p ab) := by
  intro e he
  have hch : (chordPre m s p ab).ch = if (m.fcp.getD p.1 0 == 0 || m.fcp.getD p.2 0 == 0) = true then s.ch
      else (m.fcp.getD p.1 0, m.fcp.getD p.2 0) :: s.ch := rfl
  rw [hch] at he
  split_ifs at he with hc
  · exact h e he
  · rcases List.mem_cons.1 he with rfl | he'
    · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc
      exact ⟨p.1, p.2, hi, hj, hne, rfl, rfl, hc.1, hc.2, hadj⟩
    · exact h e he'

/-- Members of the pending list of a status fold come from the folded list or from the start. -/
theorem foldl_unc_sub {α : Type} (f : Option (α × List (ℕ × ℕ)) → ℕ × ℕ → Option (α × List (ℕ × ℕ)))
    (hf : ∀ acc p, f acc p = none ∨ ∃ st unc st', acc = some (st, unc) ∧
      (f acc p = some (st', unc) ∨ f acc p = some (st', unc ++ [p]))) :
    ∀ (l : List (ℕ × ℕ)) (acc : Option (α × List (ℕ × ℕ))) (st : α) (unc : List (ℕ × ℕ)),
      l.foldl f acc = some (st, unc) → ∀ q ∈ unc, q ∈ l ∨ ∃ st0 unc0, acc = some (st0, unc0) ∧ q ∈ unc0
  | [], acc, st, unc, h, q, hq => Or.inr ⟨st, unc, h, hq⟩
  | p :: l, acc, st, unc, h, q, hq => by
    rw [List.foldl_cons] at h
    rcases foldl_unc_sub f hf l (f acc p) st unc h q hq with h1 | ⟨st0, unc0, h0, hq0⟩
    · exact Or.inl (List.mem_cons_of_mem p h1)
    · rcases hf acc p with hn | ⟨st1, unc1, st', hacc, h2 | h2⟩
      · rw [hn] at h0
        cases h0
      · rw [h2] at h0
        cases h0
        exact Or.inr ⟨st1, unc0, hacc, hq0⟩
      · rw [h2] at h0
        cases h0
        rcases List.mem_append.1 hq0 with h3 | h3
        · exact Or.inr ⟨st1, unc1, hacc, h3⟩
        · rw [List.mem_singleton] at h3
          exact Or.inl (h3 ▸ List.mem_cons_self)

/-- **The face-index bounds of the order**: every pair `(i, j)` of the order has `i < j < m.faces.length`. -/
theorem order_bounds {m : LModel} {pre : Prep} (h : lmPrep m = some pre) :
    ∀ p ∈ m.order, p.1 < p.2 ∧ p.2 < m.faces.length := by
  unfold lmPrep at h
  split at h
  · cases h
  · rename_i st0 _
    dsimp only at h
    split at h
    · cases h
    · rename_i st1 unc hfold
      split_ifs at h with hc
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hc
      intro p hp
      have hpu : p ∈ unc := hc.1.2.1.1.1 p hp
      have hsub := foldl_unc_sub _ ?_ _ _ _ _ hfold p hpu
      · rcases hsub with hprs | ⟨st2, unc2, h2, hq2⟩
        · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hprs
          obtain ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩ := hprs
          exact ⟨hij, hj⟩
        · cases h2
          simp at hq2
      · intro acc q
        rcases acc with _ | ⟨st, unc'⟩
        · exact Or.inl rfl
        · dsimp only
          split_ifs
          · exact Or.inr ⟨st, unc', _, rfl, Or.inl rfl⟩
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨st, unc', _, rfl, Or.inl rfl⟩
          · exact Or.inr ⟨st, unc', _, rfl, Or.inr rfl⟩

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.chInv_chordPre
#print axioms Erdos64.Planar.L9.order_bounds
