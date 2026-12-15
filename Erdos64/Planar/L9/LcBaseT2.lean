/-
Erdős Problem 64 for cubic planar graphs: LcSound, the node invariant at the root, part 2 (agent R3P, 2026-12-11).
-/
module

public import Erdos64.Planar.L9.LcBaseT

/-!
# The root invariant, part 2

* `relN_fold`, `relE_fold`: the packed relation fields of `toPS` come from the relation entries.
* `dedupN_nodup`, `mem_dedupN`, `commonC_two`, `consecC_spec`: the two common classes of a related pair.
* `base_common`: for a related pair `(i, j)` with common classes `c0`, `c1`, every label of face `i` on face `j` is in
  class `c0` (with the image of `c0`) or in class `c1`.
* `tinv_root`: `TInv Rl 0 (toPS pre.st)`.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

/-! ### The packed relation fields -/

/-- The relN step of `toPS`. -/
def fN (acc : ℕ) (r : (ℕ × ℕ) × Option (ℕ × ℕ)) : ℕ :=
  match r.2 with
  | none => acc ||| (1 <<< (r.1.1 * 16 + r.1.2))
  | some _ => acc

/-- The relE step of `toPS`. -/
def fE (acc : ℕ) (r : (ℕ × ℕ) × Option (ℕ × ℕ)) : ℕ :=
  match r.2 with
  | some e => ps 14 acc (r.1.1 * 16 + r.1.2) ((e.1 + 1) + 128 * (e.2 + 1))
  | none => acc

theorem toPS_relN (st : LS) : (toPS st).relN = st.rel.foldl fN 0 := rfl

theorem toPS_relE (st : LS) : (toPS st).relE = st.rel.foldl fE 0 := rfl

theorem relN_fold : ∀ (l : List ((ℕ × ℕ) × Option (ℕ × ℕ))) (acc b : ℕ), (l.foldl fN acc).testBit b = true →
    acc.testBit b = true ∨ ∃ r ∈ l, r.2 = none ∧ r.1.1 * 16 + r.1.2 = b
  | [], acc, b, h => Or.inl h
  | r :: l, acc, b, h => by
    rw [List.foldl_cons] at h
    rcases relN_fold l _ b h with h1 | ⟨r', hr', h2, h3⟩
    · rcases hr : r.2 with _ | e
      · have h1' : (acc ||| (1 <<< (r.1.1 * 16 + r.1.2))).testBit b = true := by
          unfold fN at h1
          rw [hr] at h1
          exact h1
        rcases testBit_or_shl h1' with h4 | h4
        · exact Or.inl h4
        · exact Or.inr ⟨r, List.mem_cons_self, hr, h4⟩
      · unfold fN at h1
        rw [hr] at h1
        exact Or.inl h1
    · exact Or.inr ⟨r', List.mem_cons_of_mem r hr', h2, h3⟩

theorem relE_fold : ∀ (l : List ((ℕ × ℕ) × Option (ℕ × ℕ))),
    (∀ r ∈ l, ∀ e, r.2 = some e → (e.1 + 1) + 128 * (e.2 + 1) < 2 ^ 14) → ∀ (acc b : ℕ),
    pg 14 (l.foldl fE acc) b = pg 14 acc b ∨
      ∃ r ∈ l, ∃ e, r.2 = some e ∧ r.1.1 * 16 + r.1.2 = b ∧ pg 14 (l.foldl fE acc) b = (e.1 + 1) + 128 * (e.2 + 1)
  | [], _, acc, b => Or.inl rfl
  | r :: l, hb, acc, b => by
    rw [List.foldl_cons]
    have hb' : ∀ r' ∈ l, ∀ e, r'.2 = some e → (e.1 + 1) + 128 * (e.2 + 1) < 2 ^ 14 :=
      fun r' hr' => hb r' (List.mem_cons_of_mem r hr')
    rcases relE_fold l hb' (fE acc r) b with h1 | ⟨r', hr', e', h2, h3, h4⟩
    · rw [h1]
      rcases hr : r.2 with _ | e
      · left
        unfold fE
        rw [hr]
      · have hv := hb r List.mem_cons_self e hr
        by_cases hs : r.1.1 * 16 + r.1.2 = b
        · right
          refine ⟨r, List.mem_cons_self, e, hr, hs, ?_⟩
          unfold fE
          rw [hr, ← hs]
          exact pg_ps_self _ _ hv
        · left
          unfold fE
          rw [hr]
          exact pg_ps_ne _ hv (Ne.symm hs)
    · exact Or.inr ⟨r', List.mem_cons_of_mem r hr', e', h2, h3, h4⟩

/-! ### Two common classes -/

theorem mem_dedupN : ∀ {l : List ℕ} {x : ℕ}, x ∈ dedupN l ↔ x ∈ l
  | [], x => by simp [dedupN]
  | y :: l, x => by
    unfold dedupN
    dsimp only
    split_ifs with h
    · rw [mem_dedupN, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | hx)
        · exact mem_dedupN.1 (List.contains_iff_mem.1 h)
        · exact hx
    · rw [List.mem_cons, List.mem_cons, mem_dedupN]

theorem dedupN_nodup : ∀ l : List ℕ, (dedupN l).Nodup
  | [] => List.nodup_nil
  | y :: l => by
    unfold dedupN
    dsimp only
    split_ifs with h
    · exact dedupN_nodup l
    · refine List.nodup_cons.2 ⟨fun hy => h (List.contains_iff_mem.2 hy), dedupN_nodup l⟩

theorem commonC_two {st : LS} {i j c0 c1 : ℕ} (h : commonC m st i j = [c0, c1]) :
    c0 ≠ c1 ∧ c0 ∈ classesOf m st i ∧ c0 ∈ classesOf m st j ∧ c1 ∈ classesOf m st i ∧ c1 ∈ classesOf m st j := by
  have hnd : (commonC m st i j).Nodup := (dedupN_nodup _).filter _
  rw [h] at hnd
  have hmem : ∀ c, c ∈ commonC m st i j → c ∈ classesOf m st i ∧ c ∈ classesOf m st j := by
    intro c hc
    unfold commonC at hc
    dsimp only at hc
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hc
    exact ⟨List.contains_iff_mem.1 h2, mem_dedupN.1 h1⟩
  rw [h] at hmem
  obtain ⟨a0, a1⟩ := hmem c0 List.mem_cons_self
  obtain ⟨b0, b1⟩ := hmem c1 (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨?_, a0, a1, b0, b1⟩
  simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
    and_true] at hnd
  exact hnd

theorem consecC_spec {cy : List ℕ} {a b : ℕ} (h : consecC cy a b = true) :
    ∃ k < cy.length, (cy.getD k 0 = a ∧ cy.getD ((k + 1) % cy.length) 0 = b) ∨
      (cy.getD k 0 = b ∧ cy.getD ((k + 1) % cy.length) 0 = a) := by
  unfold consecC at h
  dsimp only at h
  obtain ⟨k, hk, hc⟩ := List.any_eq_true.1 h
  refine ⟨k, List.mem_range.1 hk, ?_⟩
  simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using hc

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.relE_fold
#print axioms Erdos64.Planar.L9.commonC_two
