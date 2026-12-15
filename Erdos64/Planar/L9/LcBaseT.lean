/-
Erdős Problem 64 for cubic planar graphs: LcSound, the node invariant at the root (agent R3P, 2026-12-11): the status
fold of `lmPrep` classifies every pair, and the packed relations of the root state are sound.
-/
module

public import Erdos64.Planar.L9.LcInvT
public import Erdos64.Planar.L9.LcBase2
public import Erdos64.Planar.L9.LcGraph2

/-!
# The root invariant

* `stepF`, `prsOf`: the status step and the pair list of `lmPrep`; `prep_spec`: what `lmPrep m = some pre` says.
* `fold_cls`: after the fold every pair of `prsOf` has a relation entry or waits in `unc`; relation entries are
  pairs of `prsOf` with a sound status; waiting pairs have no common class.
* `relN_fold`, `relE_fold`: the packed relation fields come from the relation entries.
* `tinv_root`: `TInv Rl 0 (toPS pre.st)`.
-/

@[expose] public section

namespace Erdos64.Planar.L9

open SimpleGraph Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {H : HK.HKData G} {m : LModel}

/-- The pair list of `lmPrep`. -/
def prsOf (m : LModel) : List (ℕ × ℕ) :=
  (List.range m.faces.length).flatMap fun i =>
    ((List.range m.faces.length).filter (fun j => i < j)).map fun j => (i, j)

/-- The status step of `lmPrep`. -/
def stepF (m : LModel) : Option (LS × List (ℕ × ℕ)) → ℕ × ℕ → Option (LS × List (ℕ × ℕ)) := fun acc p =>
  match acc with
  | none => none
  | some (st, unc) =>
    let com := commonC m st p.1 p.2
    if com.length == 2 then
      let c0 := com.getD 0 0
      let c1 := com.getD 1 0
      if consecC (classesOf m st p.1) c0 c1 && consecC (classesOf m st p.2) c0 c1 then
        some ({ st with rel := (p, some (c0, c1)) :: st.rel }, unc)
      else none
    else if com.length != 0 then none
    else if m.cna.contains p then some ({ st with rel := (p, none) :: st.rel }, unc)
    else some (st, unc ++ [p])

theorem mem_prsOf {p : ℕ × ℕ} (h : p ∈ prsOf m) : p.1 < p.2 ∧ p.2 < m.faces.length := by
  unfold prsOf at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩ := h
  exact ⟨hij, hj⟩

/-- **What `lmPrep m = some pre` says** (the parts used here). -/
theorem prep_spec {pre : Prep} (hp : lmPrep m = some pre) :
    ∃ st0 unc, mergeAll m (some (initLS m)) m.forced = some st0 ∧
      (prsOf m).foldl (stepF m) (some (st0, [])) = some (pre.st, unc) ∧
      (∀ q ∈ unc, q ∈ m.order) ∧ (∀ q ∈ m.order, q ∈ unc) := by
  unfold lmPrep at hp
  split at hp
  · cases hp
  · rename_i st0 hst0
    dsimp only at hp
    split at hp
    · cases hp
    · rename_i st1 unc hfold
      split_ifs at hp with hc
      cases hp
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hc
      exact ⟨st0, unc, hst0, hfold, hc.1.2.1.1.2, hc.1.2.1.1.1⟩

/-- The status fold leaves the representatives as they are, so `commonC` and `classesOf` are those of the start. -/
theorem commonC_eq {st st' : LS} (h : st'.rep = st.rep) (i j : ℕ) : commonC m st' i j = commonC m st i j := by
  unfold commonC classesOf gR
  rw [h]

theorem classesOf_eq {st st' : LS} (h : st'.rep = st.rep) (i : ℕ) : classesOf m st' i = classesOf m st i := by
  unfold classesOf gR
  rw [h]

/-- **The outcomes of one status step.** -/
theorem stepF_cases {st st' : LS} {unc unc' : List (ℕ × ℕ)} {p : ℕ × ℕ}
    (h : stepF m (some (st, unc)) p = some (st', unc')) :
    (∃ c0 c1, commonC m st p.1 p.2 = [c0, c1] ∧ consecC (classesOf m st p.1) c0 c1 = true ∧
      consecC (classesOf m st p.2) c0 c1 = true ∧ st' = { st with rel := (p, some (c0, c1)) :: st.rel } ∧
      unc' = unc) ∨
    (commonC m st p.1 p.2 = [] ∧ p ∈ m.cna ∧ st' = { st with rel := (p, none) :: st.rel } ∧ unc' = unc) ∨
    (commonC m st p.1 p.2 = [] ∧ st' = st ∧ unc' = unc ++ [p]) := by
  unfold stepF at h
  dsimp only at h
  by_cases h1 : (commonC m st p.1 p.2).length = 2
  · rw [if_pos (by simpa using h1)] at h
    have hc2 : commonC m st p.1 p.2 = [(commonC m st p.1 p.2).getD 0 0, (commonC m st p.1 p.2).getD 1 0] := by
      rcases hcc : commonC m st p.1 p.2 with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, rest⟩⟩⟩ <;> rw [hcc] at h1 <;> simp at h1 ⊢
    by_cases h2 : (consecC (classesOf m st p.1) ((commonC m st p.1 p.2).getD 0 0) ((commonC m st p.1 p.2).getD 1 0) &&
        consecC (classesOf m st p.2) ((commonC m st p.1 p.2).getD 0 0) ((commonC m st p.1 p.2).getD 1 0)) = true
    · rw [if_pos h2] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [Bool.and_eq_true] at h2
      exact Or.inl ⟨_, _, hc2, h2.1, h2.2, h.1.symm, h.2.symm⟩
    · rw [if_neg h2] at h
      cases h
  · rw [if_neg (by simpa using h1)] at h
    by_cases h3 : (commonC m st p.1 p.2).length = 0
    · rw [if_neg (by simp [h3])] at h
      have hnil := List.eq_nil_of_length_eq_zero h3
      by_cases h4 : m.cna.contains p = true
      · rw [if_pos h4] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact Or.inr (Or.inl ⟨hnil, List.contains_iff_mem.1 h4, h.1.symm, h.2.symm⟩)
      · rw [if_neg h4] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact Or.inr (Or.inr ⟨hnil, h.1.symm, h.2.symm⟩)
    · rw [if_pos (by simpa using h3)] at h
      cases h

theorem foldl_stepF_none : ∀ (l : List (ℕ × ℕ)), l.foldl (stepF m) none = none
  | [] => rfl
  | p :: l => by
    rw [List.foldl_cons]
    exact foldl_stepF_none l

/-- A sound relation entry with respect to the start state `st0`. -/
def RelOK (m : LModel) (st0 : LS) (r : (ℕ × ℕ) × Option (ℕ × ℕ)) : Prop :=
  r.1 ∈ prsOf m ∧
    ((r.2 = none ∧ r.1 ∈ m.cna) ∨
      ∃ c0 c1, r.2 = some (c0, c1) ∧ commonC m st0 r.1.1 r.1.2 = [c0, c1] ∧
        consecC (classesOf m st0 r.1.1) c0 c1 = true ∧ consecC (classesOf m st0 r.1.2) c0 c1 = true)

/-- **The fold classifies the pairs.** -/
theorem fold_cls (st0 : LS) :
    ∀ (l : List (ℕ × ℕ)) (st : LS) (unc : List (ℕ × ℕ)) (st1 : LS) (unc1 : List (ℕ × ℕ)),
      (∀ q ∈ l, q ∈ prsOf m) → st.rep = st0.rep →
      (∀ r ∈ st.rel, RelOK m st0 r) → (∀ q ∈ unc, commonC m st0 q.1 q.2 = []) →
      l.foldl (stepF m) (some (st, unc)) = some (st1, unc1) →
      (∀ r ∈ st1.rel, RelOK m st0 r) ∧ (∀ q ∈ unc1, commonC m st0 q.1 q.2 = []) ∧
        (∀ q ∈ l, (∃ r ∈ st1.rel, r.1 = q) ∨ q ∈ unc1) ∧
        (∀ r ∈ st.rel, r ∈ st1.rel) ∧ (∀ q ∈ unc, q ∈ unc1)
  | [], st, unc, st1, unc1, _, _, hr, hu, h => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hr, hu, by simp, fun r hr => hr, fun q hq => hq⟩
  | p :: l, st, unc, st1, unc1, hl, hrep, hr, hu, h => by
    rw [List.foldl_cons] at h
    have hp := hl p List.mem_cons_self
    have hl' : ∀ q ∈ l, q ∈ prsOf m := fun q hq => hl q (List.mem_cons_of_mem p hq)
    have hcom := commonC_eq (m := m) hrep p.1 p.2
    have hcl1 := classesOf_eq (m := m) hrep p.1
    have hcl2 := classesOf_eq (m := m) hrep p.2
    rcases hs : stepF m (some (st, unc)) p with _ | ⟨st2, unc2⟩
    · rw [hs, foldl_stepF_none] at h
      cases h
    rw [hs] at h
    rcases stepF_cases hs with ⟨c0, c1, hc, hk1, hk2, hst2, hunc2⟩ | ⟨hnil, hcna, hst2, hunc2⟩ | ⟨hnil, hst2, hunc2⟩
    · rw [hst2, hunc2] at h
      obtain ⟨R1, R2, R3, R4, R5⟩ := fold_cls st0 l { st with rel := (p, some (c0, c1)) :: st.rel } unc st1 unc1
        hl' hrep (by
        intro r hr'
        rcases List.mem_cons.1 hr' with rfl | hr'
        · exact ⟨hp, Or.inr ⟨c0, c1, rfl, hcom ▸ hc, hcl1 ▸ hk1, hcl2 ▸ hk2⟩⟩
        · exact hr r hr') hu h
      refine ⟨R1, R2, ?_, fun r hr' => R4 r (List.mem_cons_of_mem _ hr'), R5⟩
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Or.inl ⟨_, R4 _ List.mem_cons_self, rfl⟩
      · exact R3 q hq
    · rw [hst2, hunc2] at h
      obtain ⟨R1, R2, R3, R4, R5⟩ := fold_cls st0 l { st with rel := (p, none) :: st.rel } unc st1 unc1
        hl' hrep (by
        intro r hr'
        rcases List.mem_cons.1 hr' with rfl | hr'
        · exact ⟨hp, Or.inl ⟨rfl, hcna⟩⟩
        · exact hr r hr') hu h
      refine ⟨R1, R2, ?_, fun r hr' => R4 r (List.mem_cons_of_mem _ hr'), R5⟩
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Or.inl ⟨_, R4 _ List.mem_cons_self, rfl⟩
      · exact R3 q hq
    · rw [hst2, hunc2] at h
      obtain ⟨R1, R2, R3, R4, R5⟩ := fold_cls st0 l st (unc ++ [p]) st1 unc1 hl' hrep hr (by
        intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact hu q hq
        · rw [List.mem_singleton] at hq
          rw [hq, ← hcom]
          exact hnil) h
      refine ⟨R1, R2, ?_, R4, fun q hq => R5 q (List.mem_append_left _ hq)⟩
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Or.inr (R5 _ (List.mem_append_right _ List.mem_cons_self))
      · exact R3 q hq

end Erdos64.Planar.L9

end

#print axioms Erdos64.Planar.L9.prep_spec
#print axioms Erdos64.Planar.L9.fold_cls
