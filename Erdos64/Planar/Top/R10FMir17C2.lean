/-
Erdős Problem 64 for cubic planar graphs: mirror normalisation at length 17, the kill checks (agent R10F,
2026-12-11; second version: the first, `R10FMir17C`, failed in `maxKill_map_iff`). If every palindromic class of a slot list is in `symCls`, the forward orientation at these slots
(`flipS`) does not change the RUN and FAM checks, and a MAX pattern fires at a slot before the change if and only if
some MAX pattern fires at that slot after the change.
-/
module

public import Erdos64.Planar.Top.R10FMir17B

/-!
# Mirror normalisation: the kill checks

* `SymSlots sl`: chain lengths of the classes, palindromic classes in `symCls`.
* `adjTail_map`, `adjQ_map`, `cnaQ_map`, `runBnd_map`, `runKill_map`, `objPos_map`, `objVal_map`, `famKill_map`:
  the same Boolean after `flipS`.
* `maxKill_map_iff`: a MAX kill at slot `s` before `flipS` if and only if a MAX kill at slot `s` after it.
* `symSlots_of`: the slots of an arrangement satisfy `SymSlots`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open Erdos64.Planar.Top.R10F.Arr17K

/-- The symmetry hypothesis on a slot list. -/
def SymSlots (sl : List Slot) : Prop :=
  ∀ x ∈ sl, x.L = (chainOf x.c).length ∧ (palin x.c = true → x.c ∈ symCls)

theorem symSlots_of (cs : List ℕ) (os : List Bool) (gs : List ℕ) (p : ℕ)
    (hs : ∀ c ∈ cs, palin c = true → c ∈ symCls) : SymSlots (slots cs os gs p) := by
  intro x hx
  obtain ⟨hL, hc⟩ := slots_mem cs os gs p x hx
  exact ⟨hL, hs x.c hc⟩

/-- The type adjacency test of one slot does not depend on the orientation (class of `symCls` or not palindromic). -/
theorem adjTail_slot (c : ℕ) (o : Bool) (p L q1 q2 : ℕ) (hL : L = (chainOf c).length)
    (hsym : palin c = true → c ∈ symCls) (h1 : p ≤ q1) (h1' : q1 < p + L) (h2 : p ≤ q2) (h2' : q2 < p + L) :
    ((typeAdj c).any fun e => (e.1 == (if (palin c || o) then q1 - p else p + L - 1 - q1) &&
        e.2 == (if (palin c || o) then q2 - p else p + L - 1 - q2)) ||
        (e.1 == (if (palin c || o) then q2 - p else p + L - 1 - q2) &&
        e.2 == (if (palin c || o) then q1 - p else p + L - 1 - q1))) =
    ((typeAdj c).any fun e => (e.1 == (if o then q1 - p else p + L - 1 - q1) &&
        e.2 == (if o then q2 - p else p + L - 1 - q2)) ||
        (e.1 == (if o then q2 - p else p + L - 1 - q2) &&
        e.2 == (if o then q1 - p else p + L - 1 - q1))) := by
  cases hpc : palin c
  · rfl
  · cases o
    · have hc := hsym hpc
      have e1 : p + L - 1 - q1 = (chainOf c).length - 1 - (q1 - p) := by omega
      have e2 : p + L - 1 - q2 = (chainOf c).length - 1 - (q2 - p) := by omega
      show ((typeAdj c).any fun e => (e.1 == q1 - p && e.2 == q2 - p) || (e.1 == q2 - p && e.2 == q1 - p)) =
        ((typeAdj c).any fun e => (e.1 == p + L - 1 - q1 && e.2 == p + L - 1 - q2) ||
          (e.1 == p + L - 1 - q2 && e.2 == p + L - 1 - q1))
      rw [e1, e2]
      exact typeAdj_rev c hc (q1 - p) (by omega) (q2 - p) (by omega)
    · rfl

theorem adjTail_map (sl : List Slot) (hS : SymSlots sl) (q1 q2 : ℕ) :
    adjTail (sl.map flipS) q1 q2 = adjTail sl q1 q2 := by
  unfold adjTail
  rw [fnOf_map, fnOf_map, fnOf_eq sl q1, fnOf_eq sl q2, slotOf_map, slotOf_map, slotGet_map]
  by_cases h0 : slotOf sl q1 = 0
  · simp [h0]
  by_cases h12 : slotOf sl q1 = slotOf sl q2
  · obtain ⟨-, hmem, hp1, hq1⟩ := slotOf_spec sl q1 h0
    obtain ⟨-, -, hp2, hq2⟩ := slotOf_spec sl q2 (h12 ▸ h0)
    rw [← h12] at hp2 hq2 ⊢
    obtain ⟨hL, hsym⟩ := hS _ hmem
    congr 1
    exact adjTail_slot _ _ _ _ q1 q2 hL hsym hp1 hq1 hp2 hq2
  · have hb : (slotOf sl q1 == slotOf sl q2) = false := by simpa using h12
    simp only [hb, Bool.and_false, Bool.false_and]

theorem adjQ_map (sl : List Slot) (hS : SymSlots sl) (w q1 q2 : ℕ) :
    adjQ (sl.map flipS) w q1 q2 = adjQ sl w q1 q2 := by
  rw [adjQ_eq, adjQ_eq, adjPre_map, adjTail_map sl hS]

theorem cnaQ_map (sl : List Slot) (hS : SymSlots sl) (w q1 q2 : ℕ) :
    cnaQ (sl.map flipS) w q1 q2 = cnaQ sl w q1 q2 := by
  unfold cnaQ
  rw [adjQ_map sl hS, is3_map, is3_map, slotOf_map, slotOf_map]

theorem runBnd_map (sl : List Slot) (hS : SymSlots sl) (w i r : ℕ) :
    runBnd (sl.map flipS) w i r = runBnd sl w i r := by
  simp only [runBnd, is3_map, cnaQ_map sl hS]

theorem runKill_map (sl : List Slot) (hS : SymSlots sl) (w i r : ℕ) :
    runKill (sl.map flipS) w i r = runKill sl w i r := by
  unfold runKill
  rw [runBnd_map sl hS]

theorem objPos_map (sl : List Slot) (o : ℕ × ℕ × ℕ × ℕ) : objPos (sl.map flipS) o = objPos sl o := by
  simp only [objPos, slotOf_map]

theorem objVal_map (sl : List Slot) (hS : SymSlots sl) (w : ℕ) (o : ℕ × ℕ × ℕ × ℕ) :
    objVal (sl.map flipS) w o = objVal sl w o := by
  simp only [objVal, runBnd_map sl hS, List.length_map, slotGet_map, flipS]

theorem objVal_map' (sl : List Slot) (hS : SymSlots sl) (w : ℕ) : objVal (sl.map flipS) w = objVal sl w :=
  funext (objVal_map sl hS w)

theorem objPos_map' (sl : List Slot) : objPos (sl.map flipS) = objPos sl :=
  funext (objPos_map sl)

theorem famKill_map (sl : List Slot) (hS : SymSlots sl) (w : ℕ) (obs : List ℕ) :
    famKill (sl.map flipS) w obs = famKill sl w obs := by
  simp only [famKill, objPos_map sl, objVal_map' sl hS w, cnaQ_map sl hS]

/-- `maxKill` reads only the slot `s`. -/
theorem maxKill_slot (sl : List Slot) (w s pid : ℕ) : maxKill sl w s pid =
    (decide (s < sl.length) && decide (pid < (maxPats (slotGet sl s).c).length) &&
      ((maxPats (slotGet sl s).c).getD pid []).all fun e =>
        getW w (if (slotGet sl s).o then ((slotGet sl s).p + e.1 + 9) % 17
          else ((slotGet sl s).p + (slotGet sl s).L + 24 - e.1) % 17) == e.2) := rfl

theorem getD_mem_of_lt {α : Type} (l : List (List α)) (i : ℕ) (h : i < l.length) : l.getD i [] ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

/-- The MAX test of one slot does not depend on the orientation (class of `symCls` or not palindromic). -/
theorem maxKill_slot_iff (c : ℕ) (o : Bool) (p L w : ℕ) (hL : L = (chainOf c).length)
    (hsym : palin c = true → c ∈ symCls) :
    (∃ pid, (decide (pid < (maxPats c).length) && ((maxPats c).getD pid []).all fun e =>
        getW w (if (palin c || o) then (p + e.1 + 9) % 17 else (p + L + 24 - e.1) % 17) == e.2) = true) ↔
    (∃ pid, (decide (pid < (maxPats c).length) && ((maxPats c).getD pid []).all fun e =>
        getW w (if o then (p + e.1 + 9) % 17 else (p + L + 24 - e.1) % 17) == e.2) = true) := by
  cases hpc : palin c
  · rfl
  · cases o
    · have hc : c ∈ symCls := hsym hpc
      show (∃ pid, (decide (pid < (maxPats c).length) &&
          ((maxPats c).getD pid []).all (fun e => getW w ((p + e.1 + 9) % 17) == e.2)) = true) ↔
        (∃ pid, (decide (pid < (maxPats c).length) &&
          ((maxPats c).getD pid []).all (fun e => getW w ((p + L + 24 - e.1) % 17) == e.2)) = true)
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨pid, hpid, hall⟩
        obtain ⟨pid', hpid', hsub⟩ := maxPats_mir c hc pid hpid
        refine ⟨pid', hpid', fun e he => ?_⟩
        obtain ⟨e0, he0, rfl⟩ := hsub e he
        have hle := maxPats_le c hc _ (getD_mem_of_lt (maxPats c) pid hpid) e0 he0
        dsimp only
        rw [← hall e0 he0]
        congr 1
        omega
      · rintro ⟨pid, hpid, hall⟩
        obtain ⟨pid', hpid', hsub⟩ := maxPats_mir c hc pid hpid
        refine ⟨pid', hpid', fun e he => ?_⟩
        obtain ⟨e0, he0, rfl⟩ := hsub e he
        have hle := maxPats_le c hc _ (getD_mem_of_lt (maxPats c) pid hpid) e0 he0
        dsimp only
        rw [← hall e0 he0]
        congr 1
        omega
    · rfl

/-- **MAX after `flipS`**: some pattern fires at slot `s` after the change if and only if some pattern fires at slot
`s` before it. -/
theorem maxKill_map_iff (sl : List Slot) (hS : SymSlots sl) (w s : ℕ) :
    (∃ pid, maxKill (sl.map flipS) w s pid = true) ↔ (∃ pid, maxKill sl w s pid = true) := by
  simp only [maxKill_slot, List.length_map, slotGet_map]
  by_cases hs : s < sl.length
  · have hmem : slotGet sl s ∈ sl := by
      unfold slotGet
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]
      exact List.getElem_mem hs
    obtain ⟨hL, hsym⟩ := hS _ hmem
    revert hL hsym
    generalize slotGet sl s = x
    obtain ⟨c, o, p, L⟩ := x
    intro hL hsym
    dsimp only at hL hsym
    simp only [flipS, decide_eq_true hs, Bool.true_and]
    exact maxKill_slot_iff c o p L w hL hsym
  · constructor <;> rintro ⟨pid, h⟩ <;> simp [hs] at h

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Arr17C.symSlots_of
#print axioms Erdos64.Planar.Top.R10F.Arr17C.adjTail_map
#print axioms Erdos64.Planar.Top.R10F.Arr17C.adjQ_map
#print axioms Erdos64.Planar.Top.R10F.Arr17C.cnaQ_map
#print axioms Erdos64.Planar.Top.R10F.Arr17C.runKill_map
#print axioms Erdos64.Planar.Top.R10F.Arr17C.famKill_map
#print axioms Erdos64.Planar.Top.R10F.Arr17C.maxKill_slot_iff
#print axioms Erdos64.Planar.Top.R10F.Arr17C.maxKill_map_iff
