/-
Erdős Problem 64 for cubic planar graphs: the tree walk of the size-17 certificates, part A (agent R10F, 2026-12-11;
second version: the first, `R10FWalk17A`, failed in `slots_chain`, `runBndG_congr` and `famKillG_vals`).
The layout of the template of a valid arrangement (gap positions of the template have the value 1, slot positions are
chain positions, the digits from 17 on are 0), and the monotonicity of the kill checks: a check that passes on a task
word passes on every word that extends it (`Extends`) with the same `is3` values.
-/
module

public import Erdos64.Planar.Top.R10FMir17C2
public import Erdos64.Planar.Top.T54M22FamN

/-!
# Tree walk, part A: layout and monotonicity

* `span`, `span_eq`, `validArr_more`: the slots of a valid arrangement fill the 17 positions.
* `build_gaps`, `slot_pos_tpl`, `getW_build_big`: the layout of the template.
* `Extends`, `extends_of_ext`, `word_tpl`, `is3_task`.
* `ok_congr`, `pruned_mono`, `runBnd_mono`, `runKill_mono`, `objVal_mono`, `famKill_mono`, `maxKill_mono`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open Erdos64.Planar.Top.R10F.Arr17K

/-! ### Sums -/

/-- The span of the slots: chain lengths plus gap lengths. -/
def span : List ℕ → List ℕ → ℕ
  | c :: cs, g :: gs => (chainOf c).length + g + span cs gs
  | _, _ => 0

theorem foldl_chain_acc : ∀ (cs : List ℕ) (acc : ℕ),
    cs.foldl (fun s c => s + (chainOf c).length) acc = acc + cs.foldl (fun s c => s + (chainOf c).length) 0
  | [], acc => by simp
  | c :: cs, acc => by
    rw [List.foldl_cons, List.foldl_cons, foldl_chain_acc cs (acc + (chainOf c).length),
      foldl_chain_acc cs (0 + (chainOf c).length)]
    omega

theorem foldl_add_acc : ∀ (gs : List ℕ) (acc : ℕ), gs.foldl (· + ·) acc = acc + gs.foldl (· + ·) 0
  | [], acc => by simp
  | g :: gs, acc => by
    rw [List.foldl_cons, List.foldl_cons, foldl_add_acc gs (acc + g), foldl_add_acc gs (0 + g)]
    omega

theorem span_eq : ∀ (cs gs : List ℕ), cs.length = gs.length →
    span cs gs = cs.foldl (fun s c => s + (chainOf c).length) 0 + gs.foldl (· + ·) 0
  | [], [], _ => rfl
  | c :: cs, g :: gs, h => by
    have ih := span_eq cs gs (by simpa using h)
    show (chainOf c).length + g + span cs gs = _
    rw [List.foldl_cons, List.foldl_cons, foldl_chain_acc cs (0 + (chainOf c).length), foldl_add_acc gs (0 + g), ih]
    omega
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)

/-- The parts of `validArr` that the tree walk uses (in addition to `validArr_spec`). -/
theorem validArr_more {p : List ℕ} {a : Arr} (h : validArr p a = true) :
    a.cls.foldl (fun s c => s + (chainOf c).length) 0 + a.gl.foldl (· + ·) 0 = 17 ∧ a.word < 2 ^ 68 ∧
      (build a.cls a.ori a.gl).cons.all (fun c => c.ok a.word) = true := by
  simp only [validArr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, h6⟩, h7⟩, -⟩, h9⟩ := h
  exact ⟨h6, h7, h9⟩

theorem span_valid {p : List ℕ} {a : Arr} (h : validArr p a = true) : span a.cls a.gl = 17 := by
  obtain ⟨-, hlg, -, -⟩ := validArr_spec h
  rw [span_eq a.cls a.gl hlg]
  exact (validArr_more h).1

/-! ### Layout of a template -/

theorem buildAux_gaps : ∀ (cs : List ℕ) (os : List Bool) (gs : List ℕ) (p w : ℕ) (gp : List ℕ)
    (cons : List ACon), p + span cs gs ≤ 17 →
    ∀ h ∈ (buildAux cs os gs p w gp cons).gaps, h ∈ gp ∨ (p ≤ h ∧ h < 17 ∧ chainAt cs os gs p h = none)
  | c :: cs, o :: os, g :: gs, p, w, gp, cons, hsp => by
    intro h hh
    have hsp' : p + ((chainOf c).length + g + span cs gs) ≤ 17 := hsp
    rcases buildAux_gaps cs os gs (p + (chainOf c).length + g)
        (writeChain o p (chainOf c).length (chainOf c) 0 w)
        (gp ++ (List.range g).map (fun j => (p + (chainOf c).length + j) % 17)) (cons ++ clusterCons c o p)
        (by omega) h hh with hin | ⟨h1, h2, h3⟩
    · rcases List.mem_append.1 hin with hgp | hnew
      · exact Or.inl hgp
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hnew
        have hjr := List.mem_range.1 hj
        have hlt : p + (chainOf c).length + j < 17 := by omega
        right
        rw [Nat.mod_eq_of_lt hlt]
        refine ⟨by omega, hlt, ?_⟩
        rw [chainAt, if_neg (show ¬(p ≤ p + (chainOf c).length + j ∧
            p + (chainOf c).length + j < p + (chainOf c).length) by omega),
          chainAt_lt cs os gs (p + (chainOf c).length + g) (p + (chainOf c).length + j) (by omega)]
    · right
      refine ⟨by omega, h2, ?_⟩
      rw [chainAt, if_neg (show ¬(p ≤ h ∧ h < p + (chainOf c).length) by omega), h3]
  | [], _, _, _, _, _, _, _ => fun _ hh => Or.inl hh
  | _ :: _, [], _, _, _, _, _, _ => fun _ hh => Or.inl hh
  | _ :: _, _ :: _, [], _, _, _, _, _ => fun _ hh => Or.inl hh

/-- **The gap positions of a template** are below 17 and have the value 1 in the template word. -/
theorem build_gaps (order : List ℕ) (o : List Bool) (gl : List ℕ) (hsp : span order gl ≤ 17) :
    ∀ h ∈ (build order o gl).gaps, h < 17 ∧ getW (build order o gl).w h = 1 := by
  intro h hh
  rcases buildAux_gaps order o gl 0 w0 [] [] (by omega) h hh with hin | ⟨-, h2, h3⟩
  · cases hin
  · refine ⟨h2, ?_⟩
    have e := getW_build order o gl h h2
    rw [h3] at e
    exact e

theorem slots_chain : ∀ (cs : List ℕ) (os : List Bool) (gs : List ℕ) (p : ℕ), p + span cs gs ≤ 17 →
    ∀ x ∈ slots cs os gs p, ∀ q, x.p ≤ q → q < x.p + x.L → q < 17 ∧ chainAt cs os gs p q ≠ none
  | c :: cs, o :: os, g :: gs, p, hsp => by
    intro x hx q h1 h2
    have hsp' : p + ((chainOf c).length + g + span cs gs) ≤ 17 := hsp
    change x ∈ (⟨c, o, p, (chainOf c).length⟩ : Slot) :: slots cs os gs (p + (chainOf c).length + g) at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · change p ≤ q at h1
      change q < p + (chainOf c).length at h2
      refine ⟨by omega, ?_⟩
      rw [chainAt, if_pos ⟨h1, h2⟩]
      exact Option.some_ne_none _
    · obtain ⟨hq, hne⟩ := slots_chain cs os gs _ (by omega) x hx q h1 h2
      refine ⟨hq, ?_⟩
      rw [chainAt]
      by_cases hq' : p ≤ q ∧ q < p + (chainOf c).length
      · rw [if_pos hq']
        exact Option.some_ne_none _
      · rw [if_neg hq']
        exact hne
  | [], _, _, _, _ => fun x hx => absurd hx List.not_mem_nil
  | _ :: _, [], _, _, _ => fun x hx => absurd hx List.not_mem_nil
  | _ :: _, _ :: _, [], _, _ => fun x hx => absurd hx List.not_mem_nil

theorem chainAt_ge3 : ∀ (cs : List ℕ) (os : List Bool) (gs : List ℕ) (p q v : ℕ),
    chainAt cs os gs p q = some v → 3 ≤ v
  | c :: cs, o :: os, g :: gs, p, q, v, h => by
    rw [chainAt] at h
    by_cases hq : p ≤ q ∧ q < p + (chainOf c).length
    · rw [if_pos hq] at h
      rw [← Option.some.inj h]
      apply chainOf_getD_ge3
      split <;> omega
    · rw [if_neg hq] at h
      exact chainAt_ge3 cs os gs _ q v h
  | [], os, gs, p, q, v, h => by
    have e : chainAt [] os gs p q = none := rfl
    rw [e] at h
    cases h
  | c :: cs, [], gs, p, q, v, h => by
    have e : chainAt (c :: cs) [] gs p q = none := rfl
    rw [e] at h
    cases h
  | c :: cs, o :: os, [], p, q, v, h => by
    have e : chainAt (c :: cs) (o :: os) [] p q = none := rfl
    rw [e] at h
    cases h

theorem chainAt_lt17 : ∀ (cs : List ℕ) (os : List Bool) (gs : List ℕ) (p q v : ℕ),
    p + span cs gs ≤ 17 → chainAt cs os gs p q = some v → q < 17
  | c :: cs, o :: os, g :: gs, p, q, v, hsp, h => by
    have hsp' : p + ((chainOf c).length + g + span cs gs) ≤ 17 := hsp
    rw [chainAt] at h
    by_cases hq : p ≤ q ∧ q < p + (chainOf c).length
    · omega
    · rw [if_neg hq] at h
      exact chainAt_lt17 cs os gs _ q v (by omega) h
  | [], os, gs, p, q, v, _, h => by
    have e : chainAt [] os gs p q = none := rfl
    rw [e] at h
    cases h
  | c :: cs, [], gs, p, q, v, _, h => by
    have e : chainAt (c :: cs) [] gs p q = none := rfl
    rw [e] at h
    cases h
  | c :: cs, o :: os, [], p, q, v, _, h => by
    have e : chainAt (c :: cs) (o :: os) [] p q = none := rfl
    rw [e] at h
    cases h

theorem w0_lt : w0 < 2 ^ 68 := by
  decide +kernel

theorem getW_big (w q : ℕ) (hw : w < 2 ^ 68) (hq : 17 ≤ q) : getW w q = 0 := by
  have h : w >>> (4 * q) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_eq_of_lt
    calc w < 2 ^ 68 := hw
      _ ≤ 2 ^ (4 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
  show (w >>> (4 * q)) &&& 15 = 0
  rw [h, Nat.zero_and]

/-- The digits of the template word from 17 on are 0. -/
theorem getW_build_big (order : List ℕ) (o : List Bool) (gl : List ℕ) (hsp : span order gl ≤ 17) (q : ℕ)
    (hq : 17 ≤ q) : getW (build order o gl).w q = 0 := by
  show getW (buildAux order o gl 0 w0 [] []).w q = 0
  rw [getW_buildAux]
  cases hc : chainAt order o gl 0 q with
  | none => exact getW_big w0 q w0_lt hq
  | some v => exact absurd (chainAt_lt17 order o gl 0 q v (by omega) hc) (by omega)

/-- A position of a slot is a chain position of the template. -/
theorem slot_pos_tpl (order : List ℕ) (o : List Bool) (gl : List ℕ) (hsp : span order gl ≤ 17) (q : ℕ)
    (h : slotOf (slots order o gl 0) q ≠ 0) : q < 17 ∧ getW (build order o gl).w q ≠ 1 := by
  obtain ⟨-, hmem, h1, h2⟩ := slotOf_spec _ q h
  obtain ⟨hq, hne⟩ := slots_chain order o gl 0 (by omega) _ hmem q h1 h2
  refine ⟨hq, ?_⟩
  rw [getW_build order o gl q hq]
  cases hc : chainAt order o gl 0 q with
  | none => exact absurd hc hne
  | some v =>
    have h3 := chainAt_ge3 order o gl 0 q v hc
    show v ≠ 1
    omega

/-! ### Words -/

/-- `w'` extends `w`: every assigned digit of `w` (value not 1) is the digit of `w'`. -/
def Extends (w w' : ℕ) : Prop := ∀ q, getW w q ≠ 1 → getW w' q = getW w q

/-- The word of a valid arrangement agrees with its template at every assigned digit of the template. -/
theorem word_tpl {p : List ℕ} {a : Arr} (hv : validArr p a = true) :
    ∀ q, getW (build a.cls a.ori a.gl).w q ≠ 1 → getW a.word q = getW (build a.cls a.ori a.gl).w q := by
  obtain ⟨-, -, -, hch⟩ := validArr_spec hv
  have hw68 := (validArr_more hv).2.1
  have hsp := span_valid hv
  intro q hq
  by_cases h17 : q < 17
  · exact hch q h17 hq
  · rw [getW_build_big a.cls a.ori a.gl (by omega) q (by omega), getW_big a.word q hw68 (by omega)]

/-- A valid arrangement that extends a task word (`Ext`) extends it at every digit. -/
theorem extends_of_ext {order : List ℕ} {o : List Bool} {gl : List ℕ} {w : ℕ} {p : List ℕ} {a : Arr}
    (hv : validArr p a = true) (he : Ext order o gl w a)
    (hw : ∀ q, getW (build order o gl).w q ≠ 1 → getW w q = getW (build order o gl).w q) : Extends w a.word := by
  obtain ⟨hc, ho, hg, hx⟩ := he
  subst hc ho hg
  have hw68 := (validArr_more hv).2.1
  have hsp := span_valid hv
  intro q hq
  by_cases h17 : q < 17
  · exact hx q h17 hq
  · have ht := getW_build_big a.cls a.ori a.gl (by omega) q (by omega)
    have hw0 := hw q (by rw [ht]; decide)
    rw [ht] at hw0
    rw [hw0, getW_big a.word q hw68 (by omega)]

/-- Two words that agree with the template at its assigned digits have the same `is3` values. -/
theorem is3_task (order : List ℕ) (o : List Bool) (gl : List ℕ) (hsp : span order gl ≤ 17) (w w' : ℕ)
    (hw : ∀ q, getW (build order o gl).w q ≠ 1 → getW w q = getW (build order o gl).w q)
    (hw' : ∀ q, getW (build order o gl).w q ≠ 1 → getW w' q = getW (build order o gl).w q) :
    ∀ q, is3 (slots order o gl 0) w q = is3 (slots order o gl 0) w' q := by
  intro q
  unfold is3
  by_cases h : slotOf (slots order o gl 0) q = 0
  · simp [h]
  · obtain ⟨-, hne⟩ := slot_pos_tpl order o gl hsp q h
    rw [hw q hne, hw' q hne]

theorem known_ext {w w' q : ℕ} (he : Extends w w') (h : known w q = true) :
    known w' q = true ∧ getW w' q = getW w q := by
  have hne : getW w q ≠ 1 := by
    intro h1
    simp [known, h1] at h
  have e := he q hne
  exact ⟨by rw [known, e]; exact h, e⟩

/-! ### Constraints -/

theorem ok_congr (c : ACon) (w w' : ℕ) (h : ∀ q ∈ c.pos, getW w' q = getW w q) : c.ok w' = c.ok w := by
  cases c with
  | pair a b =>
    have ha := h a (by simp [ACon.pos])
    have hb := h b (by simp [ACon.pos])
    simp only [ACon.ok, ha, hb]
  | rb a m b =>
    have ha := h a (by simp [ACon.pos])
    have hm := h m (by simp [ACon.pos])
    have hb := h b (by simp [ACon.pos])
    simp only [ACon.ok, ha, hm, hb]
  | tri a b s =>
    have ha := h a (by simp [ACon.pos])
    have hb := h b (by simp [ACon.pos])
    simp only [ACon.ok, ha, hb]
  | arc e s =>
    have he := h e (by simp [ACon.pos])
    simp only [ACon.ok, he]
  | fl1 a b k =>
    have ha := h a (by simp [ACon.pos])
    have hb := h b (by simp [ACon.pos])
    simp only [ACon.ok, ha, hb]
  | fl2 e k =>
    have he := h e (by simp [ACon.pos])
    simp only [ACon.ok, he]

/-- A pruned child: some constraint fails on every word that extends the task word. -/
theorem pruned_mono (cons : List ACon) (w w' g : ℕ) (he : Extends w w') (h : pruned cons w g = true) :
    ∃ c ∈ cons, c.ok w' = false := by
  unfold pruned at h
  rw [List.any_eq_true] at h
  obtain ⟨c, hc, hcc⟩ := h
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hcc
  obtain ⟨⟨-, hall⟩, hok⟩ := hcc
  refine ⟨c, hc, ?_⟩
  rw [ok_congr c w w' (fun q hq => he q (hall q hq)), hok]

/-! ### RUN -/

theorem adjQ_w (sl : List Slot) (w w' q1 q2 : ℕ) (h3 : ∀ q, is3 sl w q = is3 sl w' q) :
    adjQ sl w q1 q2 = adjQ sl w' q1 q2 := by
  rw [adjQ_eq, adjQ_eq]
  unfold adjPre
  rw [h3, h3]

theorem cnaQ_mono (sl : List Slot) (w w' q1 q2 : ℕ) (he : Extends w w') (h3 : ∀ q, is3 sl w q = is3 sl w' q)
    (h : cnaQ sl w q1 q2 = true) : cnaQ sl w' q1 q2 = true := by
  unfold cnaQ at h ⊢
  rw [← adjQ_w sl w w' q1 q2 h3, ← h3, ← h3]
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  obtain ⟨⟨hne, hadj⟩, hdis⟩ := h
  refine ⟨⟨hne, hadj⟩, ?_⟩
  rcases hdis with ((h1 | h2) | hk) | hs
  · exact Or.inl (Or.inl (Or.inl h1))
  · exact Or.inl (Or.inl (Or.inr h2))
  · left
    right
    obtain ⟨⟨k1, k2⟩, hu⟩ := hk
    obtain ⟨k1', e1⟩ := known_ext he k1
    obtain ⟨k2', e2⟩ := known_ext he k2
    rw [e1, e2]
    exact ⟨⟨k1', k2'⟩, hu⟩
  · exact Or.inr hs

theorem cnaQ_eq_known (sl : List Slot) (w w' x y : ℕ) (he : Extends w w') (h3 : ∀ q, is3 sl w q = is3 sl w' q)
    (hx : known w x = true) (hy : known w y = true) : cnaQ sl w' x y = cnaQ sl w x y := by
  obtain ⟨hx', ex⟩ := known_ext he hx
  obtain ⟨hy', ey⟩ := known_ext he hy
  unfold cnaQ
  rw [← adjQ_w sl w w' x y h3, ← h3 x, ← h3 y, hx', hy', hx, hy, ex, ey]

/-- `runBnd` with its word-dependent parts as parameters. -/
def runBndG (kn i3 : ℕ → Bool) (cn : ℕ → ℕ → Bool) (gw : ℕ → ℕ) (i r : ℕ) : Option ℕ :=
  let pos := (List.range r).map fun k => (i + k) % 17
  if r < 2 || 15 < r || !(pos.all kn) then none
  else if !((List.range r).all fun a => (List.range r).all fun b =>
      if a + 2 ≤ b then (b == a + 2 && i3 (pos.getD (a + 1) 0)) || cn (pos.getD a 0) (pos.getD b 0)
      else true) then none
  else
    let inner3 := ((List.range r).filter fun k => 1 ≤ k && k + 1 < r && i3 (pos.getD k 0)).length
    some (pos.foldl (fun s q => s + gw q) 0 - 2 * (r - 1) - 2 * inner3)

theorem runBnd_G (sl : List Slot) (w i r : ℕ) :
    runBnd sl w i r = runBndG (known w) (is3 sl w) (cnaQ sl w) (getW w) i r := rfl

theorem getD_mem_nat (l : List ℕ) (a : ℕ) (h : a < l.length) : l.getD a 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem foldl_congr' (l : List ℕ) (f g : ℕ → ℕ → ℕ) (init : ℕ) (h : ∀ x ∈ l, ∀ acc, f acc x = g acc x) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, h x List.mem_cons_self init]
    exact ih (g init x) (fun y hy acc => h y (List.mem_cons_of_mem _ hy) acc)

theorem runBndG_congr (kn kn' i3 : ℕ → Bool) (cn cn' : ℕ → ℕ → Bool) (gw gw' : ℕ → ℕ) (i r : ℕ)
    (hkn : ∀ q ∈ (List.range r).map (fun k => (i + k) % 17), kn' q = kn q)
    (hcn : ∀ x ∈ (List.range r).map (fun k => (i + k) % 17), ∀ y ∈ (List.range r).map (fun k => (i + k) % 17),
      cn' x y = cn x y)
    (hgw : ∀ q ∈ (List.range r).map (fun k => (i + k) % 17), gw' q = gw q) :
    runBndG kn' i3 cn' gw' i r = runBndG kn i3 cn gw i r := by
  have hlen : ((List.range r).map (fun k => (i + k) % 17)).length = r := by simp
  have e1 : ((List.range r).map fun k => (i + k) % 17).all kn' =
      ((List.range r).map fun k => (i + k) % 17).all kn := all_congr' hkn
  have e2 : ((List.range r).all fun a => (List.range r).all fun b =>
      if a + 2 ≤ b then (b == a + 2 && i3 (((List.range r).map fun k => (i + k) % 17).getD (a + 1) 0)) ||
        cn' (((List.range r).map fun k => (i + k) % 17).getD a 0) (((List.range r).map fun k => (i + k) % 17).getD b 0)
      else true) = ((List.range r).all fun a => (List.range r).all fun b =>
      if a + 2 ≤ b then (b == a + 2 && i3 (((List.range r).map fun k => (i + k) % 17).getD (a + 1) 0)) ||
        cn (((List.range r).map fun k => (i + k) % 17).getD a 0) (((List.range r).map fun k => (i + k) % 17).getD b 0)
      else true) := by
    apply all_congr'
    intro a ha
    apply all_congr'
    intro b hb
    rw [hcn _ (getD_mem_nat _ a (by rw [hlen]; exact List.mem_range.1 ha)) _
      (getD_mem_nat _ b (by rw [hlen]; exact List.mem_range.1 hb))]
  have e3 : ((List.range r).map fun k => (i + k) % 17).foldl (fun s q => s + gw' q) 0 =
      ((List.range r).map fun k => (i + k) % 17).foldl (fun s q => s + gw q) 0 :=
    foldl_congr' _ _ _ 0 (fun x hx acc => by show acc + gw' x = acc + gw x; rw [hgw x hx])
  unfold runBndG
  dsimp only
  rw [e1, e2, e3]

theorem runBnd_mono (sl : List Slot) (w w' i r b : ℕ) (he : Extends w w') (h3 : ∀ q, is3 sl w q = is3 sl w' q)
    (h : runBnd sl w i r = some b) : runBnd sl w' i r = some b := by
  have hkn : ∀ q ∈ (List.range r).map (fun k => (i + k) % 17), known w q = true := by
    obtain ⟨-, -, hk, -, -⟩ := T54M.runBnd_facts h
    intro q hq
    obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hq
    exact hk k (List.mem_range.1 hk')
  have h3' : is3 sl w' = is3 sl w := funext fun q => (h3 q).symm
  rw [runBnd_G] at h ⊢
  rw [h3', runBndG_congr (known w) (known w') (is3 sl w) (cnaQ sl w) (cnaQ sl w') (getW w) (getW w') i r
    (fun q hq => by rw [(known_ext he (hkn q hq)).1, hkn q hq])
    (fun x hx y hy => cnaQ_eq_known sl w w' x y he h3 (hkn x hx) (hkn y hy))
    (fun q hq => (known_ext he (hkn q hq)).2)]
  exact h

theorem runKill_mono (sl : List Slot) (w w' i r : ℕ) (he : Extends w w') (h3 : ∀ q, is3 sl w q = is3 sl w' q)
    (h : runKill sl w i r = true) : runKill sl w' i r = true := by
  unfold runKill at h ⊢
  cases hb : runBnd sl w i r with
  | none =>
    rw [hb] at h
    cases h
  | some b =>
    rw [hb] at h
    rw [runBnd_mono sl w w' i r b he h3 hb]
    exact h

/-! ### FAM -/

theorem objVal_mono (sl : List Slot) (w w' : ℕ) (o : ℕ × ℕ × ℕ × ℕ) (v : ℕ) (he : Extends w w')
    (h3 : ∀ q, is3 sl w q = is3 sl w' q) (h : objVal sl w o = some v) : objVal sl w' o = some v := by
  unfold objVal at h ⊢
  by_cases k0 : (o.1 == 0) = true
  · rw [if_pos k0] at h ⊢
    by_cases hk : known w o.2.1 = true
    · rw [if_pos hk] at h
      obtain ⟨hk', e⟩ := known_ext he hk
      rw [if_pos hk', e]
      exact h
    · rw [if_neg hk] at h
      cases h
  · rw [if_neg k0] at h ⊢
    by_cases k1 : (o.1 == 1) = true
    · rw [if_pos k1] at h ⊢
      cases hb : runBnd sl w o.2.1 o.2.2.1 with
      | none =>
        rw [hb] at h
        cases h
      | some bd =>
        rw [hb] at h
        rw [runBnd_mono sl w w' _ _ bd he h3 hb]
        exact h
    · rw [if_neg k1] at h ⊢
      exact h

/-- `famKill` with its word-dependent parts as parameters. -/
def famKillG (os : List (ℕ × ℕ × ℕ × ℕ)) (vals : List (Option ℕ)) (pos : ℕ × ℕ × ℕ × ℕ → List ℕ)
    (cn : ℕ → ℕ → Bool) : Bool :=
  let tot := vals.foldl (fun s x => s + x.getD 0) 0
  !(vals.any Option.isNone) && (tot == 15 || tot == 47) &&
  (List.range os.length).all fun x => (List.range os.length).all fun y =>
    if x < y then
      (pos (os.getD x (0, 0, 0, 0))).all fun p => (pos (os.getD y (0, 0, 0, 0))).all fun q =>
        p != q && (q + 17 - p) % 17 != 1 && (q + 17 - p) % 17 != 16 && cn p q
    else true

theorem famKill_G (sl : List Slot) (w : ℕ) (obs : List ℕ) :
    famKill sl w obs = famKillG (chunks4 obs) ((chunks4 obs).map (objVal sl w)) (objPos sl) (cnaQ sl w) := rfl

theorem famKillG_mono (os : List (ℕ × ℕ × ℕ × ℕ)) (vals : List (Option ℕ)) (pos : ℕ × ℕ × ℕ × ℕ → List ℕ)
    (cn cn' : ℕ → ℕ → Bool) (hc : ∀ p q, cn p q = true → cn' p q = true)
    (h : famKillG os vals pos cn = true) : famKillG os vals pos cn' = true := by
  simp only [famKillG, Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨h1, h2⟩, fun x hx y hy => ?_⟩
  have h4 := h3 x hx y hy
  by_cases hxy : x < y
  · rw [if_pos hxy] at h4 ⊢
    simp only [List.all_eq_true, Bool.and_eq_true] at h4 ⊢
    intro p hp q hq
    obtain ⟨hpq, hcn⟩ := h4 p hp q hq
    exact ⟨hpq, hc p q hcn⟩
  · rw [if_neg hxy]

theorem famKillG_vals (os : List (ℕ × ℕ × ℕ × ℕ)) (vals : List (Option ℕ)) (pos : ℕ × ℕ × ℕ × ℕ → List ℕ)
    (cn : ℕ → ℕ → Bool) (h : famKillG os vals pos cn = true) : ∀ x ∈ vals, ¬ x.isNone = true := by
  simp only [famKillG, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
  obtain ⟨⟨h1, -⟩, -⟩ := h
  exact fun x hx => h1 x hx

theorem map_congr' {α β : Type} (l : List α) (f g : α → β) (h : ∀ x ∈ l, f x = g x) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem famKill_mono (sl : List Slot) (w w' : ℕ) (obs : List ℕ) (he : Extends w w')
    (h3 : ∀ q, is3 sl w q = is3 sl w' q) (h : famKill sl w obs = true) : famKill sl w' obs = true := by
  rw [famKill_G] at h ⊢
  have hnone := famKillG_vals _ _ _ _ h
  have hv : (chunks4 obs).map (objVal sl w') = (chunks4 obs).map (objVal sl w) := by
    apply map_congr'
    intro o ho
    cases hval : objVal sl w o with
    | none =>
      have := hnone (objVal sl w o) (List.mem_map_of_mem ho)
      rw [hval] at this
      exact absurd rfl this
    | some v => exact objVal_mono sl w w' o v he h3 hval
  rw [hv]
  exact famKillG_mono _ _ _ _ _ (fun p q hpq => cnaQ_mono sl w w' p q he h3 hpq) h

/-! ### MAX -/

theorem maxPats_ne1 (c : ℕ) : ∀ P ∈ maxPats c, ∀ e ∈ P, e.2 ≠ 1 := by
  unfold maxPats
  split <;> decide

theorem maxKill_mono (sl : List Slot) (w w' s pid : ℕ) (he : Extends w w') (h : maxKill sl w s pid = true) :
    maxKill sl w' s pid = true := by
  rw [maxKill_slot] at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨h1, h2⟩, fun e he' => ?_⟩
  have h4 := h3 e he'
  have hne : e.2 ≠ 1 := maxPats_ne1 _ _ (getD_mem_of_lt _ _ (by simpa using h2)) e he'
  rw [← h4]
  exact he _ (by rw [h4]; exact hne)

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Arr17C.span_valid
#print axioms Erdos64.Planar.Top.R10F.Arr17C.build_gaps
#print axioms Erdos64.Planar.Top.R10F.Arr17C.slot_pos_tpl
#print axioms Erdos64.Planar.Top.R10F.Arr17C.getW_build_big
#print axioms Erdos64.Planar.Top.R10F.Arr17C.word_tpl
#print axioms Erdos64.Planar.Top.R10F.Arr17C.extends_of_ext
#print axioms Erdos64.Planar.Top.R10F.Arr17C.is3_task
#print axioms Erdos64.Planar.Top.R10F.Arr17C.pruned_mono
#print axioms Erdos64.Planar.Top.R10F.Arr17C.runKill_mono
#print axioms Erdos64.Planar.Top.R10F.Arr17C.famKill_mono
#print axioms Erdos64.Planar.Top.R10F.Arr17C.maxKill_mono
