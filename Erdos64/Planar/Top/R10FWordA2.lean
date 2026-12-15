/-
Erdős Problem 64 for cubic planar graphs: the template word of the size-17 arrangement model (agent R10F,
2026-12-10; second version of `R10FWordA`, whose `chainAt_some` failed: the split of the
`if` also split the orientation). Digit algebra of `getW`/`setW`, the digits that `writeChain` writes, and the digits of the template
word of `build` (`chainAt`: the chain value of the slot that contains the position, `1` at the other positions below
17). First part of the word realisation lemma WordAt.
-/
module

public import Erdos64.Planar.Top.R10FArrGen3

/-!
# The template word

* `getW_setW`: `getW (setW w p v) q = if q = p then v else getW w q` (`v < 16`).
* `getW_writeChain`: the digits that `writeChain` writes (forward or backward).
* `chainAt cs os gs p q`: the chain value at the position `q` of the slots `cs, os, gs` from the position `p`.
  `getW_build`: `getW (build order o gl).w q = (chainAt order o gl 0 q).getD 1` for `q < 17`.
* `spos cs gs s` (= `startOf` of `R10FArrReal`): the start of slot `s`. `chainAt_some`: a chain value comes from a slot
  `s` and an index `i` of its chain, at the position `spos s + i`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17K

/-! ### Digits -/

theorem testBit_15 (i : ℕ) : Nat.testBit 15 i = decide (i < 4) := by
  rw [show (15 : ℕ) = 2 ^ 4 - 1 by norm_num, Nat.testBit_two_pow_sub_one]

theorem testBit_getW (w p i : ℕ) :
    Nat.testBit (getW w p) i = (Nat.testBit w (4 * p + i) && decide (i < 4)) := by
  unfold getW
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_15]

theorem getW_lt (w p : ℕ) : getW w p < 16 := by
  unfold getW
  have h := Nat.and_lt_two_pow (w >>> (4 * p)) (show (15 : ℕ) < 2 ^ 4 by norm_num)
  simpa using h

/-- **Digit algebra.** -/
theorem getW_setW (w p q v : ℕ) (hv : v < 16) :
    getW (setW w p v) q = if q = p then v else getW w q := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hvb : ∀ j, 4 ≤ j → Nat.testBit v j = false := by
    intro j hj
    apply Nat.testBit_lt_two_pow
    have h16 : (16 : ℕ) ≤ 2 ^ j := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hj
      simpa using this
    omega
  rw [testBit_getW]
  by_cases hi : i < 4
  · have hd : decide (i < 4) = true := decide_eq_true hi
    rw [hd, Bool.and_true]
    unfold setW
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_xor, testBit_getW]
    by_cases hq : q = p
    · have e1 : 4 * q + i - 4 * p = i := by omega
      have e2 : decide (4 * q + i ≥ 4 * p) = true := decide_eq_true (by omega)
      have e0 : 4 * p + i = 4 * q + i := by omega
      rw [e1, e2, hd, e0, if_pos hq]
      generalize Nat.testBit w (4 * q + i) = A
      generalize Nat.testBit v i = B
      cases A <;> cases B <;> rfl
    · rw [if_neg hq, testBit_getW, hd]
      by_cases hlt : 4 * q + i < 4 * p
      · have e2 : decide (4 * q + i ≥ 4 * p) = false := decide_eq_false (by omega)
        rw [e2]
        generalize Nat.testBit w (4 * q + i) = A
        cases A <;> rfl
      · have h4 : 4 ≤ 4 * q + i - 4 * p := by omega
        have e2 : decide (4 * q + i ≥ 4 * p) = true := decide_eq_true (by omega)
        have e3 : decide (4 * q + i - 4 * p < 4) = false := decide_eq_false (by omega)
        rw [e2, e3, hvb _ h4]
        generalize Nat.testBit w (4 * q + i) = A
        generalize Nat.testBit w (4 * p + (4 * q + i - 4 * p)) = B
        cases A <;> cases B <;> rfl
  · have hd : decide (i < 4) = false := decide_eq_false hi
    rw [hd, Bool.and_false]
    split_ifs with hq
    · exact (hvb i (by omega)).symm
    · rw [testBit_getW, hd, Bool.and_false]

/-! ### `writeChain` -/

/-- The position of the chain entry `j` of a slot at `p` of length `L` (forward or backward). -/
def wpos (o : Bool) (p L j : ℕ) : ℕ := if o then p + j else p + L - 1 - j

theorem writeChain_cons (o : Bool) (p L s : ℕ) (ss : List ℕ) (j w : ℕ) :
    writeChain o p L (s :: ss) j w = writeChain o p L ss (j + 1) (setW w (wpos o p L j) s) := rfl

theorem writeChain_off (o : Bool) (p L : ℕ) : ∀ (ss : List ℕ) (j w q : ℕ), (∀ x ∈ ss, x < 16) →
    (∀ i < ss.length, q ≠ wpos o p L (j + i)) → getW (writeChain o p L ss j w) q = getW w q
  | [], _, _, _, _, _ => rfl
  | s :: ss, j, w, q, hss, h => by
    rw [writeChain_cons, writeChain_off o p L ss (j + 1) (setW w (wpos o p L j) s) q
      (fun x hx => hss x (List.mem_cons.2 (Or.inr hx)))
      (fun i hi => by
        have h' := h (i + 1) (by simp only [List.length_cons]; omega)
        rwa [show j + (i + 1) = j + 1 + i by omega] at h')]
    have h0 : q ≠ wpos o p L j := by
      have h' := h 0 (by simp only [List.length_cons]; omega)
      rwa [Nat.add_zero] at h'
    rw [getW_setW _ _ _ _ (hss s (List.mem_cons.2 (Or.inl rfl))), if_neg h0]

theorem writeChain_on (o : Bool) (p L : ℕ) : ∀ (ss : List ℕ) (j w i : ℕ), (∀ x ∈ ss, x < 16) →
    j + ss.length ≤ L → i < ss.length → getW (writeChain o p L ss j w) (wpos o p L (j + i)) = ss.getD i 0
  | [], _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | s :: ss, j, w, 0, hss, hL, _ => by
    rw [writeChain_cons, writeChain_off o p L ss (j + 1) (setW w (wpos o p L j) s) (wpos o p L (j + 0))
      (fun x hx => hss x (List.mem_cons.2 (Or.inr hx)))
      (fun i hi => by
        simp only [List.length_cons] at hL
        cases o <;> simp [wpos] <;> omega)]
    rw [Nat.add_zero, getW_setW _ _ _ _ (hss s (List.mem_cons.2 (Or.inl rfl))), if_pos rfl]
    rfl
  | s :: ss, j, w, i + 1, hss, hL, hi => by
    rw [writeChain_cons, show j + (i + 1) = j + 1 + i by omega]
    exact writeChain_on o p L ss (j + 1) (setW w (wpos o p L j) s) i
      (fun x hx => hss x (List.mem_cons.2 (Or.inr hx)))
      (by simp only [List.length_cons] at hL; omega) (by simp only [List.length_cons] at hi; omega)

/-- **The digits of `writeChain`** (chain `ss` of length `L` from the position `p`). -/
theorem getW_writeChain (o : Bool) (p : ℕ) (ss : List ℕ) (w q : ℕ) (hss : ∀ x ∈ ss, x < 16) :
    getW (writeChain o p ss.length ss 0 w) q =
      if p ≤ q ∧ q < p + ss.length then ss.getD (if o then q - p else p + ss.length - 1 - q) 0
      else getW w q := by
  by_cases hq : p ≤ q ∧ q < p + ss.length
  · rw [if_pos hq]
    have hi : (if o then q - p else p + ss.length - 1 - q) < ss.length := by
      split <;> omega
    have h := writeChain_on o p ss.length ss 0 w _ hss (by omega) hi
    have e : wpos o p ss.length (0 + (if o then q - p else p + ss.length - 1 - q)) = q := by
      cases o <;> simp [wpos] <;> omega
    rw [e] at h
    exact h
  · rw [if_neg hq]
    apply writeChain_off o p ss.length ss 0 w q hss
    intro i hi
    cases o <;> simp [wpos] <;> omega

/-! ### The template word -/

/-- The chain values of the class codes are below 16. -/
theorem chainOf_lt (c x : ℕ) (hx : x ∈ chainOf c) : x < 16 := by
  unfold chainOf at hx
  split at hx <;> simp at hx <;> omega

/-- The chain values of the class codes are at least 3. -/
theorem chainOf_ge3 (c x : ℕ) (hx : x ∈ chainOf c) : 3 ≤ x := by
  unfold chainOf at hx
  split at hx <;> simp at hx <;> omega

/-- The chain value at the position `q` of the slots `cs, os, gs` from the position `p` (`none`: no slot). -/
def chainAt : List ℕ → List Bool → List ℕ → ℕ → ℕ → Option ℕ
  | c :: cs, o :: os, g :: gs, p, q =>
    if p ≤ q ∧ q < p + (chainOf c).length then
      some ((chainOf c).getD (if o then q - p else p + (chainOf c).length - 1 - q) 0)
    else chainAt cs os gs (p + (chainOf c).length + g) q
  | _, _, _, _, _ => none

theorem chainAt_lt : ∀ (cs : List ℕ) (os : List Bool) (gs : List ℕ) (p q : ℕ), q < p →
    chainAt cs os gs p q = none
  | c :: cs, o :: os, g :: gs, p, q, h => by
    rw [chainAt, if_neg (show ¬(p ≤ q ∧ q < p + (chainOf c).length) by omega)]
    exact chainAt_lt cs os gs (p + (chainOf c).length + g) q (by omega)
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | _ :: _, _ :: _, [], _, _, _ => rfl

theorem getW_buildAux : ∀ (cs : List ℕ) (os : List Bool) (gs : List ℕ) (p w : ℕ) (gp : List ℕ)
    (cons : List ACon) (q : ℕ), getW (buildAux cs os gs p w gp cons).w q = (chainAt cs os gs p q).getD (getW w q)
  | c :: cs, o :: os, g :: gs, p, w, gp, cons, q => by
    simp only [buildAux]
    rw [getW_buildAux cs os gs, getW_writeChain o p (chainOf c) w q (chainOf_lt c), chainAt]
    split_ifs with hq <;>
      first
      | (rw [chainAt_lt cs os gs (p + (chainOf c).length + g) q (by omega)]; rfl)
      | rfl
  | [], _, _, _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _, _, _ => rfl
  | _ :: _, _ :: _, [], _, _, _, _, _ => rfl

theorem getW_w0 : ∀ q < 17, getW w0 q = 1 := by
  decide +kernel

/-- **The template word**: the chain value of the slot at `q`, and `1` at the other positions below 17. -/
theorem getW_build (order : List ℕ) (o : List Bool) (gl : List ℕ) (q : ℕ) (hq : q < 17) :
    getW (build order o gl).w q = (chainAt order o gl 0 q).getD 1 := by
  show getW (buildAux order o gl 0 w0 [] []).w q = _
  rw [getW_buildAux, getW_w0 q hq]

/-! ### Slot positions -/

/-- The start of slot `s` (the `startOf` of `R10FArrReal`). -/
def spos (cs gs : List ℕ) (s : ℕ) : ℕ :=
  ((cs.zip gs).take s).foldl (fun acc cg => acc + (chainOf cg.1).length + cg.2) 0

theorem foldl_slot (xs : List (ℕ × ℕ)) (init : ℕ) :
    xs.foldl (fun acc cg => acc + (chainOf cg.1).length + cg.2) init =
      init + xs.foldl (fun acc cg => acc + (chainOf cg.1).length + cg.2) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    show xs.foldl _ (init + (chainOf x.1).length + x.2) = init + xs.foldl _ (0 + (chainOf x.1).length + x.2)
    rw [ih (init + (chainOf x.1).length + x.2), ih (0 + (chainOf x.1).length + x.2)]
    omega

theorem spos_zero (cs gs : List ℕ) : spos cs gs 0 = 0 := by
  simp [spos]

theorem spos_succ (c : ℕ) (cs : List ℕ) (g : ℕ) (gs : List ℕ) (s : ℕ) :
    spos (c :: cs) (g :: gs) (s + 1) = (chainOf c).length + g + spos cs gs s := by
  simp only [spos, List.zip_cons_cons, List.take_succ_cons, List.foldl_cons, Nat.zero_add]
  have h := foldl_slot ((cs.zip gs).take s) ((chainOf c).length + g)
  omega

/-- **A chain value comes from a slot**: slot `s`, index `i < |chain|`, position `p + spos s + i`. -/
theorem chainAt_some : ∀ (cs : List ℕ) (os : List Bool) (gs : List ℕ) (p q v : ℕ), chainAt cs os gs p q = some v →
    ∃ s i, s < cs.length ∧ s < os.length ∧ s < gs.length ∧ i < (chainOf (cs.getD s 99)).length ∧
      q = p + spos cs gs s + i ∧
      v = (chainOf (cs.getD s 99)).getD
        (if os.getD s true then i else (chainOf (cs.getD s 99)).length - 1 - i) 0
  | c :: cs, o :: os, g :: gs, p, q, v, h => by
    rw [chainAt] at h
    by_cases hq : p ≤ q ∧ q < p + (chainOf c).length
    · rw [if_pos hq] at h
      refine ⟨0, q - p, by simp, by simp, by simp, ?_, ?_, ?_⟩
      · show q - p < (chainOf c).length
        omega
      · rw [spos_zero]
        omega
      · show v = (chainOf c).getD (if o then q - p else (chainOf c).length - 1 - (q - p)) 0
        have e : p + (chainOf c).length - 1 - q = (chainOf c).length - 1 - (q - p) := by omega
        rw [← e]
        exact (Option.some.inj h).symm
    · rw [if_neg hq] at h
      obtain ⟨s, i, hs, hso, hsg, hi, hqs, hv⟩ := chainAt_some cs os gs _ q v h
      refine ⟨s + 1, i, by simp; omega, by simp; omega, by simp; omega, hi, ?_, hv⟩
      rw [spos_succ]
      omega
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

end Erdos64.Planar.Top.R10F.Arr17K

end

#print axioms Erdos64.Planar.Top.R10F.Arr17K.getW_setW
#print axioms Erdos64.Planar.Top.R10F.Arr17K.getW_writeChain
#print axioms Erdos64.Planar.Top.R10F.Arr17K.getW_build
#print axioms Erdos64.Planar.Top.R10F.Arr17K.spos_succ
#print axioms Erdos64.Planar.Top.R10F.Arr17K.chainAt_some
