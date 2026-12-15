/-
Erdős Problem 64 for cubic planar graphs: mirror normalisation at length 17, the arrangement side (agent R10F,
2026-12-11). The normalised orientation `oriN` (forward at every palindromic class), the slot map `flipS`, the
structure lemmas of `slots`, `slotGet`, `slotOf`, the finite symmetry facts of the classes of `symCls` (constraints,
type adjacency, MAX patterns), and the invariance of the template word and of `validArr`.
-/
module

public import Erdos64.Planar.Top.R10FWordB2

/-!
# Mirror normalisation: templates and slots

* `oriN cs os`: the orientation vector with `palin c || o` at each slot; `flipS`: the same on one slot.
* `slots_oriN`: the slots of the normalised orientation are the `flipS` images.
* `slotGet_map`, `slotOf_map`, `slotOf_spec`, `slots_mem`: slot structure.
* `symCls_tables`, `typeAdj_rev`, `maxPats_mir`, `maxPats_le`: finite facts (`decide`).
* `clusterCons_flip`, `chainAt_oriN`, `getW_build_oriN`, `build_cons_oriN`, `validArr_oriN`: the template of the
  normalised orientation has the same word digits and the same constraint outcomes, so `validArr` is unchanged.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F.Arr17C

open Erdos64.Planar.Top.R10F.Arr17K

/-! ### List helpers -/

theorem all_congr' {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons, List.all_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem any_congr' {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.any_cons, List.any_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem foldr_congr' {α β : Type} (f g : α → β → β) (b : β) (l : List α)
    (h : ∀ x ∈ l, ∀ acc, f x acc = g x acc) : l.foldr f b = l.foldr g b := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons, List.foldr_cons, ih (fun y hy acc => h y (List.mem_cons_of_mem _ hy) acc),
      h x List.mem_cons_self]

/-! ### The normalised orientation -/

/-- The orientation vector with the forward orientation at every palindromic class. -/
def oriN (cs : List ℕ) (os : List Bool) : List Bool := List.zipWith (fun c o => palin c || o) cs os

theorem oriN_length (cs : List ℕ) (os : List Bool) (h : cs.length = os.length) : (oriN cs os).length = os.length := by
  simp [oriN, List.length_zipWith, h]

theorem oriN_getD : ∀ (cs : List ℕ) (os : List Bool) (s : ℕ), s < cs.length → s < os.length →
    (oriN cs os).getD s true = (palin (cs.getD s 99) || os.getD s true)
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: cs, _ :: os, s + 1, h1, h2 => by
    have ih := oriN_getD cs os s (by simp at h1; omega) (by simp at h2; omega)
    simp only [oriN, List.zipWith_cons_cons, List.getD_cons_succ] at ih ⊢
    exact ih
  | [], _, _, h, _ => absurd h (by simp)
  | _ :: _, [], _, _, h => absurd h (by simp)

/-- A slot with the forward orientation for a palindromic class. -/
def flipS (x : Slot) : Slot := ⟨x.c, palin x.c || x.o, x.p, x.L⟩

theorem slots_oriN : ∀ (cs : List ℕ) (os : List Bool) (gs : List ℕ) (p : ℕ),
    slots cs (oriN cs os) gs p = (slots cs os gs p).map flipS
  | c :: cs, o :: os, g :: gs, p => by
    have ih := slots_oriN cs os gs (p + (chainOf c).length + g)
    show (⟨c, palin c || o, p, (chainOf c).length⟩ : Slot) :: slots cs (oriN cs os) gs (p + (chainOf c).length + g) =
      flipS ⟨c, o, p, (chainOf c).length⟩ :: (slots cs os gs (p + (chainOf c).length + g)).map flipS
    rw [ih]
    rfl
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | _ :: _, _ :: _, [], _ => rfl

/-- The slots of `slots`: chain length of the class, class from the list. -/
theorem slots_mem : ∀ (cs : List ℕ) (os : List Bool) (gs : List ℕ) (p : ℕ),
    ∀ x ∈ slots cs os gs p, x.L = (chainOf x.c).length ∧ x.c ∈ cs
  | c :: cs, o :: os, g :: gs, p => by
    intro x hx
    change x ∈ (⟨c, o, p, (chainOf c).length⟩ : Slot) :: slots cs os gs (p + (chainOf c).length + g) at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨rfl, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := slots_mem cs os gs _ x hx
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩
  | [], _, _, _ => fun x hx => absurd hx List.not_mem_nil
  | _ :: _, [], _, _ => fun x hx => absurd hx List.not_mem_nil
  | _ :: _, _ :: _, [], _ => fun x hx => absurd hx List.not_mem_nil

theorem slotGet_map (sl : List Slot) (i : ℕ) : slotGet (sl.map flipS) i = flipS (slotGet sl i) := by
  induction sl generalizing i with
  | nil =>
    show (⟨99, true, 0, 0⟩ : Slot) = ⟨99, palin 99 || true, 0, 0⟩
    rw [Bool.or_true]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem foldl_slotOf_map (q : ℕ) : ∀ (sl : List Slot) (rs : List ℕ) (acc : ℕ),
    ((sl.map flipS).zip rs).foldl (fun acc x => if x.1.p ≤ q && q < x.1.p + x.1.L then x.2 + 1 else acc) acc =
      (sl.zip rs).foldl (fun acc x => if x.1.p ≤ q && q < x.1.p + x.1.L then x.2 + 1 else acc) acc
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, r :: rs, acc => foldl_slotOf_map q xs rs (if x.p ≤ q && q < x.p + x.L then r + 1 else acc)

theorem slotOf_map (sl : List Slot) (q : ℕ) : slotOf (sl.map flipS) q = slotOf sl q := by
  unfold slotOf
  rw [List.length_map]
  exact foldl_slotOf_map q sl _ 0

/-- The fold of `slotOf`: the accumulator, or one plus the index of a slot that contains `q`. -/
theorem foldl_slotOf (q : ℕ) : ∀ (l : List (Slot × ℕ)) (acc : ℕ),
    l.foldl (fun acc x => if x.1.p ≤ q && q < x.1.p + x.1.L then x.2 + 1 else acc) acc = acc ∨
    ∃ x ∈ l, x.1.p ≤ q ∧ q < x.1.p + x.1.L ∧
      l.foldl (fun acc x => if x.1.p ≤ q && q < x.1.p + x.1.L then x.2 + 1 else acc) acc = x.2 + 1
  | [], _ => Or.inl rfl
  | x :: xs, acc => by
    rw [List.foldl_cons]
    by_cases hx : (x.1.p ≤ q && q < x.1.p + x.1.L) = true
    · rw [if_pos hx]
      have hx' : x.1.p ≤ q ∧ q < x.1.p + x.1.L := by simpa using hx
      rcases foldl_slotOf q xs (x.2 + 1) with h | ⟨y, hy, hy1, hy2, he⟩
      · exact Or.inr ⟨x, List.mem_cons_self, hx'.1, hx'.2, h⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hy1, hy2, he⟩
    · rw [if_neg hx]
      rcases foldl_slotOf q xs acc with h | ⟨y, hy, hy1, hy2, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hy1, hy2, he⟩

/-- **The slot of a position**: if `slotOf sl q ≠ 0`, the slot `slotOf sl q - 1` is a slot of `sl` that contains
`q`. -/
theorem slotOf_spec (sl : List Slot) (q : ℕ) (h : slotOf sl q ≠ 0) :
    slotOf sl q - 1 < sl.length ∧ slotGet sl (slotOf sl q - 1) ∈ sl ∧
      (slotGet sl (slotOf sl q - 1)).p ≤ q ∧
      q < (slotGet sl (slotOf sl q - 1)).p + (slotGet sl (slotOf sl q - 1)).L := by
  have hf := foldl_slotOf q (sl.zip (List.range sl.length)) 0
  change slotOf sl q = 0 ∨ ∃ x ∈ sl.zip (List.range sl.length), x.1.p ≤ q ∧ q < x.1.p + x.1.L ∧
    slotOf sl q = x.2 + 1 at hf
  rcases hf with h0 | ⟨x, hx, hx1, hx2, he⟩
  · exact absurd h0 h
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have hil : i < sl.length := by simp at hi; omega
    have e1 : (sl.zip (List.range sl.length))[i].1 = sl[i] := by simp [List.getElem_zip]
    have e2 : (sl.zip (List.range sl.length))[i].2 = i := by simp [List.getElem_zip]
    rw [e1] at hx1 hx2
    rw [e2] at he
    rw [he, Nat.add_sub_cancel]
    have hg : slotGet sl i = sl[i] := by
      unfold slotGet
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil]
      rfl
    rw [hg]
    exact ⟨hil, List.getElem_mem hil, hx1, hx2⟩

theorem is3_map (sl : List Slot) (w q : ℕ) : is3 (sl.map flipS) w q = is3 sl w q := by
  unfold is3
  rw [slotOf_map]

theorem endpair_map (sl : List Slot) (q1 q2 : ℕ) : endpair (sl.map flipS) q1 q2 = endpair sl q1 q2 := by
  unfold endpair
  rw [List.any_map]
  apply any_congr'
  intro x _
  obtain ⟨c, o, p, L⟩ := x
  show (ceOf c != 0 && ((q1 == (if (palin c || o) then (p + 16) % 17 else (p + L) % 17) &&
        q2 == (if (palin c || o) then (p + L) % 17 else (p + 16) % 17)) ||
      (q1 == (if (palin c || o) then (p + L) % 17 else (p + 16) % 17) &&
        q2 == (if (palin c || o) then (p + 16) % 17 else (p + L) % 17)))) =
    (ceOf c != 0 && ((q1 == (if o then (p + 16) % 17 else (p + L) % 17) &&
        q2 == (if o then (p + L) % 17 else (p + 16) % 17)) ||
      (q1 == (if o then (p + L) % 17 else (p + 16) % 17) &&
        q2 == (if o then (p + 16) % 17 else (p + L) % 17))))
  cases palin c <;> cases o
  · rfl
  · rfl
  · show (ceOf c != 0 && ((q1 == (p + 16) % 17 && q2 == (p + L) % 17) ||
        (q1 == (p + L) % 17 && q2 == (p + 16) % 17))) =
      (ceOf c != 0 && ((q1 == (p + L) % 17 && q2 == (p + 16) % 17) ||
        (q1 == (p + 16) % 17 && q2 == (p + L) % 17)))
    rw [Bool.or_comm]
  · rfl

/-! ### `adjQ` in two parts, and `fnOf` -/

/-- The part of `adjQ` that does not use the chain indices. -/
def adjPre (sl : List Slot) (w q1 q2 : ℕ) : Bool :=
  (q2 + 17 - q1) % 17 == 1 || (q2 + 17 - q1) % 17 == 16 ||
  ((q2 + 17 - q1) % 17 == 2 && is3 sl w ((q1 + 1) % 17)) ||
  ((q1 + 17 - q2) % 17 == 2 && is3 sl w ((q2 + 1) % 17)) || endpair sl q1 q2

/-- The type adjacency part of `adjQ`. -/
def adjTail (sl : List Slot) (q1 q2 : ℕ) : Bool :=
  slotOf sl q1 != 0 && slotOf sl q1 == slotOf sl q2 &&
    (typeAdj (slotGet sl (slotOf sl q1 - 1)).c).any fun e =>
      (e.1 == fnOf sl q1 && e.2 == fnOf sl q2) || (e.1 == fnOf sl q2 && e.2 == fnOf sl q1)

theorem adjQ_eq (sl : List Slot) (w q1 q2 : ℕ) : adjQ sl w q1 q2 = (adjPre sl w q1 q2 || adjTail sl q1 q2) := rfl

theorem adjPre_map (sl : List Slot) (w q1 q2 : ℕ) : adjPre (sl.map flipS) w q1 q2 = adjPre sl w q1 q2 := by
  unfold adjPre
  rw [is3_map, is3_map, endpair_map]

theorem fnOf_eq (sl : List Slot) (q : ℕ) : fnOf sl q =
    if (slotGet sl (slotOf sl q - 1)).o then q - (slotGet sl (slotOf sl q - 1)).p
    else (slotGet sl (slotOf sl q - 1)).p + (slotGet sl (slotOf sl q - 1)).L - 1 - q := rfl

theorem fnOf_map (sl : List Slot) (q : ℕ) : fnOf (sl.map flipS) q =
    if (palin (slotGet sl (slotOf sl q - 1)).c || (slotGet sl (slotOf sl q - 1)).o) then
      q - (slotGet sl (slotOf sl q - 1)).p
    else (slotGet sl (slotOf sl q - 1)).p + (slotGet sl (slotOf sl q - 1)).L - 1 - q := by
  rw [fnOf_eq, slotOf_map, slotGet_map]
  rfl

/-! ### Finite facts of the classes of `symCls` -/

theorem symCls_palin : ∀ c ∈ symCls, palin c = true := by
  decide

theorem symCls_tables : ∀ c ∈ symCls, arcL c = arcR c ∧ (flankKind c == 4 || flankKind c == 5) = false := by
  decide

/-- The type adjacency of a class of `symCls` is closed under the reversal of the chain. -/
theorem typeAdj_rev : ∀ c ∈ symCls, ∀ x < (chainOf c).length, ∀ y < (chainOf c).length,
    (typeAdj c).any (fun e => (e.1 == x && e.2 == y) || (e.1 == y && e.2 == x)) =
      (typeAdj c).any (fun e => (e.1 == (chainOf c).length - 1 - x && e.2 == (chainOf c).length - 1 - y) ||
        (e.1 == (chainOf c).length - 1 - y && e.2 == (chainOf c).length - 1 - x)) := by
  decide +kernel

/-- The MAX patterns of a class of `symCls` are closed under the mirror `e ↦ (L + 15 - e.1, e.2)` (as subsets). -/
theorem maxPats_mir : ∀ c ∈ symCls, ∀ pid < (maxPats c).length, ∃ pid' < (maxPats c).length,
    ∀ e ∈ (maxPats c).getD pid' [], ∃ e0 ∈ (maxPats c).getD pid [],
      e = ((chainOf c).length + 15 - e0.1, e0.2) := by
  decide +kernel

theorem maxPats_le : ∀ c ∈ symCls, ∀ P ∈ maxPats c, ∀ e ∈ P, e.1 ≤ 15 := by
  decide +kernel

/-! ### Constraints -/

theorem ok_pair_comm (x a b : ℕ) : ACon.ok x (ACon.pair a b) = ACon.ok x (ACon.pair b a) := by
  simp only [ACon.ok]
  rw [Nat.add_comm (getW x a) (getW x b), Bool.or_comm (getW x a == 0) (getW x b == 0)]

theorem ok_tri_comm (x a b s : ℕ) : ACon.ok x (ACon.tri a b s) = ACon.ok x (ACon.tri b a s) := by
  simp only [ACon.ok]
  rw [Nat.add_comm (getW x a) (getW x b), Bool.or_comm (getW x a == 0) (getW x b == 0)]

/-- **The cluster constraints of a class of `symCls` give the same outcome in both orientations.** -/
theorem clusterCons_flip (c : ℕ) (hc : c ∈ symCls) (p x : ℕ) :
    (clusterCons c true p).all (ACon.ok x) = (clusterCons c false p).all (ACon.ok x) := by
  simp only [symCls, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show [ACon.fl1 ((p + 16) % 17) ((p + 1) % 17) 1, ACon.pair ((p + 16) % 17) ((p + 1) % 17),
        ACon.tri ((p + 16) % 17) ((p + 1) % 17) 3].all (ACon.ok x) =
      [ACon.fl1 ((p + 16) % 17) ((p + 1) % 17) 1, ACon.pair ((p + 1) % 17) ((p + 16) % 17),
        ACon.tri ((p + 1) % 17) ((p + 16) % 17) 3].all (ACon.ok x)
    simp only [List.all_cons, List.all_nil, ok_pair_comm x ((p + 16) % 17), ok_tri_comm x ((p + 16) % 17)]
  · show [ACon.fl1 ((p + 16) % 17) ((p + 1) % 17) 2, ACon.pair ((p + 16) % 17) ((p + 1) % 17),
        ACon.tri ((p + 16) % 17) ((p + 1) % 17) 3].all (ACon.ok x) =
      [ACon.fl1 ((p + 16) % 17) ((p + 1) % 17) 2, ACon.pair ((p + 1) % 17) ((p + 16) % 17),
        ACon.tri ((p + 1) % 17) ((p + 16) % 17) 3].all (ACon.ok x)
    simp only [List.all_cons, List.all_nil, ok_pair_comm x ((p + 16) % 17), ok_tri_comm x ((p + 16) % 17)]
  · show [ACon.fl1 ((p + 16) % 17) ((p + 1) % 17) 3, ACon.pair ((p + 16) % 17) ((p + 1) % 17),
        ACon.tri ((p + 16) % 17) ((p + 1) % 17) 3].all (ACon.ok x) =
      [ACon.fl1 ((p + 16) % 17) ((p + 1) % 17) 3, ACon.pair ((p + 1) % 17) ((p + 16) % 17),
        ACon.tri ((p + 1) % 17) ((p + 16) % 17) 3].all (ACon.ok x)
    simp only [List.all_cons, List.all_nil, ok_pair_comm x ((p + 16) % 17), ok_tri_comm x ((p + 16) % 17)]
  · rfl
  · show [ACon.arc ((p + 16) % 17) 8, ACon.arc ((p + 3) % 17) 8, ACon.pair ((p + 16) % 17) ((p + 3) % 17),
        ACon.tri ((p + 16) % 17) ((p + 3) % 17) 5].all (ACon.ok x) =
      [ACon.arc ((p + 3) % 17) 8, ACon.arc ((p + 16) % 17) 8, ACon.pair ((p + 3) % 17) ((p + 16) % 17),
        ACon.tri ((p + 3) % 17) ((p + 16) % 17) 5].all (ACon.ok x)
    simp only [List.all_cons, List.all_nil, ok_pair_comm x ((p + 16) % 17), ok_tri_comm x ((p + 16) % 17)]
    rw [Bool.and_left_comm]
  · rfl
  · rfl
  · rfl
  · show [ACon.arc ((p + 16) % 17) 9, ACon.arc ((p + 4) % 17) 9].all (ACon.ok x) =
      [ACon.arc ((p + 4) % 17) 9, ACon.arc ((p + 16) % 17) 9].all (ACon.ok x)
    simp only [List.all_cons, List.all_nil]
    rw [Bool.and_left_comm]
  · show [ACon.arc ((p + 16) % 17) 8, ACon.arc ((p + 16) % 17) 12, ACon.arc ((p + 5) % 17) 8,
        ACon.arc ((p + 5) % 17) 12, ACon.pair ((p + 16) % 17) ((p + 5) % 17),
        ACon.tri ((p + 16) % 17) ((p + 5) % 17) 9].all (ACon.ok x) =
      [ACon.arc ((p + 5) % 17) 8, ACon.arc ((p + 5) % 17) 12, ACon.arc ((p + 16) % 17) 8,
        ACon.arc ((p + 16) % 17) 12, ACon.pair ((p + 5) % 17) ((p + 16) % 17),
        ACon.tri ((p + 5) % 17) ((p + 16) % 17) 9].all (ACon.ok x)
    simp only [List.all_cons, List.all_nil, ok_pair_comm x ((p + 16) % 17), ok_tri_comm x ((p + 16) % 17)]
    generalize ACon.ok x (ACon.arc ((p + 16) % 17) 8) = u1
    generalize ACon.ok x (ACon.arc ((p + 16) % 17) 12) = u2
    generalize ACon.ok x (ACon.arc ((p + 5) % 17) 8) = u3
    generalize ACon.ok x (ACon.arc ((p + 5) % 17) 12) = u4
    cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;> rfl
  · rfl

/-! ### The template of the normalised orientation -/

theorem getD_palin (l : List ℕ) (h : l.reverse = l) (i : ℕ) (hi : i < l.length) :
    l.getD i 0 = l.getD (l.length - 1 - i) 0 := by
  have hi' : l.length - 1 - i < l.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hi', Option.getD_some, Option.getD_some]
  have e : l.reverse[i]'(by rw [List.length_reverse]; exact hi) = l[l.length - 1 - i] := List.getElem_reverse _
  rw [← e]
  simp only [h]

theorem chainAt_oriN : ∀ (cs : List ℕ) (os : List Bool) (gs : List ℕ) (p q : ℕ),
    chainAt cs (oriN cs os) gs p q = chainAt cs os gs p q
  | c :: cs, o :: os, g :: gs, p, q => by
    show (if p ≤ q ∧ q < p + (chainOf c).length then
        some ((chainOf c).getD (if (palin c || o) then q - p else p + (chainOf c).length - 1 - q) 0)
      else chainAt cs (oriN cs os) gs (p + (chainOf c).length + g) q) =
      (if p ≤ q ∧ q < p + (chainOf c).length then
        some ((chainOf c).getD (if o then q - p else p + (chainOf c).length - 1 - q) 0)
      else chainAt cs os gs (p + (chainOf c).length + g) q)
    rw [chainAt_oriN cs os gs]
    by_cases hq : p ≤ q ∧ q < p + (chainOf c).length
    · rw [if_pos hq, if_pos hq]
      cases hpc : palin c
      · rfl
      · cases o
        · have hrev : (chainOf c).reverse = chainOf c := (beq_iff_eq.1 hpc).symm
          show some ((chainOf c).getD (q - p) 0) = some ((chainOf c).getD (p + (chainOf c).length - 1 - q) 0)
          rw [getD_palin (chainOf c) hrev (q - p) (by omega),
            show (chainOf c).length - 1 - (q - p) = p + (chainOf c).length - 1 - q by omega]
        · rfl
    · rw [if_neg hq, if_neg hq]
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | _ :: _, _ :: _, [], _, _ => rfl

/-- The digits of the template word do not change under the normalisation. -/
theorem getW_build_oriN (cs : List ℕ) (os : List Bool) (gs : List ℕ) (q : ℕ) :
    getW (build cs (oriN cs os) gs).w q = getW (build cs os gs).w q := by
  show getW (buildAux cs (oriN cs os) gs 0 w0 [] []).w q = getW (buildAux cs os gs 0 w0 [] []).w q
  rw [getW_buildAux, getW_buildAux, chainAt_oriN]

theorem globalCons_congr (w w' : ℕ) (h : ∀ i < 17, getW w i = getW w' i) : globalCons w = globalCons w' := by
  unfold globalCons
  apply foldr_congr'
  intro i hi acc
  dsimp only
  rw [h i (List.mem_range.1 hi)]

theorem buildAux_cons_oriN (x : ℕ) : ∀ (cs : List ℕ) (os : List Bool) (gs : List ℕ) (p w w' : ℕ)
    (gp gp' : List ℕ) (cons cons' : List ACon), (∀ c ∈ cs, palin c = true → c ∈ symCls) →
    cons'.all (ACon.ok x) = cons.all (ACon.ok x) →
    (buildAux cs (oriN cs os) gs p w' gp' cons').cons.all (ACon.ok x) =
      (buildAux cs os gs p w gp cons).cons.all (ACon.ok x)
  | c :: cs, o :: os, g :: gs, p, w, w', gp, gp', cons, cons', hs, hc => by
    show (buildAux cs (oriN cs os) gs (p + (chainOf c).length + g)
        (writeChain (palin c || o) p (chainOf c).length (chainOf c) 0 w')
        (gp' ++ (List.range g).map (fun j => (p + (chainOf c).length + j) % 17))
        (cons' ++ clusterCons c (palin c || o) p)).cons.all (ACon.ok x) =
      (buildAux cs os gs (p + (chainOf c).length + g) (writeChain o p (chainOf c).length (chainOf c) 0 w)
        (gp ++ (List.range g).map (fun j => (p + (chainOf c).length + j) % 17))
        (cons ++ clusterCons c o p)).cons.all (ACon.ok x)
    apply buildAux_cons_oriN x cs os gs _ _ _ _ _ _ _ (fun c' hc' => hs c' (List.mem_cons_of_mem _ hc'))
    rw [List.all_append, List.all_append, hc]
    congr 1
    cases hpc : palin c
    · rfl
    · cases o
      · exact clusterCons_flip c (hs c List.mem_cons_self hpc) p x
      · rfl
  | [], _, _, _, _, _, _, _, _, _, _, hc => hc
  | _ :: _, [], _, _, _, _, _, _, _, _, _, hc => hc
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, hc => hc

theorem build_cons_oriN (cs : List ℕ) (os : List Bool) (gs : List ℕ) (x : ℕ)
    (hs : ∀ c ∈ cs, palin c = true → c ∈ symCls) :
    (build cs (oriN cs os) gs).cons.all (fun c => c.ok x) = (build cs os gs).cons.all (fun c => c.ok x) := by
  show (globalCons (buildAux cs (oriN cs os) gs 0 w0 [] []).w ++
      (buildAux cs (oriN cs os) gs 0 w0 [] []).cons).all (ACon.ok x) =
    (globalCons (buildAux cs os gs 0 w0 [] []).w ++ (buildAux cs os gs 0 w0 [] []).cons).all (ACon.ok x)
  rw [List.all_append, List.all_append, buildAux_cons_oriN x cs os gs 0 w0 w0 [] [] [] [] hs rfl,
    globalCons_congr (buildAux cs (oriN cs os) gs 0 w0 [] []).w (buildAux cs os gs 0 w0 [] []).w
      (fun i _ => getW_build_oriN cs os gs i)]

/-- **`validArr` does not change under the normalisation** (palindromic classes in `symCls`). -/
theorem validArr_oriN (p : List ℕ) (a : Arr) (hlen : a.cls.length = a.ori.length)
    (hs : ∀ c ∈ a.cls, palin c = true → c ∈ symCls) :
    validArr p ⟨a.cls, oriN a.cls a.ori, a.gl, a.word⟩ = validArr p a := by
  simp only [validArr, getW_build_oriN, oriN_length a.cls a.ori hlen, build_cons_oriN a.cls a.ori a.gl a.word hs]

end Erdos64.Planar.Top.R10F.Arr17C

end

#print axioms Erdos64.Planar.Top.R10F.Arr17C.oriN_getD
#print axioms Erdos64.Planar.Top.R10F.Arr17C.slots_oriN
#print axioms Erdos64.Planar.Top.R10F.Arr17C.slots_mem
#print axioms Erdos64.Planar.Top.R10F.Arr17C.slotGet_map
#print axioms Erdos64.Planar.Top.R10F.Arr17C.slotOf_map
#print axioms Erdos64.Planar.Top.R10F.Arr17C.slotOf_spec
#print axioms Erdos64.Planar.Top.R10F.Arr17C.endpair_map
#print axioms Erdos64.Planar.Top.R10F.Arr17C.adjPre_map
#print axioms Erdos64.Planar.Top.R10F.Arr17C.fnOf_map
#print axioms Erdos64.Planar.Top.R10F.Arr17C.typeAdj_rev
#print axioms Erdos64.Planar.Top.R10F.Arr17C.maxPats_mir
#print axioms Erdos64.Planar.Top.R10F.Arr17C.maxPats_le
#print axioms Erdos64.Planar.Top.R10F.Arr17C.clusterCons_flip
#print axioms Erdos64.Planar.Top.R10F.Arr17C.chainAt_oriN
#print axioms Erdos64.Planar.Top.R10F.Arr17C.getW_build_oriN
#print axioms Erdos64.Planar.Top.R10F.Arr17C.build_cons_oriN
#print axioms Erdos64.Planar.Top.R10F.Arr17C.validArr_oriN
