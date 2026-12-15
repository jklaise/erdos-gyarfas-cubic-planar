/-
Erdős Problem 64 for cubic planar graphs: paths and cycles of vertex lists, under rotation and
reversal.
-/
module

public import Erdos64.Core.Defs
public import Erdos64.Planar.CycleList.Edges

/-!
# Paths and cycles of vertex lists

`Erdos64.IsPath r l` and `Erdos64.IsCyc r l` (from `Erdos64.Core.Defs`) are the path and the cycle
conditions on a list `l`. This file proves:

* `isPath_append_singleton`, `isPath_append_cons`: the path conditions for a list with one entry
  added at the end, or one entry inserted in the middle.
* `isCyc_cons_iff`: a cycle list `x :: l` is a list with at least three entries, no repeated entry,
  and a path `(x :: l) ++ [x]` which is closed at `x`.
* `isCyc_rotate`: a rotation of a cycle is a cycle.
* `isCyc_reverse`: a reversal of a cycle is a cycle (for a symmetric relation).
* `rel_of_mem_cycEdges`: each edge of a cycle is a pair of related entries (for a symmetric
  relation).
-/

@[expose] public section

namespace Erdos64.Planar.CycleList

universe u

variable {α : Type u} {r : α → α → Prop}

theorem isPath_cons_cons {a b : α} {l : List α} :
    IsPath r (a :: b :: l) ↔ r a b ∧ IsPath r (b :: l) :=
  Iff.rfl

theorem isPath_of_cons {a : α} {l : List α} (h : IsPath r (a :: l)) : IsPath r l := by
  cases l with
  | nil => exact True.intro
  | cons b l => exact (isPath_cons_cons.mp h).2

/-- A path `W ++ [z]` is a path `W` whose last entry is related to `z`. -/
theorem isPath_append_singleton (z : α) : ∀ W : List α,
    IsPath r (W ++ [z]) ↔ IsPath r W ∧ ∀ w, W.getLast? = some w → r w z
  | [] => by simp [IsPath]
  | [a] => by simp [IsPath]
  | a :: b :: W => by
    have ih : IsPath r (b :: (W ++ [z])) ↔
        IsPath r (b :: W) ∧ ∀ w, (b :: W).getLast? = some w → r w z :=
      isPath_append_singleton z (b :: W)
    change IsPath r (a :: b :: (W ++ [z])) ↔ _
    rw [isPath_cons_cons, ih, isPath_cons_cons, List.getLast?_cons_cons]
    tauto

/-- A path `A ++ c :: B` is a path `A ++ [c]` followed by a path `c :: B`. -/
theorem isPath_append_cons (c : α) (B : List α) : ∀ A : List α,
    IsPath r (A ++ c :: B) ↔ IsPath r (A ++ [c]) ∧ IsPath r (c :: B)
  | [] => by simp [IsPath]
  | [a] => by simp [IsPath]
  | a :: a' :: A => by
    have ih : IsPath r (a' :: (A ++ c :: B)) ↔
        IsPath r (a' :: (A ++ [c])) ∧ IsPath r (c :: B) :=
      isPath_append_cons c B (a' :: A)
    change IsPath r (a :: a' :: (A ++ c :: B)) ↔
      IsPath r (a :: a' :: (A ++ [c])) ∧ IsPath r (c :: B)
    rw [isPath_cons_cons, isPath_cons_cons, ih]
    tauto

/-- The reversal of a path is a path, for a symmetric relation. -/
theorem isPath_reverse (hs : Std.Symm r) :
    ∀ W : List α, IsPath r W → IsPath r W.reverse
  | [], _ => True.intro
  | [_], _ => True.intro
  | a :: b :: W, h => by
    have ih := isPath_reverse hs (b :: W) (isPath_of_cons h)
    rw [List.reverse_cons, isPath_append_singleton]
    refine ⟨ih, fun w hw => ?_⟩
    rw [List.getLast?_reverse] at hw
    have hwb : b = w := by simpa using hw
    subst hwb
    exact hs.symm _ _ (isPath_cons_cons.mp h).1

/-- The edges of a path are pairs of related entries, for a symmetric relation. -/
theorem rel_of_mem_pathEdges (hs : Std.Symm r) {a b : α} :
    ∀ W : List α, IsPath r W → s(a, b) ∈ pathEdges W → r a b
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | x :: y :: W, hp, h => by
    rw [pathEdges_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (isPath_cons_cons.mp hp).1
      · exact hs.symm _ _ (isPath_cons_cons.mp hp).1
    · exact rel_of_mem_pathEdges hs (y :: W) (isPath_of_cons hp) h

/-- A cycle list `x :: l` is a list with at least three entries, no repeated entry, and a path
`(x :: l) ++ [x]` closed at `x`. -/
theorem isCyc_cons_iff {x : α} {l : List α} :
    IsCyc r (x :: l) ↔ 3 ≤ (x :: l).length ∧ (x :: l).Nodup ∧ IsPath r ((x :: l) ++ [x]) := by
  constructor
  · rintro ⟨h3, hnd, hpath, hclose⟩
    refine ⟨h3, hnd, ?_⟩
    rw [isPath_append_singleton]
    exact ⟨hpath, fun w hw => hclose x w rfl hw⟩
  · rintro ⟨h3, hnd, hpath⟩
    rw [isPath_append_singleton] at hpath
    refine ⟨h3, hnd, hpath.1, fun a b ha hb => ?_⟩
    have hxa : x = a := by simpa using ha
    subst hxa
    exact hpath.2 b hb

/-- Moving the first entry of a cycle to the end gives a cycle. -/
theorem isCyc_rotate_one {x : α} {l : List α} (h : IsCyc r (x :: l)) : IsCyc r (l ++ [x]) := by
  obtain ⟨h3, hnd, hpath⟩ := isCyc_cons_iff.mp h
  cases l with
  | nil => simp at h3
  | cons y l =>
    have hpath' : IsPath r (x :: (y :: (l ++ [x]))) := hpath
    have h1 : IsPath r (y :: (l ++ [x])) := isPath_of_cons hpath'
    have hxy : r x y := (isPath_cons_cons.mp hpath').1
    have hnd' : (y :: (l ++ [x])).Nodup :=
      (List.perm_append_singleton x (y :: l)).nodup_iff.mpr hnd
    have h3' : 3 ≤ (y :: (l ++ [x])).length := by
      simp only [List.length_cons, List.length_append] at h3 ⊢
      omega
    have hgl : (y :: (l ++ [x])).getLast? = some x := by
      rw [List.getLast?_cons]
      simp
    change IsCyc r (y :: (l ++ [x]))
    refine isCyc_cons_iff.mpr ⟨h3', hnd', ?_⟩
    refine (isPath_append_singleton y (y :: (l ++ [x]))).mpr ⟨h1, fun w hw => ?_⟩
    have hxw : x = w := by simpa [hgl] using hw
    rw [← hxw]
    exact hxy

/-- A rotation of a cycle is a cycle. -/
theorem isCyc_rotate (k : ℕ) : ∀ l : List α, IsCyc r l → IsCyc r (l.rotate k) := by
  induction k with
  | zero =>
    intro l h
    simpa using h
  | succ k ih =>
    intro l h
    cases l with
    | nil => exact absurd h.1 (by simp)
    | cons x l =>
      rw [List.rotate_cons_succ]
      exact ih _ (isCyc_rotate_one h)

/-- A reversal of a cycle is a cycle, for a symmetric relation. -/
theorem isCyc_reverse (hs : Std.Symm r) {l : List α} (h : IsCyc r l) :
    IsCyc r l.reverse := by
  obtain ⟨h3, hnd, hpath, hclose⟩ := h
  refine ⟨by simpa using h3, List.nodup_reverse.mpr hnd, isPath_reverse hs l hpath, ?_⟩
  intro a b ha hb
  rw [List.head?_reverse] at ha
  rw [List.getLast?_reverse] at hb
  exact hs.symm _ _ (hclose b a hb ha)

/-- Each edge of a cycle is a pair of related entries, for a symmetric relation. -/
theorem rel_of_mem_cycEdges (hs : Std.Symm r) {l : List α} (h : IsCyc r l) {a b : α}
    (he : s(a, b) ∈ cycEdges l) : r a b := by
  cases l with
  | nil => exact absurd h.1 (by simp)
  | cons x l =>
    obtain ⟨_, _, hclosed⟩ := isCyc_cons_iff.mp h
    exact rel_of_mem_pathEdges hs ((x :: l) ++ [x]) hclosed he

end Erdos64.Planar.CycleList
