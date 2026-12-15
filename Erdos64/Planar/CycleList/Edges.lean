/-
Erdős Problem 64 for cubic planar graphs: the edges of a list of vertices.
This file uses Mathlib (lists and `Sym2`). It does not use `Erdos64.IsCyc`.
-/
module

public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Sym.Sym2

/-!
# Edges of a list of vertices

For a list `W` of vertices, `pathEdges W` is the list of the unordered pairs `s(a, b)` of
consecutive entries `a`, `b` of `W`, in order. For a list `l`,
`cycEdges l = pathEdges (l ++ l.take 1)` is the list of the consecutive pairs of `l` together with
the pair of the last entry and the first entry.

Main results:
* `length_cycEdges`: `(cycEdges l).length = l.length`.
* `mem_of_mem_cycEdges`: if `s(a, b)` is an edge of `l`, then `a ∈ l` and `b ∈ l`.
* `cycEdges_rotate`: `cycEdges (l.rotate k) = (cycEdges l).rotate k`.
* `cycEdges_reverse`: `cycEdges l.reverse = ((cycEdges l).reverse).rotate 1`.
* `nodup_cycEdges` and `ne_of_mem_cycEdges`: if `l` has no repeated entry and at least three
  entries, then its edges are distinct and no edge is a loop.
-/

@[expose] public section

namespace Erdos64.Planar.CycleList

universe u

variable {α : Type u}

/-- The unordered pairs `s(a, b)` of consecutive entries `a`, `b` of the list, in order. -/
def pathEdges : List α → List (Sym2 α)
  | a :: b :: l => s(a, b) :: pathEdges (b :: l)
  | _ => []

/-- The edges of the cycle list `l`: the consecutive pairs of `l`, and the pair of the last entry
and the first entry. -/
def cycEdges (l : List α) : List (Sym2 α) := pathEdges (l ++ l.take 1)

@[simp] theorem pathEdges_nil : pathEdges ([] : List α) = [] := rfl

@[simp] theorem pathEdges_singleton (a : α) : pathEdges [a] = [] := rfl

@[simp] theorem pathEdges_cons_cons (a b : α) (l : List α) :
    pathEdges (a :: b :: l) = s(a, b) :: pathEdges (b :: l) := rfl

theorem length_pathEdges : ∀ W : List α, (pathEdges W).length = W.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: l => by
    have h := length_pathEdges (b :: l)
    simp only [pathEdges_cons_cons, List.length_cons] at h ⊢
    omega

theorem cycEdges_cons (a : α) (l : List α) : cycEdges (a :: l) = pathEdges ((a :: l) ++ [a]) :=
  rfl

theorem cycEdges_cons_cons (a w : α) (W : List α) :
    cycEdges (a :: w :: W) = s(a, w) :: pathEdges (w :: (W ++ [a])) := rfl

theorem length_cycEdges (l : List α) : (cycEdges l).length = l.length := by
  rcases l with _ | ⟨a, l⟩
  · rfl
  · rw [cycEdges_cons, length_pathEdges]
    simp

/-! ### Membership -/

/-- The entries of a pair `s(a, b)` of `pathEdges W` are entries of `W`. -/
theorem mem_of_mem_pathEdges {a b : α} : ∀ W : List α, s(a, b) ∈ pathEdges W → a ∈ W ∧ b ∈ W
  | [], h => by simp at h
  | [_], h => by simp at h
  | x :: y :: l, h => by
    rw [pathEdges_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · obtain ⟨ha, hb⟩ := mem_of_mem_pathEdges (y :: l) h
      exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩

theorem mem_of_mem_append_take {l : List α} {x : α} (h : x ∈ l ++ l.take 1) : x ∈ l :=
  (List.mem_append.mp h).elim id List.mem_of_mem_take

/-- An edge `s(a, b)` of the cycle list `l` has `a ∈ l` and `b ∈ l`. -/
theorem mem_of_mem_cycEdges {l : List α} {a b : α} (h : s(a, b) ∈ cycEdges l) :
    a ∈ l ∧ b ∈ l := by
  obtain ⟨ha, hb⟩ := mem_of_mem_pathEdges (l ++ l.take 1) h
  exact ⟨mem_of_mem_append_take ha, mem_of_mem_append_take hb⟩

/-! ### Appending to a path -/

/-- The edges of a path that is cut at an entry `c`: the path up to `c`, then the path from `c`. -/
theorem pathEdges_append_cons (c : α) (B : List α) : ∀ A : List α,
    pathEdges (A ++ c :: B) = pathEdges (A ++ [c]) ++ pathEdges (c :: B)
  | [] => by simp
  | [a] => by simp
  | a :: a' :: A => by
    have ih := pathEdges_append_cons c B (a' :: A)
    simp only [List.cons_append] at ih
    simp only [List.cons_append, pathEdges_cons_cons, ih]

/-- The edges of a path `A ++ [c, d]` are the edges of `A ++ [c]` followed by `s(c, d)`. -/
theorem pathEdges_append_pair (A : List α) (c d : α) :
    pathEdges (A ++ [c, d]) = pathEdges (A ++ [c]) ++ [s(c, d)] := by
  rw [pathEdges_append_cons c [d] A]
  simp

/-- Reversing a path reverses its list of edges. -/
theorem pathEdges_reverse : ∀ W : List α, pathEdges W.reverse = (pathEdges W).reverse
  | [] => rfl
  | [_] => rfl
  | a :: b :: W => by
    have ih := pathEdges_reverse (b :: W)
    have h1 : (a :: b :: W).reverse = W.reverse ++ [b, a] := by simp
    have h2 : (b :: W).reverse = W.reverse ++ [b] := by simp
    rw [h1, pathEdges_append_pair, ← h2, ih, pathEdges_cons_cons, List.reverse_cons, Sym2.eq_swap]

/-! ### Rotation and reversal -/

/-- Moving the first entry of a cycle list to the end moves its first edge to the end. -/
theorem cycEdges_cons_append (x : α) (A : List α) :
    cycEdges (A ++ [x]) = (cycEdges (x :: A)).rotate 1 := by
  cases A with
  | nil => simp [cycEdges]
  | cons a A =>
    have h1 : cycEdges ((a :: A) ++ [x]) = pathEdges ((a :: A) ++ [x, a]) := by
      simp [cycEdges]
    have h2 : cycEdges (x :: a :: A) = s(x, a) :: pathEdges ((a :: A) ++ [x]) := by
      rw [cycEdges_cons_cons]
      simp
    rw [h1, pathEdges_append_pair, h2]
    simp

/-- Rotating a cycle list rotates its list of edges in the same way. -/
theorem cycEdges_rotate (k : ℕ) : ∀ l : List α, cycEdges (l.rotate k) = (cycEdges l).rotate k := by
  induction k with
  | zero => intro l; simp
  | succ k ih =>
    intro l
    cases l with
    | nil => simp [cycEdges]
    | cons x A =>
      rw [List.rotate_cons_succ, ih (A ++ [x]), cycEdges_cons_append, List.rotate_rotate,
        Nat.add_comm]

/-- Reversing a cycle list reverses its list of edges, up to a rotation. -/
theorem cycEdges_reverse (l : List α) : cycEdges l.reverse = ((cycEdges l).reverse).rotate 1 := by
  cases l with
  | nil => simp [cycEdges]
  | cons x A =>
    have h3 : cycEdges (x :: A.reverse) = pathEdges ((x :: (A ++ [x])).reverse) := by
      simp [cycEdges]
    have h4 : cycEdges (x :: A) = pathEdges (x :: (A ++ [x])) := rfl
    rw [List.reverse_cons, cycEdges_cons_append, h3, pathEdges_reverse, ← h4]

/-! ### No repeated edges, no loops -/

theorem nodup_pathEdges : ∀ W : List α, W.Nodup → (pathEdges W).Nodup
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: W, h => by
    rw [pathEdges_cons_cons, List.nodup_cons]
    exact ⟨fun hmem => (List.nodup_cons.mp h).1 (mem_of_mem_pathEdges (b :: W) hmem).1,
      nodup_pathEdges (b :: W) (List.nodup_cons.mp h).2⟩

theorem nodup_rot_tail {a : α} {l : List α} (h : (a :: l).Nodup) : (l ++ [a]).Nodup :=
  (List.perm_append_singleton a l).nodup_iff.mpr h

/-- In a path `Y ++ [z]` without repeated entries, the only edge at `z` that is a pair `s(z, x)`
goes to the last entry of `Y`. -/
theorem getLast?_eq_of_mem_pathEdges (z x : α) : ∀ Y : List α, (Y ++ [z]).Nodup →
    s(z, x) ∈ pathEdges (Y ++ [z]) → Y.getLast? = some x
  | [], _, h => by simp at h
  | [y], hnd, h => by
    have hyz : y ≠ z := fun e => by
      subst e
      simp at hnd
    have h' : s(z, x) = s(y, z) := by
      simpa using h
    rcases Sym2.eq_iff.mp h' with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1.symm hyz
    · simp [h2]
  | y :: y' :: Y, hnd, h => by
    have hnd' : (y :: y' :: (Y ++ [z])).Nodup := hnd
    have h' : s(z, x) ∈ pathEdges (y :: y' :: (Y ++ [z])) := h
    rw [pathEdges_cons_cons, List.mem_cons] at h'
    rcases h' with h' | h'
    · exfalso
      rcases Sym2.eq_iff.mp h' with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (List.nodup_cons.mp hnd').1 (by simp [h1])
      · exact (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1 (by simp [h1])
    · have ih := getLast?_eq_of_mem_pathEdges z x (y' :: Y) (List.nodup_cons.mp hnd').2 h'
      simpa using ih

/-- The edges of a path without repeated entries are distinct. -/
theorem nodup_cycEdges {l : List α} (hl : l.Nodup) (h3 : 3 ≤ l.length) :
    (cycEdges l).Nodup := by
  rcases l with _ | ⟨a, _ | ⟨w, _ | ⟨w', W⟩⟩⟩
  · simp at h3
  · simp at h3
  · simp at h3
  · rw [cycEdges_cons_cons, List.nodup_cons]
    have hnd2 : ((w :: w' :: W) ++ [a]).Nodup := nodup_rot_tail hl
    refine ⟨fun hmem => ?_, nodup_pathEdges _ hnd2⟩
    have key := getLast?_eq_of_mem_pathEdges a w (w :: w' :: W) hnd2 hmem
    rw [List.getLast?_cons_cons] at key
    exact (List.nodup_cons.mp (List.nodup_cons.mp hl).2).1 (List.mem_of_getLast? key)

/-- A path without repeated entries has no loop among its edges. -/
theorem ne_of_mem_pathEdges_nodup {x y : α} : ∀ W : List α, W.Nodup →
    s(x, y) ∈ pathEdges W → x ≠ y
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: W, hnd, h => by
    have hab : a ≠ b := fun e => (List.nodup_cons.mp hnd).1 (by rw [e]; simp)
    rw [pathEdges_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact hab.symm
    · exact ne_of_mem_pathEdges_nodup (b :: W) (List.nodup_cons.mp hnd).2 h

/-- The edges of a cycle list with at least three distinct entries are not loops. -/
theorem ne_of_mem_cycEdges {l : List α} (hl : l.Nodup) (h3 : 3 ≤ l.length) {x y : α}
    (h : s(x, y) ∈ cycEdges l) : x ≠ y := by
  rcases l with _ | ⟨a, _ | ⟨w, _ | ⟨w', W⟩⟩⟩
  · simp at h3
  · simp at h3
  · simp at h3
  · rw [cycEdges_cons_cons, List.mem_cons] at h
    have hnd2 : ((w :: w' :: W) ++ [a]).Nodup := nodup_rot_tail hl
    have haw : a ≠ w := fun e => (List.nodup_cons.mp hl).1 (by rw [e]; simp)
    rcases h with h | h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact haw
      · exact haw.symm
    · exact ne_of_mem_pathEdges_nodup _ hnd2 h

end Erdos64.Planar.CycleList
