/-
Erdős Problem 64 for cubic planar graphs: a toolkit for cycles given as lists of vertices.
-/
module

public import Erdos64.HamiltonianCubic
public import Erdos64.Planar.CycleList.Path

/-!
# Cycles given as lists of vertices: rotation, replacement and gluing

A cycle is a list `l` with `Erdos64.IsCyc r l` (at least three entries, no repeated entry, and
consecutive entries related, last to first). Its edges are `cycEdges l` (see
`Erdos64.Planar.CycleList.Edges`). The relation `r` is symmetric in all results that use a
reversal; each of them says so.

Main results:

* `exists_isCyc_front`: if `s(u, v)` is an edge of the cycle `l`, there is a cycle `u :: v :: rest`
  with the same entries and the same edges as `l`.
* `exists_isCyc_replace`: the edge `s(u, v)` of a cycle can be replaced by a path `u :: p ++ [v]`
  through new entries.
* `exists_isCyc_glue`: two cycles that share exactly the two ends `u`, `v` of an edge `s(u, v)`
  give one cycle, of length `l₁.length + l₂.length - 2`.
* `exists_isCyc_chain`: the iterated form of `exists_isCyc_glue` (the boundary of a chain of
  cycles).
* `exists_walk_isCycle_length`: a cycle list of a graph is a cycle of Mathlib's `Walk`.

The symmetry hypothesis is `hs : Std.Symm r`. For a simple graph `G` with `r = G.Adj`, take
`G.symm`. The statements of `exists_isCyc_replace` and
`exists_isCyc_glue` use `List.erase`, so they need `[DecidableEq α]` (use `classical`).
-/

@[expose] public section

namespace Erdos64.Planar.CycleList

universe u

variable {α : Type u} {r : α → α → Prop}

/-! ### Invariance under rotation and reversal -/

/-- A rotation of a cycle is a cycle, with the same length, the same entries and the same edges. -/
theorem rotate_invariance (k : ℕ) {l : List α} (hl : IsCyc r l) :
    IsCyc r (l.rotate k) ∧ (l.rotate k).Perm l ∧ (cycEdges (l.rotate k)).Perm (cycEdges l) :=
  ⟨isCyc_rotate k l hl, List.rotate_perm l k, by
    rw [cycEdges_rotate]
    exact List.rotate_perm _ _⟩

/-- A reversal of a cycle is a cycle, with the same length, the same entries and the same edges
(for a symmetric relation `r`). -/
theorem reverse_invariance (hs : Std.Symm r) {l : List α} (hl : IsCyc r l) :
    IsCyc r l.reverse ∧ l.reverse.Perm l ∧ (cycEdges l.reverse).Perm (cycEdges l) :=
  ⟨isCyc_reverse hs hl, List.reverse_perm l, by
    rw [cycEdges_reverse]
    exact (List.rotate_perm _ _).trans (List.reverse_perm _)⟩

/-! ### Cycles with an edge at the front -/

/-- A cycle with the edge `s(u, v)` can be moved so that the edge is at the front: there is a cycle
`u :: v :: rest` with the same entries and the same edges (as permutations). The proof shows that
the list `u :: v :: rest` is a rotation of `l`, or a rotation of the reversal of a rotation of `l`;
the statement records only the properties that the later lemmas use. The relation `r` is
symmetric. -/
theorem exists_isCyc_front (hs : Std.Symm r) {l : List α} {u v : α}
    (hl : IsCyc r l) (he : s(u, v) ∈ cycEdges l) :
    ∃ rest : List α, IsCyc r (u :: v :: rest) ∧ (u :: v :: rest).Perm l ∧
      (cycEdges (u :: v :: rest)).Perm (cycEdges l) := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp he
  obtain ⟨w, hwdef⟩ : ∃ w : List α, w = l.rotate i := ⟨_, rfl⟩
  have hwc : IsCyc r w := by
    rw [hwdef]
    exact isCyc_rotate i l hl
  have hwl : w.Perm l := by
    rw [hwdef]
    exact List.rotate_perm l i
  have hwe : cycEdges w = (cycEdges l).rotate i := by
    rw [hwdef]
    exact cycEdges_rotate i l
  have hwh : (cycEdges w).head? = some s(u, v) := by
    rw [hwe, List.head?_rotate hi, List.getElem?_eq_getElem hi, hget]
  have hwE : (cycEdges w).Perm (cycEdges l) := by
    rw [hwe]
    exact List.rotate_perm _ _
  rcases w with _ | ⟨w0, _ | ⟨w1, W⟩⟩
  · exact absurd hwc.1 (by simp)
  · exact absurd hwc.1 (by simp)
  · rw [cycEdges_cons_cons, List.head?_cons] at hwh
    have hw01 : s(w0, w1) = s(u, v) := Option.some.inj hwh
    rcases Sym2.eq_iff.mp hw01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · -- the rotation `w0 :: w1 :: W` already starts with the edge `u v`
      rw [← h0, ← h1]
      exact ⟨W, hwc, hwl, hwE⟩
    · -- the rotation starts with `v u`: take the reversal, rotated to start with `u v`
      have hkey : (w0 :: w1 :: W).reverse.rotate W.reverse.length = u :: v :: W.reverse := by
        have hrev : (w0 :: w1 :: W).reverse = W.reverse ++ [w1, w0] := by simp
        rw [hrev, List.rotate_append_length_eq]
        simp [h0, h1]
      refine ⟨W.reverse, ?_, ?_, ?_⟩
      · have h1' := isCyc_rotate W.reverse.length _ (isCyc_reverse hs hwc)
        rw [hkey] at h1'
        exact h1'
      · have h2' := (List.rotate_perm ((w0 :: w1 :: W).reverse) W.reverse.length).trans
          ((List.reverse_perm _).trans hwl)
        rw [hkey] at h2'
        exact h2'
      · rw [← hkey, cycEdges_rotate, cycEdges_reverse]
        exact (List.rotate_perm _ _).trans
          ((List.rotate_perm _ _).trans ((List.reverse_perm _).trans hwE))

/-- Replacing the edge `s(u, v)` of a cycle `l` by a path `u :: p ++ [v]` through new entries gives
a cycle. The new cycle has the entries of `l` and of `p`. Its edges are the edges of the path
together with the edges of `l` other than `s(u, v)`. -/
theorem exists_isCyc_replace [DecidableEq α] (hs : Std.Symm r) {l : List α}
    {u v : α} (hl : IsCyc r l) (he : s(u, v) ∈ cycEdges l) {p : List α}
    (hp : IsPath r (u :: p ++ [v])) (hpn : p.Nodup) (hpl : ∀ x ∈ p, x ∉ l) :
    ∃ l' : List α, IsCyc r l' ∧ l'.length = l.length + p.length ∧
      (∀ x, x ∈ l' ↔ x ∈ l ∨ x ∈ p) ∧
      (cycEdges l').Perm (pathEdges (u :: p ++ [v]) ++ (cycEdges l).erase s(u, v)) := by
  obtain ⟨rest, hc, hperm, hE⟩ := exists_isCyc_front hs hl he
  obtain ⟨h3, hnd, hcl⟩ := isCyc_cons_iff.mp hc
  have hvr : IsPath r (v :: (rest ++ [u])) := isPath_of_cons (a := u) hcl
  have hlen : (u :: v :: rest).length = l.length := hperm.length_eq
  have hmem : ∀ x, x ∈ u :: v :: rest ↔ x ∈ l := fun x => hperm.mem_iff
  have hu : u ∈ l := (mem_of_mem_cycEdges he).1
  have e1 : (u :: (p ++ v :: rest)) ++ [u] = (u :: p) ++ v :: (rest ++ [u]) := by simp
  have hcl' : IsPath r ((u :: (p ++ v :: rest)) ++ [u]) := by
    rw [e1]
    exact (isPath_append_cons v (rest ++ [u]) (u :: p)).mpr ⟨hp, hvr⟩
  have hnd_tail : (p ++ v :: rest).Nodup := by
    refine List.nodup_append.mpr ⟨hpn, (List.nodup_cons.mp hnd).2, ?_⟩
    intro a ha b hb hab
    have hbl : b ∈ l := (hmem b).mp (List.mem_cons_of_mem _ hb)
    exact hpl a ha (by rw [hab]; exact hbl)
  have hu_new : u ∉ p ++ v :: rest := by
    intro h
    rcases List.mem_append.mp h with h' | h'
    · exact hpl u h' hu
    · exact (List.nodup_cons.mp hnd).1 h'
  have hcyc : IsCyc r (u :: (p ++ v :: rest)) := by
    refine isCyc_cons_iff.mpr ⟨?_, List.nodup_cons.mpr ⟨hu_new, hnd_tail⟩, hcl'⟩
    simp only [List.length_cons, List.length_append] at h3 ⊢
    omega
  have hEq : cycEdges (u :: (p ++ v :: rest)) =
      pathEdges (u :: p ++ [v]) ++ (cycEdges (u :: v :: rest)).erase s(u, v) := by
    rw [cycEdges_cons, e1, pathEdges_append_cons v (rest ++ [u]) (u :: p), cycEdges_cons_cons,
      List.erase_cons_head]
  refine ⟨u :: (p ++ v :: rest), hcyc, ?_, ?_, ?_⟩
  · simp only [List.length_cons, List.length_append] at hlen ⊢
    omega
  · intro x
    have hx := hmem x
    simp only [List.mem_cons, List.mem_append] at hx ⊢
    tauto
  · rw [hEq]
    exact List.Perm.append_left _ (hE.erase s(u, v))

/-- Gluing two cycles `l₁`, `l₂` along an edge `s(u, v)` of both, when they have no other common
entry: the result is a cycle of length `l₁.length + l₂.length - 2`, with the entries of both cycles,
and with the edges of both cycles except `s(u, v)`. -/
theorem exists_isCyc_glue [DecidableEq α] (hs : Std.Symm r) {l₁ l₂ : List α}
    {u v : α} (h₁ : IsCyc r l₁) (h₂ : IsCyc r l₂) (e₁ : s(u, v) ∈ cycEdges l₁)
    (e₂ : s(u, v) ∈ cycEdges l₂) (hcommon : ∀ x, x ∈ l₁ → x ∈ l₂ → x = u ∨ x = v) :
    ∃ l' : List α, IsCyc r l' ∧ l'.length + 2 = l₁.length + l₂.length ∧
      (∀ x, x ∈ l' ↔ x ∈ l₁ ∨ x ∈ l₂) ∧
      (cycEdges l').Perm ((cycEdges l₁).erase s(u, v) ++ (cycEdges l₂).erase s(u, v)) := by
  obtain ⟨rest, hc2, hperm2, hE2⟩ := exists_isCyc_front hs h₂ e₂
  obtain ⟨h3, hnd2, hcl2⟩ := isCyc_cons_iff.mp hc2
  have hu1 : u ∈ l₁ := (mem_of_mem_cycEdges e₁).1
  have hv1 : v ∈ l₁ := (mem_of_mem_cycEdges e₁).2
  have hvr : IsPath r (v :: (rest ++ [u])) := isPath_of_cons (a := u) hcl2
  have hpath : IsPath r (u :: rest.reverse ++ [v]) := by
    have h := isPath_reverse hs _ hvr
    simpa using h
  have hu_nrest : u ∉ rest := fun h => (List.nodup_cons.mp hnd2).1 (List.mem_cons_of_mem _ h)
  have hpn : rest.reverse.Nodup :=
    List.nodup_reverse.mpr (List.nodup_cons.mp (List.nodup_cons.mp hnd2).2).2
  have hv_nrest : v ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hnd2).2).1
  have hpl : ∀ x ∈ rest.reverse, x ∉ l₁ := by
    intro x hx hx1
    have hxrest : x ∈ rest := List.mem_reverse.mp hx
    have hx2 : x ∈ l₂ :=
      hperm2.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxrest))
    rcases hcommon x hx1 hx2 with h | h
    · exact hu_nrest (by rw [← h]; exact hxrest)
    · exact hv_nrest (by rw [← h]; exact hxrest)
  obtain ⟨l', hl'c, hl'len, hl'mem, hl'E⟩ := exists_isCyc_replace hs h₁ e₁ hpath hpn hpl
  have hQ : (pathEdges (u :: rest.reverse ++ [v])).Perm ((cycEdges l₂).erase s(u, v)) := by
    have hpe : pathEdges (u :: rest.reverse ++ [v]) =
        (pathEdges (v :: (rest ++ [u]))).reverse := by
      rw [← pathEdges_reverse]
      congr 1
      simp
    have h' : (cycEdges (u :: v :: rest)).erase s(u, v) = pathEdges (v :: (rest ++ [u])) := by
      rw [cycEdges_cons_cons, List.erase_cons_head]
    rw [hpe]
    refine (List.reverse_perm _).trans ?_
    rw [← h']
    exact hE2.erase s(u, v)
  have hr : rest.reverse.length = rest.length := List.length_reverse
  have hl2 : (u :: v :: rest).length = l₂.length := hperm2.length_eq
  refine ⟨l', hl'c, ?_, ?_, ?_⟩
  · simp only [List.length_cons] at hl2
    omega
  · intro x
    rw [hl'mem x]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (hperm2.mem_iff.mp
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_reverse.mp h))))
    · rintro (h | h)
      · exact Or.inl h
      · have hx := hperm2.mem_iff.mpr h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl hu1
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl hv1
        exact Or.inr (List.mem_reverse.mpr hx)
  · exact hl'E.trans ((hQ.append_right ((cycEdges l₁).erase s(u, v))).trans
      List.perm_append_comm)

/-- Gluing two cycles along `s(u, v)`, with the edges written as a membership statement: the edge
set of the result is the union of the two edge sets, without `s(u, v)`. -/
theorem exists_isCyc_glue_mem (hs : Std.Symm r) {l₁ l₂ : List α}
    {u v : α} (h₁ : IsCyc r l₁) (h₂ : IsCyc r l₂) (e₁ : s(u, v) ∈ cycEdges l₁)
    (e₂ : s(u, v) ∈ cycEdges l₂) (hcommon : ∀ x, x ∈ l₁ → x ∈ l₂ → x = u ∨ x = v) :
    ∃ l' : List α, IsCyc r l' ∧ l'.length + 2 = l₁.length + l₂.length ∧
      (∀ x, x ∈ l' ↔ x ∈ l₁ ∨ x ∈ l₂) ∧
      (∀ e, e ∈ cycEdges l' ↔ (e ∈ cycEdges l₁ ∨ e ∈ cycEdges l₂) ∧ e ≠ s(u, v)) := by
  classical
  obtain ⟨l', hc, hlen, hv, hE⟩ := exists_isCyc_glue hs h₁ h₂ e₁ e₂ hcommon
  refine ⟨l', hc, hlen, hv, fun e => ?_⟩
  rw [hE.mem_iff, List.mem_append, (nodup_cycEdges h₁.2.1 h₁.1).mem_erase_iff,
    (nodup_cycEdges h₂.2.1 h₂.1).mem_erase_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inl h2, h1⟩
    · exact ⟨Or.inr h2, h1⟩
  · rintro ⟨h | h, h'⟩
    · exact Or.inl ⟨h', h⟩
    · exact Or.inr ⟨h', h⟩

/-- The iterated gluing (the boundary of a chain of cycles, Lemma 2.2 (1) of Heckman–Krakovski in
list form). The cycles are `C 0, C 1, …, C n`. For `1 ≤ i ≤ n`, the cycle `C i` has the edge
`s(u i, v i)`; it meets the union of the earlier cycles only in the entries `u i`, `v i`; and the
edge `s(u i, v i)` is an edge of exactly one earlier cycle. Then the boundary `B` is a cycle with
the entries of all the cycles, of length `Σ_{i ≤ n} |C i| - 2 n`. Its edges are the edges of the
cycles, except the glued edges `s(u i, v i)`. -/
theorem exists_isCyc_chain (hs : Std.Symm r) (C : ℕ → List α)
    (u v : ℕ → α) :
    ∀ n : ℕ, (∀ i, i ≤ n → IsCyc r (C i)) →
      (∀ i, 1 ≤ i → i ≤ n → s(u i, v i) ∈ cycEdges (C i)) →
      (∀ i, 1 ≤ i → i ≤ n → ∀ x, x ∈ C i → (∃ j < i, x ∈ C j) → x = u i ∨ x = v i) →
      (∀ i, 1 ≤ i → i ≤ n → ∃! j, j < i ∧ s(u i, v i) ∈ cycEdges (C j)) →
      ∃ B : List α, IsCyc r B ∧ B.length + 2 * n = ∑ i ∈ Finset.range (n + 1), (C i).length ∧
        (∀ x, x ∈ B ↔ ∃ i ≤ n, x ∈ C i) ∧
        (∀ e, e ∈ cycEdges B ↔ (∃ i ≤ n, e ∈ cycEdges (C i)) ∧
          ∀ i, 1 ≤ i → i ≤ n → e ≠ s(u i, v i))
  | 0, hc, _, _, _ => by
    refine ⟨C 0, hc 0 le_rfl, by simp, ?_, ?_⟩
    · intro x
      constructor
      · intro h
        exact ⟨0, le_rfl, h⟩
      · rintro ⟨i, hi, h⟩
        have hi0 : i = 0 := Nat.le_zero.mp hi
        rw [hi0] at h
        exact h
    · intro e
      constructor
      · intro h
        exact ⟨⟨0, le_rfl, h⟩, fun i h1 h2 => absurd h1 (by omega)⟩
      · rintro ⟨⟨i, hi, h⟩, _⟩
        have hi0 : i = 0 := Nat.le_zero.mp hi
        rw [hi0] at h
        exact h
  | n + 1, hc, he, hm, ho => by
    classical
    obtain ⟨B, hB, hlen, hvert, hedge⟩ := exists_isCyc_chain hs C u v n
      (fun i hi => hc i (by omega)) (fun i h1 _ => he i h1 (by omega))
      (fun i h1 _ => hm i h1 (by omega)) (fun i h1 _ => ho i h1 (by omega))
    have hcn : IsCyc r (C (n + 1)) := hc (n + 1) le_rfl
    have he' : s(u (n + 1), v (n + 1)) ∈ cycEdges (C (n + 1)) := he (n + 1) (by omega) le_rfl
    obtain ⟨j0, ⟨hj0, hej0⟩, huniq⟩ := ho (n + 1) (by omega) le_rfl
    -- the glued edge is an edge of the boundary `B`
    have heB : s(u (n + 1), v (n + 1)) ∈ cycEdges B := by
      rw [hedge]
      refine ⟨⟨j0, by omega, hej0⟩, fun i h1 hi heq => ?_⟩
      obtain ⟨j', ⟨hj'lt, hej'⟩, _⟩ := ho i h1 (by omega)
      have e1 : j' = j0 := huniq j' ⟨by omega, by rw [heq]; exact hej'⟩
      have e2 : i = j0 := huniq i ⟨by omega, by rw [heq]; exact he i h1 (by omega)⟩
      omega
    -- the new cycle meets the boundary only in the ends of the glued edge
    have hcommon : ∀ x, x ∈ B → x ∈ C (n + 1) → x = u (n + 1) ∨ x = v (n + 1) := by
      intro x hxB hxC
      obtain ⟨i, hi, hxi⟩ := (hvert x).mp hxB
      exact hm (n + 1) (by omega) le_rfl x hxC ⟨i, by omega, hxi⟩
    obtain ⟨B', hB'c, hB'len, hB'mem, hB'E⟩ := exists_isCyc_glue hs hB hcn heB he' hcommon
    refine ⟨B', hB'c, ?_, ?_, ?_⟩
    · have hsum : ∑ i ∈ Finset.range (n + 1 + 1), (C i).length =
          ∑ i ∈ Finset.range (n + 1), (C i).length + (C (n + 1)).length :=
        Finset.sum_range_succ _ _
      rw [hsum]
      omega
    · intro x
      rw [hB'mem x, hvert x]
      constructor
      · rintro (⟨i, hi, h⟩ | h)
        · exact ⟨i, by omega, h⟩
        · exact ⟨n + 1, le_rfl, h⟩
      · rintro ⟨i, hi, h⟩
        rcases Nat.lt_or_ge i (n + 1) with h' | h'
        · exact Or.inl ⟨i, by omega, h⟩
        · have hi' : i = n + 1 := by omega
          rw [hi'] at h
          exact Or.inr h
    · intro e
      have hndB : (cycEdges B).Nodup := nodup_cycEdges hB.2.1 hB.1
      have hndC : (cycEdges (C (n + 1))).Nodup := nodup_cycEdges hcn.2.1 hcn.1
      -- an edge of `C (n + 1)` other than the glued edge is not a glued edge of an earlier step
      have hK : e ∈ cycEdges (C (n + 1)) → e ≠ s(u (n + 1), v (n + 1)) →
          ∀ i, 1 ≤ i → i ≤ n → e ≠ s(u i, v i) := by
        intro hF hD i h1 hi heq
        have hF' : s(u i, v i) ∈ cycEdges (C (n + 1)) := heq ▸ hF
        have hiC : s(u i, v i) ∈ cycEdges (C i) := he i h1 (by omega)
        have hui : u i ∈ B := (hvert (u i)).mpr ⟨i, hi, (mem_of_mem_cycEdges hiC).1⟩
        have hvi : v i ∈ B := (hvert (v i)).mpr ⟨i, hi, (mem_of_mem_cycEdges hiC).2⟩
        have huC : u i ∈ C (n + 1) := (mem_of_mem_cycEdges hF').1
        have hvC : v i ∈ C (n + 1) := (mem_of_mem_cycEdges hF').2
        have hne : u i ≠ v i :=
          ne_of_mem_cycEdges (hc i (by omega)).2.1 (hc i (by omega)).1 hiC
        apply hD
        rw [heq]
        rcases hcommon (u i) hui huC with h1' | h1' <;>
          rcases hcommon (v i) hvi hvC with h2' | h2'
        · exact absurd (h1'.trans h2'.symm) hne
        · rw [h1', h2']
        · rw [h1', h2', Sym2.eq_swap]
        · exact absurd (h1'.trans h2'.symm) hne
      have hEx : (∃ i ≤ n + 1, e ∈ cycEdges (C i)) ↔
          (∃ i ≤ n, e ∈ cycEdges (C i)) ∨ e ∈ cycEdges (C (n + 1)) := by
        constructor
        · rintro ⟨i, hi, h⟩
          rcases Nat.lt_or_ge i (n + 1) with h' | h'
          · exact Or.inl ⟨i, by omega, h⟩
          · have hi' : i = n + 1 := by omega
            rw [hi'] at h
            exact Or.inr h
        · rintro (⟨i, hi, h⟩ | h)
          · exact ⟨i, by omega, h⟩
          · exact ⟨n + 1, le_rfl, h⟩
      have hAll : (∀ i, 1 ≤ i → i ≤ n + 1 → e ≠ s(u i, v i)) ↔
          (∀ i, 1 ≤ i → i ≤ n → e ≠ s(u i, v i)) ∧ e ≠ s(u (n + 1), v (n + 1)) := by
        constructor
        · intro h
          exact ⟨fun i h1 h2 => h i h1 (by omega), h (n + 1) (by omega) le_rfl⟩
        · rintro ⟨h1, h2⟩ i hi1 hi2
          rcases Nat.lt_or_ge i (n + 1) with h' | h'
          · exact h1 i hi1 (by omega)
          · have hi' : i = n + 1 := by omega
            rw [hi']
            exact h2
      rw [hB'E.mem_iff, List.mem_append, hndB.mem_erase_iff, hndC.mem_erase_iff, hedge e, hEx,
        hAll]
      constructor
      · rintro (⟨hD, ⟨hA, hBc⟩⟩ | ⟨hD, hF⟩)
        · exact ⟨Or.inl hA, ⟨hBc, hD⟩⟩
        · exact ⟨Or.inr hF, ⟨hK hF hD, hD⟩⟩
      · rintro ⟨hAF, ⟨hBc, hD⟩⟩
        rcases hAF with hA | hF
        · exact Or.inl ⟨hD, ⟨hA, hBc⟩⟩
        · exact Or.inr ⟨hD, hF⟩

/-- A cycle list of a graph is a cycle of Mathlib's `Walk` (with the same length). -/
theorem exists_walk_isCycle_length {V : Type*} {G : SimpleGraph V} {l : List V}
    (hl : IsCyc G.Adj l) : ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = l.length :=
  Erdos64.exists_walk_isCycle_of_isCyc hl

end Erdos64.Planar.CycleList
