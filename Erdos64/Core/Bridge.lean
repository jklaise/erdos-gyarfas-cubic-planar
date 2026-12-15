/-
Erdős Problem 64, chord-diagram core: from a Hamiltonian cubic graph to its diagram.
This file does not use Mathlib.
-/
module

public import Erdos64.Core.Main

/-!
# From a Hamiltonian cubic graph to its diagram

A graph is a relation `adj` on a type `α`. A Hamiltonian cycle is a function `f : Nat → α` with a
length `V`: the vertices `f 0, …, f (V - 1)` are all vertices, each one time, and consecutive
vertices are adjacent (also `f (V - 1)` and `f 0`).

* `Erdos64.IsHamCubic adj V f`: the graph is cubic, and `f` is a Hamiltonian cycle of length `V`.
* `Erdos64.IsHamCubic.exists_diagram`: the diagram of the graph. The chord at `i` goes to the
  position of the third neighbour of `f i`.
* `Erdos64.IsHamCubic.isCyc_map`: a cycle of the diagram gives a cycle of the graph.
* `Erdos64.IsHamCubic.exists_isCyc_inU`: Theorem H. A Hamiltonian cubic graph has a cycle with its
  length in the set `U`. The predicate `Erdos64.InU` of `Erdos64/Arith/Basic.lean` is this set:
  `InU l` says that `3 ≤ l` and that some power of two is between `2 * l` and `3 * l`.
-/

@[expose] public section

namespace Erdos64

universe u

/-- The graph with the adjacency relation `adj` is cubic, and `f 0, …, f (V - 1)` is a Hamiltonian
cycle. -/
structure IsHamCubic {α : Type u} (adj : α → α → Prop) (V : Nat) (f : Nat → α) : Prop where
  /-- No vertex is two times in the cycle. -/
  inj : ∀ i j, i < V → j < V → f i = f j → i = j
  /-- Each vertex is in the cycle. -/
  surj : ∀ a, ∃ i, i < V ∧ f i = a
  /-- Consecutive vertices of the cycle are adjacent. -/
  step : ∀ i, i + 1 < V → adj (f i) (f (i + 1))
  /-- The last vertex of the cycle is adjacent to the first vertex. -/
  wrap : ∀ i, i + 1 = V → adj (f i) (f 0)
  /-- The relation is symmetric. -/
  symm : ∀ a b, adj a b → adj b a
  /-- No vertex is adjacent to itself. -/
  irrefl : ∀ a, ¬ adj a a
  /-- Each vertex has exactly three neighbours. -/
  cubic : ∀ a, ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∀ b, adj a b ↔ (b = x ∨ b = y ∨ b = z)

namespace Bridge

/-- The next position on the cycle `0, …, V - 1`: `i + 1`, and `0` after the last position. -/
def nxt (V i : Nat) : Nat := if i + 1 < V then i + 1 else 0

/-- The previous position on the cycle `0, …, V - 1`: `i - 1`, and `V - 1` before `0`. -/
def prv (V i : Nat) : Nat := if i = 0 then V - 1 else i - 1

theorem nxt_lt {V i : Nat} (hi : i < V) : nxt V i < V := by
  unfold nxt
  split <;> omega

theorem prv_lt {V i : Nat} (hi : i < V) : prv V i < V := by
  unfold prv
  split <;> omega

theorem nxt_prv {V i : Nat} (hi : i < V) : nxt V (prv V i) = i := by
  unfold nxt prv
  repeat' (first | split | split at *)
  all_goals omega

theorem prv_nxt {V i : Nat} (hi : i < V) : prv V (nxt V i) = i := by
  unfold nxt prv
  repeat' (first | split | split at *)
  all_goals omega

theorem nxt_ne_prv {V i : Nat} (h3 : 3 ≤ V) (hi : i < V) : nxt V i ≠ prv V i := by
  unfold nxt prv
  repeat' (first | split | split at *)
  all_goals omega

theorem nxt_succ {V i : Nat} (h : i + 1 < V) : nxt V i = i + 1 := by
  unfold nxt
  exact ite_eq_left h

theorem nxt_last {V i : Nat} (h : i + 1 = V) : nxt V i = 0 := by
  unfold nxt
  exact ite_eq_right (by omega)

theorem prv_zero {V : Nat} : prv V 0 = V - 1 := by
  unfold prv
  exact ite_eq_left rfl

theorem prv_of_ne {V i : Nat} (h : i ≠ 0) : prv V i = i - 1 := by
  unfold prv
  exact ite_eq_right h

theorem nxt_cases {V i j : Nat} (hi : i < V) (e : j = nxt V i) :
    j = i + 1 ∨ (j = 0 ∧ i + 1 = V) := by
  unfold nxt at e
  split at e <;> omega

theorem prv_cases {V i j : Nat} (hi : i < V) (e : j = prv V i) :
    i = j + 1 ∨ (i = 0 ∧ j + 1 = V) := by
  unfold prv at e
  split at e <;> omega

theorem ne_of_adj {α : Type u} {adj : α → α → Prop} (hirr : ∀ a, ¬adj a a) {a b : α}
    (hab : adj a b) : a ≠ b := by
  intro e
  rw [e] at hab
  exact hirr b hab

theorem ne_of_pos {α : Type u} {f : Nat → α} {i j : Nat} {a b : α} (hi : f i = a)
    (hj : f j = b) (hab : a ≠ b) : i ≠ j :=
  fun e => hab (hi.symm.trans ((congrArg f e).trans hj))

theorem f_eq_iff {α : Type u} {adj : α → α → Prop} {V : Nat} {f : Nat → α}
    (h : IsHamCubic adj V f) {i j : Nat} (hi : i < V) (hj : j < V) : f i = f j ↔ i = j :=
  ⟨h.inj i j hi hj, fun e => congrArg f e⟩

theorem adj_nxt {α : Type u} {adj : α → α → Prop} {V : Nat} {f : Nat → α}
    (h : IsHamCubic adj V f) {i : Nat} (hi : i < V) : adj (f i) (f (nxt V i)) := by
  by_cases h1 : i + 1 < V
  · rw [nxt_succ h1]
    exact h.step i h1
  · have h2 : nxt V i = 0 := nxt_last (by omega)
    rw [h2]
    exact h.wrap i (by omega)

theorem adj_prv {α : Type u} {adj : α → α → Prop} {V : Nat} {f : Nat → α}
    (h : IsHamCubic adj V f) {i : Nat} (hi : i < V) : adj (f i) (f (prv V i)) := by
  by_cases h0 : i = 0
  · have e : prv V i = V - 1 := by
      unfold prv
      exact ite_eq_left h0
    rw [e, h0]
    exact h.symm _ _ (h.wrap (V - 1) (by omega))
  · rw [prv_of_ne h0]
    have hs := h.step (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at hs
    exact h.symm _ _ hs

theorem four_le {α : Type u} {adj : α → α → Prop} {V : Nat} {f : Nat → α}
    (h : IsHamCubic adj V f) : 4 ≤ V := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hn⟩ := h.cubic (f 0)
  have hx : adj (f 0) x := (hn x).2 (Or.inl rfl)
  have hy : adj (f 0) y := (hn y).2 (Or.inr (Or.inl rfl))
  have hz : adj (f 0) z := (hn z).2 (Or.inr (Or.inr rfl))
  obtain ⟨q, hq, hqa⟩ := h.surj (f 0)
  obtain ⟨p, hp, hpx⟩ := h.surj x
  obtain ⟨r, hr, hry⟩ := h.surj y
  obtain ⟨s, hs, hsz⟩ := h.surj z
  have d1 := ne_of_pos hqa hpx (ne_of_adj h.irrefl hx)
  have d2 := ne_of_pos hqa hry (ne_of_adj h.irrefl hy)
  have d3 := ne_of_pos hqa hsz (ne_of_adj h.irrefl hz)
  have d4 := ne_of_pos hpx hry hxy
  have d5 := ne_of_pos hpx hsz hxz
  have d6 := ne_of_pos hry hsz hyz
  omega

theorem exists_third_elt {α : Type u} {x y z p q : α} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : ∃ c : α, (c = x ∨ c = y ∨ c = z) ∧ c ≠ p ∧ c ≠ q := by
  by_cases h1 : x ≠ p ∧ x ≠ q
  · exact ⟨x, Or.inl rfl, h1.1, h1.2⟩
  by_cases h2 : y ≠ p ∧ y ≠ q
  · exact ⟨y, Or.inr (Or.inl rfl), h2.1, h2.2⟩
  exact ⟨z, Or.inr (Or.inr rfl), by grind, by grind⟩

theorem three_iff {α : Type u} {x y z p q c : α} (hp : p = x ∨ p = y ∨ p = z)
    (hq : q = x ∨ q = y ∨ q = z) (hc : c = x ∨ c = y ∨ c = z) (hpq : p ≠ q)
    (hpc : p ≠ c) (hqc : q ≠ c) (b : α) :
    (b = x ∨ b = y ∨ b = z) ↔ (b = p ∨ b = q ∨ b = c) := by
  grind

theorem exists_third_vertex {α : Type u} {adj : α → α → Prop} {V : Nat} {f : Nat → α}
    (h : IsHamCubic adj V f) (i : Nat) :
    ∃ c : α, i < V → (c ≠ f (nxt V i) ∧ c ≠ f (prv V i) ∧
      ∀ b : α, adj (f i) b ↔ (b = f (nxt V i) ∨ b = f (prv V i) ∨ b = c)) := by
  by_cases hi : i < V
  · obtain ⟨x, y, z, hxy, hxz, hyz, hn⟩ := h.cubic (f i)
    have h4 := four_le h
    have hu := (hn (f (nxt V i))).1 (adj_nxt h hi)
    have hw := (hn (f (prv V i))).1 (adj_prv h hi)
    have hne : f (nxt V i) ≠ f (prv V i) := fun e =>
      nxt_ne_prv (by omega) hi (h.inj _ _ (nxt_lt hi) (prv_lt hi) e)
    obtain ⟨c, hc, hcu, hcw⟩ :=
      exists_third_elt (p := f (nxt V i)) (q := f (prv V i)) hxy hxz hyz
    exact ⟨c, fun _ => ⟨hcu, hcw,
      fun b => (hn b).trans (three_iff hu hw hc hne hcu.symm hcw.symm b)⟩⟩
  · exact ⟨f 0, fun h' => absurd h' hi⟩

/-- The third neighbour of the vertex `f i`: a neighbour other than `f (nxt i)` and `f (prv i)`. -/
noncomputable def third {α : Type u} {adj : α → α → Prop} {V : Nat} {f : Nat → α}
    (h : IsHamCubic adj V f) (i : Nat) : α :=
  Classical.choose (exists_third_vertex h i)

theorem third_spec {α : Type u} {adj : α → α → Prop} {V : Nat} {f : Nat → α}
    (h : IsHamCubic adj V f) {i : Nat} (hi : i < V) :
    third h i ≠ f (nxt V i) ∧ third h i ≠ f (prv V i) ∧
      ∀ b : α, adj (f i) b ↔ (b = f (nxt V i) ∨ b = f (prv V i) ∨ b = third h i) :=
  Classical.choose_spec (exists_third_vertex h i) hi

/-- A position of the vertex `a`: an index below `V` where the cycle visits `a`. -/
noncomputable def posOf {α : Type u} {adj : α → α → Prop} {V : Nat} {f : Nat → α}
    (h : IsHamCubic adj V f) (a : α) : Nat :=
  Classical.choose (h.surj a)

theorem posOf_spec {α : Type u} {adj : α → α → Prop} {V : Nat} {f : Nat → α}
    (h : IsHamCubic adj V f) (a : α) : posOf h a < V ∧ f (posOf h a) = a :=
  Classical.choose_spec (h.surj a)

theorem sigma_spec {α : Type u} {adj : α → α → Prop} {V : Nat} {f : Nat → α}
    (h : IsHamCubic adj V f) {i : Nat} (hi : i < V) :
    posOf h (third h i) < V ∧ adj (f i) (f (posOf h (third h i))) ∧
      f (posOf h (third h i)) ≠ f (nxt V i) ∧ f (posOf h (third h i)) ≠ f (prv V i) := by
  obtain ⟨hs1, hs2⟩ := posOf_spec h (third h i)
  obtain ⟨ht1, ht2, ht3⟩ := third_spec h hi
  refine ⟨hs1, ?_, ?_, ?_⟩
  · rw [hs2]
    exact (ht3 (third h i)).2 (Or.inr (Or.inr rfl))
  · rw [hs2]
    exact ht1
  · rw [hs2]
    exact ht2

theorem nb_iff {α : Type u} {adj : α → α → Prop} {V : Nat} {f : Nat → α}
    (h : IsHamCubic adj V f) (σ : Nat → Nat)
    (hσ : ∀ i, i < V → σ i < V ∧ adj (f i) (f (σ i)) ∧ f (σ i) ≠ f (nxt V i) ∧
      f (σ i) ≠ f (prv V i)) {i j : Nat} (hi : i < V) (hj : j < V) :
    adj (f i) (f j) ↔ (j = nxt V i ∨ j = prv V i ∨ j = σ i) := by
  have h4 := four_le h
  obtain ⟨hs, ha, hu, hw⟩ := hσ i hi
  obtain ⟨x, y, z, -, -, -, hn⟩ := h.cubic (f i)
  have hne : f (nxt V i) ≠ f (prv V i) := fun e =>
    nxt_ne_prv (by omega) hi (h.inj _ _ (nxt_lt hi) (prv_lt hi) e)
  have key := three_iff ((hn _).1 (adj_nxt h hi)) ((hn _).1 (adj_prv h hi)) ((hn _).1 ha)
    hne (fun e => hu e.symm) (fun e => hw e.symm)
  refine (hn (f j)).trans ((key (f j)).trans (or_congr ?_ (or_congr ?_ ?_)))
  · exact f_eq_iff h hj (nxt_lt hi)
  · exact f_eq_iff h hj (prv_lt hi)
  · exact f_eq_iff h hj hs

theorem diagram_of_spec {α : Type u} {adj : α → α → Prop} {V : Nat} {f : Nat → α}
    (h : IsHamCubic adj V f) (σ : Nat → Nat)
    (hσ : ∀ i, i < V → σ i < V ∧ adj (f i) (f (σ i)) ∧ f (σ i) ≠ f (nxt V i) ∧
      f (σ i) ≠ f (prv V i)) :
    IsDiagram V σ ∧ (∀ i, i < V → σ i ≠ i) ∧
      ∀ i j, i < V → j < V → (adj (f i) (f j) ↔ DAdj V σ i j) := by
  have h0 : 0 < V := by
    have := four_le h
    omega
  have hlt : ∀ i, i < V → σ i < V := fun i hi => (hσ i hi).1
  have hfix : ∀ i, i < V → σ i ≠ i := by
    intro i hi e
    have ha := (hσ i hi).2.1
    rw [e] at ha
    exact h.irrefl (f i) ha
  have hd : IsDiagram V σ := by
    refine ⟨hlt, ?_, ?_, ?_⟩
    · intro i hi
      have hsi := hlt i hi
      have hadj : adj (f (σ i)) (f i) := h.symm _ _ (hσ i hi).2.1
      rcases (nb_iff h σ hσ hsi hi).1 hadj with e | e | e
      · have e2 : prv V i = σ i := by
          have := prv_nxt hsi
          rw [← e] at this
          exact this
        exact absurd (by rw [e2]) (hσ i hi).2.2.2
      · have e2 : nxt V i = σ i := by
          have := nxt_prv hsi
          rw [← e] at this
          exact this
        exact absurd (by rw [e2]) (hσ i hi).2.2.1
      · exact e.symm
    · intro i hi e
      by_cases hs : i + 1 < V
      · apply (hσ i hi).2.2.1
        rw [nxt_succ hs, e]
      · have := hlt i hi
        omega
    · intro e
      apply (hσ 0 h0).2.2.2
      rw [e, prv_zero]
  refine ⟨hd, hfix, ?_⟩
  intro i j hi hj
  unfold DAdj
  constructor
  · intro hadj
    rcases (nb_iff h σ hσ hi hj).1 hadj with e | e | e
    · rcases nxt_cases hi e with e' | ⟨e1, e2⟩
      · exact ⟨hi, hj, Or.inl e'⟩
      · exact ⟨hi, hj, Or.inr (Or.inr (Or.inr (Or.inl ⟨e1, e2⟩)))⟩
    · rcases prv_cases hi e with e' | ⟨e1, e2⟩
      · exact ⟨hi, hj, Or.inr (Or.inl e')⟩
      · exact ⟨hi, hj, Or.inr (Or.inr (Or.inl ⟨e1, e2⟩))⟩
    · exact ⟨hi, hj, Or.inr (Or.inr (Or.inr (Or.inr
        ⟨e.symm, fun e' => hfix i hi (by omega)⟩)))⟩
  · rintro ⟨-, -, hc⟩
    rcases hc with e | e | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, -⟩
    · have hnj : nxt V i = j := by
        rw [nxt_succ (show i + 1 < V by omega)]
        omega
      have hh := adj_nxt h hi
      rw [hnj] at hh
      exact hh
    · have hpj : prv V i = j := by
        rw [prv_of_ne (show i ≠ 0 by omega)]
        omega
      have hh := adj_prv h hi
      rw [hpj] at hh
      exact hh
    · have hpj : prv V i = j := by
        rw [e1, prv_zero]
        omega
      have hh := adj_prv h hi
      rw [hpj] at hh
      exact hh
    · have hnj : nxt V i = j := by
        rw [nxt_last e2]
        omega
      have hh := adj_nxt h hi
      rw [hnj] at hh
      exact hh
    · have hh := (hσ i hi).2.1
      rw [e1] at hh
      exact hh

theorem lt_of_mem_cyc {V : Nat} {σ : Nat → Nat} (l : List Nat) (hlen : 3 ≤ l.length)
    (hp : IsPath (DAdj V σ) l) (x : Nat) (hx : x ∈ l) : x < V := by
  cases l with
  | nil => simp at hlen
  | cons a l' =>
    cases l' with
    | nil => simp at hlen
    | cons b l'' => exact Rot.lt_of_mem_isPath V σ a (b :: l'') hp (List.cons_ne_nil _ _) x hx

theorem isPath_map_of {α : Type u} {r : Nat → Nat → Prop} {r' : α → α → Prop}
    (f : Nat → α) (hf : ∀ a b, r a b → r' (f a) (f b)) :
    ∀ l : List Nat, IsPath r l → IsPath r' (l.map f)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, hp => by
      have hp' : r a b ∧ IsPath r (b :: l) := hp
      show r' (f a) (f b) ∧ IsPath r' (f b :: l.map f)
      exact ⟨hf a b hp'.1, isPath_map_of f hf (b :: l) hp'.2⟩

theorem exists_of_map_head? {α : Type u} {f : Nat → α} {l : List Nat} {c : α}
    (hc : (l.map f).head? = some c) : ∃ a, l.head? = some a ∧ f a = c := by
  cases l with
  | nil => simp at hc
  | cons x xs => exact ⟨x, rfl, by simpa using hc⟩

theorem exists_of_map_getLast? {α : Type u} {f : Nat → α} {l : List Nat} {c : α}
    (hc : (l.map f).getLast? = some c) : ∃ b, l.getLast? = some b ∧ f b = c := by
  rw [List.getLast?_map, Option.map_eq_some_iff] at hc
  exact hc

end Bridge

open Bridge

/-- The diagram of a Hamiltonian cubic graph. -/
theorem IsHamCubic.exists_diagram {α : Type u} {adj : α → α → Prop} {V : Nat} {f : Nat → α}
    (h : IsHamCubic adj V f) :
    4 ≤ V ∧ ∃ σ : Nat → Nat, IsDiagram V σ ∧ (∀ i, i < V → σ i ≠ i) ∧
      ∀ i j, i < V → j < V → (adj (f i) (f j) ↔ DAdj V σ i j) := by
  have h4 := four_le h
  obtain ⟨hd, hfix, hiff⟩ :=
    diagram_of_spec h (fun i => posOf h (third h i)) (fun i hi => sigma_spec h hi)
  exact ⟨h4, _, hd, hfix, hiff⟩

/-- A cycle of the diagram gives a cycle of the graph, with the same length. -/
theorem IsHamCubic.isCyc_map {α : Type u} {adj : α → α → Prop} {V : Nat} {f : Nat → α}
    (h : IsHamCubic adj V f) {σ : Nat → Nat}
    (hσ : ∀ i j, i < V → j < V → (adj (f i) (f j) ↔ DAdj V σ i j)) {l : List Nat}
    (hl : IsCyc (DAdj V σ) l) : IsCyc adj (l.map f) := by
  unfold IsCyc at hl ⊢
  obtain ⟨hlen, hnd, hp, hcl⟩ := hl
  have hlt : ∀ x ∈ l, x < V := fun x hx => lt_of_mem_cyc l hlen hp x hx
  have hnd' : List.Pairwise (fun a b => a ≠ b) l := hnd
  have hnd2 : List.Pairwise (fun a b => f a ≠ f b) l :=
    List.Pairwise.imp_of_mem (R := fun a b => a ≠ b) (S := fun a b => f a ≠ f b)
      (fun ha hb hne heq => hne (h.inj _ _ (hlt _ ha) (hlt _ hb) heq)) hnd'
  have hpath : IsPath adj (l.map f) :=
    isPath_map_of (r := DAdj V σ) (r' := adj) f
      (fun a b hab => (hσ a b (And.left hab) (And.left (And.right hab))).2 hab) l hp
  refine ⟨by simpa using hlen, ?_, hpath, ?_⟩
  · exact List.pairwise_map.2 hnd2
  · intro a' b' ha' hb'
    obtain ⟨a, ha, rfl⟩ := exists_of_map_head? ha'
    obtain ⟨b, hb, rfl⟩ := exists_of_map_getLast? hb'
    have hd := hcl a b ha hb
    exact (hσ b a (And.left hd) (And.left (And.right hd))).2 hd

/-- Theorem H: a Hamiltonian cubic graph has a cycle with its length in the set `U` (see
`Erdos64.InU`). -/
theorem IsHamCubic.exists_isCyc_inU {α : Type u} {adj : α → α → Prop} {V : Nat} {f : Nat → α}
    (h : IsHamCubic adj V f) : ∃ l : List α, IsCyc adj l ∧ InU l.length := by
  obtain ⟨h4, σ, hd, hfix, hiff⟩ := h.exists_diagram
  obtain ⟨l, hl, hU⟩ := hasUCycle_of_noHole h4 hd hfix
  refine ⟨l.map f, h.isCyc_map hiff hl, ?_⟩
  rw [List.length_map]
  exact hU

end Erdos64
