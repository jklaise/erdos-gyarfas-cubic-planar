/-
Erdős Problem 64, chord-diagram core: cycles of a triangle replacement.
This file does not use Mathlib.
-/
module

public import Erdos64.Core.Defs

/-!
# Cycles of a triangle replacement

Source: `CORE_2026-11-12.md`, Lemma 1.1 (the direction from `H` to `T(H)`).

The graph `T(H)` has one triangle for each vertex of a cubic graph `H`, and one edge between two
triangles for each edge of `H`. A cycle of `H` with `ℓ` vertices gives a cycle of `T(H)` with `L`
vertices for each `L` from `2 ℓ` to `3 ℓ`: the cycle of `T(H)` uses two or three vertices of each
triangle on its way.

This file has the statement in an abstract form, for relations on two types.

* `Erdos64.IsTriExp adjH adjG port`: the relation `adjG` contains a triangle replacement of the
  relation `adjH`. For an edge `u v` of `H`, the vertex `port u v` is the vertex of the triangle of
  `u` that has the edge to the triangle of `v`.
* `Erdos64.exists_isCyc_of_isTriExp`: the cycles of all lengths from `2 ℓ` to `3 ℓ`.
-/

@[expose] public section

namespace Erdos64

universe u v

/-- The relation `adjG` contains a triangle replacement of the relation `adjH`. For an edge `u v`
of `H`, the vertex `port u v` is the vertex of the triangle of `u` that has the edge to the
triangle of `v`. -/
structure IsTriExp {β : Type u} {α : Type v} (adjH : β → β → Prop) (adjG : α → α → Prop)
    (port : β → β → α) : Prop where
  /-- The edge of `G` between the triangles of `u` and `v`, for the edge `u v` of `H`. -/
  cross : ∀ u v, adjH u v → adjG (port u v) (port v u)
  /-- The edges of the triangle of `u`. -/
  tri : ∀ u v w, adjH u v → adjH u w → v ≠ w → adjG (port u v) (port u w)
  /-- Different ports are different vertices. -/
  inj : ∀ u v u' v', adjH u v → adjH u' v' → port u v = port u' v' → u = u' ∧ v = v'

namespace Lift

/-- The segment of the triangle of `u` from the port to `p` to the port to `s`. A long segment has
the third vertex `th u p s` in between. -/
def segOf {β : Type u} {α : Type v} (port : β → β → α) (th : β → β → β → β) (u p s : β)
    (long : Bool) : List α :=
  if long then [port u p, port u (th u p s), port u s] else [port u p, port u s]

/-- The chain `p, u_1, …, u_m, a` for the list `U = [u_1, …, u_m]`. Consecutive entries are related
by `adj`, and each entry differs from the entry two steps before it. -/
def OkChain {β : Type u} (adj : β → β → Prop) : β → List β → β → Prop
  | _, [], _ => True
  | p, [u], a => adj p u ∧ adj u a ∧ p ≠ a
  | p, u :: v :: rest, a => adj p u ∧ p ≠ v ∧ OkChain adj u (v :: rest) a

/-- The segments of the vertices `U`, with the predecessor `p` of the first vertex, the vertex `a`
after the last one, and `k` long segments at the start. -/
def liftAux {β : Type u} {α : Type v} (port : β → β → α) (th : β → β → β → β) :
    β → β → List β → Nat → List α
  | _, _, [], _ => []
  | p, a, [u], k => segOf port th u p a (decide (0 < k))
  | p, a, u :: v :: rest, k =>
    segOf port th u p v (decide (0 < k)) ++ liftAux port th u a (v :: rest) (k - 1)

/-- A path that starts with the entry `x` is a link from `x` and a path. -/
theorem isPath_cons_iff {γ : Type u} {r : γ → γ → Prop} {x : γ} {l : List γ} :
    IsPath r (x :: l) ↔ (∀ b, l.head? = some b → r x b) ∧ IsPath r l := by
  cases l with
  | nil => simp [IsPath]
  | cons c l => simp [IsPath]

/-- Concatenation of two paths, with a link from the last entry of the first to the first entry of
the second. -/
theorem isPath_append_gen {γ : Type u} {r : γ → γ → Prop} (l2 : List γ) :
    ∀ l1 : List γ, IsPath r l1 → IsPath r l2 →
      (∀ a b, l1.getLast? = some a → l2.head? = some b → r a b) → IsPath r (l1 ++ l2) := by
  intro l1
  induction l1 with
  | nil =>
    intro _ h2 _
    simpa using h2
  | cons x t ih =>
    intro h1 h2 hl
    rw [List.cons_append, isPath_cons_iff]
    cases t with
    | nil =>
      refine ⟨fun b hb => hl x b (by simp) hb, ?_⟩
      simpa using h2
    | cons y t' =>
      have h1' := isPath_cons_iff.mp h1
      have hxy : r x y := h1'.1 y (by simp)
      have ih' := ih h1'.2 h2
        (fun a b ha hb => hl a b (by rw [List.getLast?_cons_cons]; exact ha) hb)
      refine ⟨fun b hb => ?_, ih'⟩
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
      subst hb
      exact hxy

/-- Appending the entry `x` to a path, with a link from its last entry. -/
theorem isPath_snoc {γ : Type u} {r : γ → γ → Prop} (x : γ) {l : List γ} (hl : IsPath r l)
    {b : γ} (hb : l.getLast? = some b) (hr : r b x) : IsPath r (l ++ [x]) := by
  refine isPath_append_gen [x] l hl (by simp [IsPath]) ?_
  intro a c ha hc
  have hab : a = b := Option.some.inj (ha.symm.trans hb)
  have hcx : c = x := by simpa using hc.symm
  subst hab hcx
  exact hr

/-- The entry after the first entry of a chain is related to it. -/
theorem okChain_adj_head {β : Type u} {adj : β → β → Prop} {p u a : β} {rest : List β}
    (hok : OkChain adj p (u :: rest) a) : adj p u := by
  cases rest with
  | nil => exact (show adj p u ∧ adj u a ∧ p ≠ a from hok).1
  | cons v rest' => exact (show adj p u ∧ p ≠ v ∧ OkChain adj u (v :: rest') a from hok).1

/-- A path with no repetition is a chain. -/
theorem okChain_of_path {β : Type u} {adj : β → β → Prop} :
    ∀ (V : List β) (p a : β), IsPath adj (p :: (V ++ [a])) → (p :: V).Nodup → a ∉ V →
      (∀ w, V = [w] → p ≠ a) → OkChain adj p V a := by
  intro V
  induction V with
  | nil =>
    intro p a _ _ _ _
    exact trivial
  | cons u V' ih =>
    intro p a hpath hnd ha hpa
    cases V' with
    | nil =>
      have h' : adj p u ∧ adj u a ∧ True := hpath
      show adj p u ∧ adj u a ∧ p ≠ a
      exact ⟨h'.1, h'.2.1, hpa u rfl⟩
    | cons v V'' =>
      have h' : adj p u ∧ IsPath adj (u :: ((v :: V'') ++ [a])) := hpath
      obtain ⟨hpnot, hnd'⟩ := List.nodup_cons.mp hnd
      have hpv : p ≠ v := fun e => hpnot (by simp [e])
      have ha' : a ∉ v :: V'' := fun e => ha (List.mem_cons.mpr (Or.inr e))
      have hua : u ≠ a := fun e => ha (by simp [e])
      have ih' := ih u a h'.2 hnd' ha' (fun _ _ => hua)
      show adj p u ∧ p ≠ v ∧ OkChain adj u (v :: V'') a
      exact ⟨h'.1, hpv, ih'⟩

/-- The last entry of a list `x :: U` with `U` nonempty is different from `x`, when there is no
repetition. -/
theorem last_ne_of_nodup {γ : Type u} (U : List γ) (x b : γ) (hnd : (x :: U).Nodup)
    (hne : U ≠ []) (hb : (x :: U).getLast? = some b) : b ≠ x := by
  cases U with
  | nil => exact absurd rfl hne
  | cons y U' =>
    cases U' with
    | nil =>
      have hyb : y = b := by simpa using hb
      subst hyb
      exact fun e => (List.nodup_cons.mp hnd).1 (by simp [e])
    | cons z U'' =>
      have hb' := hb
      rw [List.getLast?_cons_cons] at hb'
      have hbmem : b ∈ y :: z :: U'' := List.mem_of_mem_getLast? (by rw [hb']; simp)
      exact fun e => (List.nodup_cons.mp hnd).1 (by rw [← e]; exact hbmem)

/-- The entry `x` of a segment is the port to `p`, the third vertex, or the port to `s`. -/
theorem segOf_head {β : Type u} {α : Type v} {port : β → β → α} {th : β → β → β → β}
    {u p s : β} {long : Bool} : (segOf port th u p s long).head? = some (port u p) := by
  cases long <;> simp [segOf]

/-- A segment ends at the port to `s`. -/
theorem segOf_getLast {β : Type u} {α : Type v} {port : β → β → α} {th : β → β → β → β}
    {u p s : β} {long : Bool} : (segOf port th u p s long).getLast? = some (port u s) := by
  cases long <;> simp [segOf]

/-- A long segment has three entries, a short segment has two. -/
theorem segOf_length {β : Type u} {α : Type v} {port : β → β → α} {th : β → β → β → β}
    {u p s : β} {long : Bool} : (segOf port th u p s long).length = if long then 3 else 2 := by
  cases long <;> simp [segOf]

/-- The entries of a segment are different. -/
theorem segOf_nodup {β : Type u} {α : Type v} {adjH : β → β → Prop} {adjG : α → α → Prop}
    {port : β → β → α} {th : β → β → β → β} (h : IsTriExp adjH adjG port)
    (hth : ∀ u p s : β, adjH u p → adjH u s → p ≠ s →
      adjH u (th u p s) ∧ th u p s ≠ p ∧ th u p s ≠ s)
    {u p s : β} (hp : adjH u p) (hs : adjH u s) (hps : p ≠ s) (long : Bool) :
    (segOf port th u p s long).Nodup := by
  have hps' : port u p ≠ port u s := fun e => hps (h.inj u p u s hp hs e).2
  cases long with
  | false => simp [segOf, hps']
  | true =>
    obtain ⟨hx, hxp, hxs⟩ := hth u p s hp hs hps
    have h1 : port u p ≠ port u (th u p s) :=
      fun e => hxp (h.inj u p u (th u p s) hp hx e).2.symm
    have h2 : port u (th u p s) ≠ port u s :=
      fun e => hxs (h.inj u (th u p s) u s hx hs e).2
    simp [segOf, hps', h1, h2]

/-- A segment is a path of the triangle replacement. -/
theorem segOf_path {β : Type u} {α : Type v} {adjH : β → β → Prop} {adjG : α → α → Prop}
    {port : β → β → α} {th : β → β → β → β} (h : IsTriExp adjH adjG port)
    (hth : ∀ u p s : β, adjH u p → adjH u s → p ≠ s →
      adjH u (th u p s) ∧ th u p s ≠ p ∧ th u p s ≠ s)
    {u p s : β} (hp : adjH u p) (hs : adjH u s) (hps : p ≠ s) (long : Bool) :
    IsPath adjG (segOf port th u p s long) := by
  cases long with
  | false => simp [segOf, IsPath, h.tri u p s hp hs hps]
  | true =>
    obtain ⟨hx, hxp, hxs⟩ := hth u p s hp hs hps
    simp [segOf, IsPath, h.tri u p (th u p s) hp hx (Ne.symm hxp),
      h.tri u (th u p s) s hx hs hxs]

/-- The entries of a segment are ports of its vertex `u`. -/
theorem segOf_mem {β : Type u} {α : Type v} {adjH : β → β → Prop} {port : β → β → α}
    {th : β → β → β → β}
    (hth : ∀ u p s : β, adjH u p → adjH u s → p ≠ s →
      adjH u (th u p s) ∧ th u p s ≠ p ∧ th u p s ≠ s)
    {u p s : β} (hp : adjH u p) (hs : adjH u s) (hps : p ≠ s) (long : Bool) {y : α}
    (hy : y ∈ segOf port th u p s long) : ∃ z, adjH u z ∧ y = port u z := by
  cases long with
  | false =>
    simp [segOf] at hy
    rcases hy with rfl | rfl
    · exact ⟨p, hp, rfl⟩
    · exact ⟨s, hs, rfl⟩
  | true =>
    obtain ⟨hx, _, _⟩ := hth u p s hp hs hps
    simp [segOf] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨p, hp, rfl⟩
    · exact ⟨th u p s, hx, rfl⟩
    · exact ⟨s, hs, rfl⟩

/-- The number of entries of the segments of `U`, with `k` long segments. -/
theorem liftAux_length {β : Type u} {α : Type v} {port : β → β → α} {th : β → β → β → β} :
    ∀ (U : List β) (p a : β) (k : Nat), k ≤ U.length →
      (liftAux port th p a U k).length = 2 * U.length + k := by
  intro U
  induction U with
  | nil =>
    intro p a k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp [liftAux]
  | cons u rest ih =>
    intro p a k hk
    cases rest with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hk ⊢
      simp only [liftAux, segOf_length, decide_eq_true_eq]
      split <;> omega
    | cons v rest' =>
      have hk' : k - 1 ≤ (v :: rest').length := by
        simp only [List.length_cons] at hk ⊢
        omega
      simp only [liftAux, List.length_append, segOf_length, decide_eq_true_eq]
      rw [ih u a (k - 1) hk']
      simp only [List.length_cons] at hk ⊢
      split <;> omega

/-- The first entry of the segments of `u :: rest` is the port of `u` to `p`. -/
theorem liftAux_head {β : Type u} {α : Type v} {port : β → β → α} {th : β → β → β → β}
    (u : β) (rest : List β) (p a : β) (k : Nat) :
    (liftAux port th p a (u :: rest) k).head? = some (port u p) := by
  cases rest with
  | nil => simp [liftAux, segOf_head]
  | cons v rest' => simp [liftAux, segOf_head]

/-- The last entry of the segments of `U` is the port of the last vertex to `a`. -/
theorem liftAux_getLast {β : Type u} {α : Type v} {port : β → β → α} {th : β → β → β → β} :
    ∀ (U : List β) (p a w : β) (k : Nat), U.getLast? = some w →
      (liftAux port th p a U k).getLast? = some (port w a) := by
  intro U
  induction U with
  | nil =>
    intro p a w k hw
    simp at hw
  | cons u rest ih =>
    intro p a w k hw
    cases rest with
    | nil =>
      have hu : u = w := by simpa using hw
      subst hu
      simp [liftAux, segOf_getLast]
    | cons v rest' =>
      have hw' : (v :: rest').getLast? = some w := by
        rw [List.getLast?_cons_cons] at hw
        exact hw
      simp only [liftAux]
      rw [List.getLast?_append, ih u a w (k - 1) hw']
      simp

/-- The segments of `U` form a path of the triangle replacement. -/
theorem liftAux_path {β : Type u} {α : Type v} {adjH : β → β → Prop} {adjG : α → α → Prop}
    {port : β → β → α} {th : β → β → β → β} (h : IsTriExp adjH adjG port)
    (hth : ∀ u p s : β, adjH u p → adjH u s → p ≠ s →
      adjH u (th u p s) ∧ th u p s ≠ p ∧ th u p s ≠ s)
    (hsymm : ∀ u v : β, adjH u v → adjH v u) :
    ∀ (U : List β) (p a : β) (k : Nat), OkChain adjH p U a →
      IsPath adjG (liftAux port th p a U k) := by
  intro U
  induction U with
  | nil =>
    intro p a k _
    simp [liftAux, IsPath]
  | cons u rest ih =>
    intro p a k hok
    cases rest with
    | nil =>
      have hok' : adjH p u ∧ adjH u a ∧ p ≠ a := hok
      simp only [liftAux]
      exact segOf_path h hth (hsymm p u hok'.1) hok'.2.1 hok'.2.2 _
    | cons v rest' =>
      have hok' : adjH p u ∧ p ≠ v ∧ OkChain adjH u (v :: rest') a := hok
      obtain ⟨h1, h2, h3⟩ := hok'
      simp only [liftAux]
      refine isPath_append_gen _ _ (segOf_path h hth (hsymm p u h1) (okChain_adj_head h3) h2 _)
        (ih u a (k - 1) h3) ?_
      intro x y hx hy
      rw [segOf_getLast] at hx
      rw [liftAux_head] at hy
      have hx' : port u v = x := Option.some.inj hx
      have hy' : port v u = y := Option.some.inj hy
      rw [← hx', ← hy']
      exact h.cross u v (okChain_adj_head h3)

/-- Every entry of the segments of `U` is a port of a vertex of `U`. -/
theorem liftAux_mem {β : Type u} {α : Type v} {adjH : β → β → Prop}
    {port : β → β → α} {th : β → β → β → β}
    (hth : ∀ u p s : β, adjH u p → adjH u s → p ≠ s →
      adjH u (th u p s) ∧ th u p s ≠ p ∧ th u p s ≠ s)
    (hsymm : ∀ u v : β, adjH u v → adjH v u) :
    ∀ (U : List β) (p a : β) (k : Nat), OkChain adjH p U a →
      ∀ {y : α}, y ∈ liftAux port th p a U k → ∃ w, w ∈ U ∧ ∃ z, adjH w z ∧ y = port w z := by
  intro U
  induction U with
  | nil =>
    intro p a k _ y hy
    simp [liftAux] at hy
  | cons u rest ih =>
    intro p a k hok y hy
    cases rest with
    | nil =>
      have hok' : adjH p u ∧ adjH u a ∧ p ≠ a := hok
      simp only [liftAux] at hy
      obtain ⟨z, hz, rfl⟩ := segOf_mem hth (hsymm p u hok'.1) hok'.2.1 hok'.2.2 _ hy
      exact ⟨u, by simp, z, hz, rfl⟩
    | cons v rest' =>
      have hok' : adjH p u ∧ p ≠ v ∧ OkChain adjH u (v :: rest') a := hok
      obtain ⟨h1, h2, h3⟩ := hok'
      simp only [liftAux, List.mem_append] at hy
      rcases hy with hy | hy
      · obtain ⟨z, hz, rfl⟩ := segOf_mem hth (hsymm p u h1) (okChain_adj_head h3) h2 _ hy
        exact ⟨u, by simp, z, hz, rfl⟩
      · obtain ⟨w, hw, z, hz, rfl⟩ := ih u a (k - 1) h3 hy
        exact ⟨w, by simp [hw], z, hz, rfl⟩

/-- The segments of `U` have no repetition, when `U` has none. -/
theorem liftAux_nodup {β : Type u} {α : Type v} {adjH : β → β → Prop} {adjG : α → α → Prop}
    {port : β → β → α} {th : β → β → β → β} (h : IsTriExp adjH adjG port)
    (hth : ∀ u p s : β, adjH u p → adjH u s → p ≠ s →
      adjH u (th u p s) ∧ th u p s ≠ p ∧ th u p s ≠ s)
    (hsymm : ∀ u v : β, adjH u v → adjH v u) :
    ∀ (U : List β) (p a : β) (k : Nat), U.Nodup → OkChain adjH p U a →
      (liftAux port th p a U k).Nodup := by
  intro U
  induction U with
  | nil =>
    intro p a k _ _
    simp [liftAux]
  | cons u rest ih =>
    intro p a k hnd hok
    cases rest with
    | nil =>
      have hok' : adjH p u ∧ adjH u a ∧ p ≠ a := hok
      simp only [liftAux]
      exact segOf_nodup h hth (hsymm p u hok'.1) hok'.2.1 hok'.2.2 _
    | cons v rest' =>
      have hok' : adjH p u ∧ p ≠ v ∧ OkChain adjH u (v :: rest') a := hok
      obtain ⟨h1, h2, h3⟩ := hok'
      obtain ⟨hu, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [liftAux]
      refine List.nodup_append.mpr
        ⟨segOf_nodup h hth (hsymm p u h1) (okChain_adj_head h3) h2 _,
          ih u a (k - 1) hnd' h3, ?_⟩
      intro x hx y hy hxy
      obtain ⟨z, hz, rfl⟩ := segOf_mem hth (hsymm p u h1) (okChain_adj_head h3) h2 _ hx
      obtain ⟨w, hw, z', hz', rfl⟩ := liftAux_mem hth hsymm _ _ _ _ h3 hy
      have huw : u = w := (h.inj u z w z' hz hz' hxy).1
      exact hu (by rw [huw]; exact hw)

end Lift

open Lift

/-- A cycle of `H` with `ℓ` vertices gives a cycle of its triangle replacement with `L` vertices,
for each `L` from `2 ℓ` to `3 ℓ`. The assumption `hthird` says that a vertex with two different
neighbours has a third neighbour. -/
theorem exists_isCyc_of_isTriExp {β : Type u} {α : Type v} {adjH : β → β → Prop}
    {adjG : α → α → Prop} {port : β → β → α} (h : IsTriExp adjH adjG port)
    (hsymm : ∀ u v, adjH u v → adjH v u)
    (hthird : ∀ u v w, adjH u v → adjH u w → v ≠ w → ∃ x, adjH u x ∧ x ≠ v ∧ x ≠ w)
    {l : List β} (hl : IsCyc adjH l) {L : Nat} (h1 : 2 * l.length ≤ L) (h2 : L ≤ 3 * l.length) :
    ∃ l' : List α, IsCyc adjG l' ∧ l'.length = L := by
  have hex : ∀ u p s : β, ∃ x : β,
      (adjH u p → adjH u s → p ≠ s → adjH u x ∧ x ≠ p ∧ x ≠ s) := by
    intro u p s
    by_cases hc : adjH u p ∧ adjH u s ∧ p ≠ s
    · obtain ⟨x, hx1, hx2, hx3⟩ := hthird u p s hc.1 hc.2.1 hc.2.2
      exact ⟨x, fun _ _ _ => ⟨hx1, hx2, hx3⟩⟩
    · exact ⟨p, fun e1 e2 e3 => absurd ⟨e1, e2, e3⟩ hc⟩
  obtain ⟨th, hth⟩ : ∃ th : β → β → β → β, ∀ u p s : β, adjH u p → adjH u s → p ≠ s →
      adjH u (th u p s) ∧ th u p s ≠ p ∧ th u p s ≠ s :=
    ⟨fun u p s => Classical.choose (hex u p s), fun u p s => Classical.choose_spec (hex u p s)⟩
  obtain ⟨hlen, hnd, hpath, hcl⟩ := hl
  obtain ⟨u0, u1, r, t, rfl⟩ : ∃ u0 u1 r t, l = u0 :: u1 :: r :: t := by
    rcases l with _ | ⟨u0, _ | ⟨u1, _ | ⟨r, t⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · exact ⟨u0, u1, r, t, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, (u0 :: u1 :: r :: t).getLast? = some b := by
    cases hg : (u0 :: u1 :: r :: t).getLast? with
    | none => simp at hg
    | some b => exact ⟨b, rfl⟩
  have hbu0 : adjH b u0 := hcl u0 b rfl hb
  have hb1 : (u1 :: r :: t).getLast? = some b := by
    have h' := hb
    rw [List.getLast?_cons_cons] at h'
    exact h'
  have hbne : b ≠ u1 :=
    last_ne_of_nodup (r :: t) u1 b (List.nodup_cons.mp hnd).2 (List.cons_ne_nil _ _) hb1
  have hsnoc : IsPath adjH (u0 :: ((u1 :: r :: t) ++ [u0])) :=
    isPath_snoc u0 hpath hb hbu0
  have hok2 : OkChain adjH u0 (u1 :: r :: t) u0 :=
    okChain_of_path (u1 :: r :: t) u0 u0 hsnoc hnd (List.nodup_cons.mp hnd).1
      (fun w hw => by simp at hw)
  have hok : OkChain adjH b (u0 :: u1 :: r :: t) u0 := by
    show adjH b u0 ∧ b ≠ u1 ∧ OkChain adjH u0 (u1 :: r :: t) u0
    exact ⟨hbu0, hbne, hok2⟩
  have hk : L - 2 * (u0 :: u1 :: r :: t).length ≤ (u0 :: u1 :: r :: t).length := by
    omega
  have hg := liftAux_getLast (port := port) (th := th) (u0 :: u1 :: r :: t) b u0 b
    (L - 2 * (u0 :: u1 :: r :: t).length) hb
  refine ⟨liftAux port th b u0 (u0 :: u1 :: r :: t) (L - 2 * (u0 :: u1 :: r :: t).length),
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [liftAux_length _ _ _ _ hk]
    omega
  · exact liftAux_nodup h hth hsymm _ _ _ _ hnd hok
  · exact liftAux_path h hth hsymm _ _ _ _ hok
  · intro a' b' ha hb'
    rw [liftAux_head] at ha
    rw [hg] at hb'
    have e1 : port u0 b = a' := Option.some.inj ha
    have e2 : port b u0 = b' := Option.some.inj hb'
    rw [← e1, ← e2]
    exact h.cross b u0 hbu0
  · rw [liftAux_length _ _ _ _ hk]
    omega

end Erdos64
