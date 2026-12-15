/-
Erdős Problem 64, chord-diagram core: a cycle of triangles has a cycle of length `2 ^ k`.
This file does not use Mathlib.
-/
module

public import Erdos64.Core.Main
public import Erdos64.Core.Lift
public import Erdos64.Core.Triples

/-!
# A cycle of triangles has a cycle of length `2 ^ k`

Source: `CORE_2026-11-12.md`, §1.1, Lemma 1.1 and §5.4.

Let a diagram with a chord at each position satisfy `IsTriples`. Then the diagram has a cycle of
length `4`, or it is the triangle replacement of a diagram on `V / 3` positions (the root). The
root has a chord at each position. Theorem H gives a cycle of the root with its length `ℓ` in `U`,
and the triangle replacement has a cycle of each length from `2 ℓ` to `3 ℓ`.
-/

@[expose] public section

namespace Erdos64

namespace Root

open Cycles

/-- The edge from `i` to `j = i + 1`. -/
theorem adj_of_succ {V : Nat} {σ : Nat → Nat} {i j : Nat} (hi : i < V) (hj : j < V)
    (h : j = i + 1) : DAdj V σ i j :=
  ⟨hi, hj, Or.inl h⟩

/-- The edge from `i` to `j` when `i = j + 1`. -/
theorem adj_of_pred {V : Nat} {σ : Nat → Nat} {i j : Nat} (hi : i < V) (hj : j < V)
    (h : i = j + 1) : DAdj V σ i j :=
  ⟨hi, hj, Or.inr (Or.inl h)⟩

/-- The rim edge from `i = 0` to `j = V - 1`. -/
theorem adj_of_wrap_zero {V : Nat} {σ : Nat → Nat} {i j : Nat} (hi : i < V) (hj : j < V)
    (h : i = 0) (h' : j + 1 = V) : DAdj V σ i j :=
  ⟨hi, hj, Or.inr (Or.inr (Or.inl ⟨h, h'⟩))⟩

/-- The rim edge from `j = 0` to `i = V - 1`. -/
theorem adj_of_wrap_last {V : Nat} {σ : Nat → Nat} {i j : Nat} (hi : i < V) (hj : j < V)
    (h : j = 0) (h' : i + 1 = V) : DAdj V σ i j :=
  ⟨hi, hj, Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h'⟩)))⟩

/-- A chord from `i` to `j`. -/
theorem adj_of_chord {V : Nat} {σ : Nat → Nat} {i j : Nat} (hi : i < V) (hj : j < V)
    (h : σ i = j) (hne : i ≠ j) : DAdj V σ i j :=
  ⟨hi, hj, Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hne⟩)))⟩

/-- The relation `DAdj` is symmetric in a diagram. -/
theorem dadj_symm {V : Nat} {σ : Nat → Nat} (hd : IsDiagram V σ) {i j : Nat}
    (hadj : DAdj V σ i j) : DAdj V σ j i := by
  obtain ⟨hi, hj, hor⟩ := hadj
  refine ⟨hj, hi, ?_⟩
  rcases hor with e | e | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, ne⟩
  · exact Or.inr (Or.inl e)
  · exact Or.inl e
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, e'⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨e, e'⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [← e]; exact hd.invol i hi, Ne.symm ne⟩)))

/-- Four positions `a, b, c, d` with the edges `a b`, `b c`, `c d` and `d a` form a cycle. -/
theorem isCyc_four {V : Nat} {σ : Nat → Nat} {a b c d : Nat}
    (hab : DAdj V σ a b) (hbc : DAdj V σ b c) (hcd : DAdj V σ c d) (hda : DAdj V σ d a)
    (hab' : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc' : b ≠ c) (hbd : b ≠ d)
    (hcd' : c ≠ d) : IsCyc (DAdj V σ) [a, b, c, d] := by
  refine Cycles.isCyc_intro (a := a) (b := d) (by simp) ?_ ?_ rfl rfl hda
  · simp [List.nodup_cons, hab', hac, had, hbc', hbd, hcd']
  · show DAdj V σ a b ∧ DAdj V σ b c ∧ DAdj V σ c d ∧ True
    exact ⟨hab, hbc, hcd, trivial⟩

/-- Two different positions of the triangle `3 u, 3 u + 1, 3 u + 2` are adjacent. -/
theorem triangle_adj {V : Nat} {σ : Nat → Nat} (hd : IsDiagram V σ) (ht : IsTriples V σ)
    {u x y : Nat} (hu : 3 * u + 2 < V) (hx0 : 3 * u ≤ x) (hx1 : x ≤ 3 * u + 2)
    (hy0 : 3 * u ≤ y) (hy1 : y ≤ 3 * u + 2) (hne : x ≠ y) : DAdj V σ x y := by
  have hab : DAdj V σ (3 * u) (3 * u + 1) := adj_of_succ (by omega) (by omega) (by omega)
  have hbc : DAdj V σ (3 * u + 1) (3 * u + 2) := adj_of_succ (by omega) (by omega) (by omega)
  have hac : DAdj V σ (3 * u) (3 * u + 2) :=
    adj_of_chord (by omega) (by omega) (ht u (by omega)) (by omega)
  have hxc : x = 3 * u ∨ x = 3 * u + 1 ∨ x = 3 * u + 2 := by omega
  have hyc : y = 3 * u ∨ y = 3 * u + 1 ∨ y = 3 * u + 2 := by omega
  rcases hxc with rfl | rfl | rfl <;> rcases hyc with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | exact hab
    | exact hbc
    | exact hac
    | exact dadj_symm hd hab
    | exact dadj_symm hd hbc
    | exact dadj_symm hd hac

/-- A diagram with a chord at each position and the triples `IsTriples` has `3 ∣ V`. -/
theorem three_dvd_of_isTriples {V : Nat} {σ : Nat → Nat} (hd : IsDiagram V σ)
    (ht : IsTriples V σ) : V % 3 = 0 := by
  have hcase : V % 3 = 0 ∨ 3 * (V / 3) < V := by omega
  rcases hcase with h1 | h1
  · exact h1
  · have e1 := ht (V / 3) h1
    have e2 := hd.lt (3 * (V / 3)) h1
    rw [e1] at e2
    omega

/-- The chord at `3 j + 1` ends at a position with residue `1` modulo `3`. -/
theorem sigma_mod_one {V : Nat} {σ : Nat → Nat} (hd : IsDiagram V σ) (ht : IsTriples V σ)
    {j : Nat} (hj : 3 * j + 1 < V) : σ (3 * j + 1) % 3 = 1 := by
  have hlt := hd.lt (3 * j + 1) hj
  have hinv := hd.invol (3 * j + 1) hj
  generalize hq : σ (3 * j + 1) = q at hlt hinv ⊢
  have hcase : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hcase with h0 | h1 | h2
  · have e := ht (q / 3) (by omega)
    have hq3 : 3 * (q / 3) = q := by omega
    rw [hq3] at e
    rw [e] at hinv
    omega
  · exact h1
  · have e := ht (q / 3) (by omega)
    have e2 := hd.invol (3 * (q / 3)) (by omega)
    rw [e] at e2
    have hq2 : 3 * (q / 3) + 2 = q := by omega
    rw [hq2] at e2
    omega

/-- The root of the triangle `j`: the chord at `3 j + 1` ends at `3 (rootOf σ j) + 1`. -/
def rootOf (σ : Nat → Nat) (j : Nat) : Nat := σ (3 * j + 1) / 3

/-- The chord at `3 j + 1` ends at `3 (rootOf σ j) + 1`. -/
theorem sigma_eq_rootOf {V h : Nat} {σ : Nat → Nat} (hd : IsDiagram V σ) (ht : IsTriples V σ)
    (hVh : V = 3 * h) {j : Nat} (hj : j < h) : σ (3 * j + 1) = 3 * rootOf σ j + 1 := by
  have hm := sigma_mod_one hd ht (j := j) (by omega)
  unfold rootOf
  omega

/-- The root of a triangle is a position of the root. -/
theorem rootOf_lt {V h : Nat} {σ : Nat → Nat} (hd : IsDiagram V σ) (hVh : V = 3 * h)
    {j : Nat} (hj : j < h) : rootOf σ j < h := by
  have hl := hd.lt (3 * j + 1) (by omega)
  unfold rootOf
  omega

/-- The map `rootOf σ` is an involution on the positions of the root. -/
theorem rootOf_inv {V h : Nat} {σ : Nat → Nat} (hd : IsDiagram V σ) (ht : IsTriples V σ)
    (hVh : V = 3 * h) {j : Nat} (hj : j < h) : rootOf σ (rootOf σ j) = j := by
  have e1 := sigma_eq_rootOf hd ht hVh hj
  have e2 := sigma_eq_rootOf hd ht hVh (rootOf_lt hd hVh hj)
  have e3 := hd.invol (3 * j + 1) (by omega)
  rw [e1] at e3
  omega

/-- The map `rootOf σ` has no fixed point on the positions of the root. -/
theorem rootOf_ne {V h : Nat} {σ : Nat → Nat} (hd : IsDiagram V σ) (ht : IsTriples V σ)
    (hn : ∀ i, i < V → σ i ≠ i) (hVh : V = 3 * h) {j : Nat} (hj : j < h) :
    rootOf σ j ≠ j := by
  intro e
  have e1 := sigma_eq_rootOf hd ht hVh hj
  rw [e] at e1
  exact hn (3 * j + 1) (by omega) e1

/-- An edge of the root is a forward edge, a backward edge, or a chord. -/
theorem edge_cases {h : Nat} {τ : Nat → Nat} {u v : Nat} (hadj : DAdj h τ u v) :
    (v = u + 1 ∨ (v = 0 ∧ u + 1 = h)) ∨ (u = v + 1 ∨ (u = 0 ∧ v + 1 = h)) ∨
      (τ u = v ∧ u ≠ v) := by
  obtain ⟨_, _, hor⟩ := hadj
  rcases hor with e | e | ⟨e, e'⟩ | ⟨e, e'⟩ | c
  · exact Or.inl (Or.inl e)
  · exact Or.inr (Or.inl (Or.inl e))
  · exact Or.inr (Or.inl (Or.inr ⟨e, e'⟩))
  · exact Or.inl (Or.inr ⟨e, e'⟩)
  · exact Or.inr (Or.inr c)

/-- A forward edge excludes a backward edge when `h ≥ 3`. -/
theorem not_bwd_of_fwd {h u v : Nat} (h3 : 3 ≤ h)
    (hf : v = u + 1 ∨ (v = 0 ∧ u + 1 = h)) : ¬(u = v + 1 ∨ (u = 0 ∧ v + 1 = h)) := by
  intro hb
  omega

/-- The forward neighbour of `u` is unique. -/
theorem fwd_unique {h u v w : Nat} (hv : v = u + 1 ∨ (v = 0 ∧ u + 1 = h))
    (hw : w = u + 1 ∨ (w = 0 ∧ u + 1 = h)) (hvh : v < h) (hwh : w < h) : v = w := by
  omega

/-- The backward neighbour of `u` is unique. -/
theorem bwd_unique {h u v w : Nat} (hv : u = v + 1 ∨ (u = 0 ∧ v + 1 = h))
    (hw : u = w + 1 ∨ (u = 0 ∧ w + 1 = h)) : v = w := by
  omega

/-- A chord from `u` is not a forward edge. -/
theorem not_fwd_of_chord {h : Nat} {τ : Nat → Nat} (hτ : IsDiagram h τ) {u v : Nat}
    (hu : u < h) (hc : τ u = v) : ¬(v = u + 1 ∨ (v = 0 ∧ u + 1 = h)) := by
  rintro (e | ⟨e1, e2⟩)
  · exact hτ.simple u hu (hc.trans e)
  · have hi := hτ.invol u hu
    rw [hc, e1] at hi
    exact hτ.wrap (by omega)

/-- A chord from `u` is not a backward edge. -/
theorem not_bwd_of_chord {h : Nat} {τ : Nat → Nat} (hτ : IsDiagram h τ) {u v : Nat}
    (hu : u < h) (hc : τ u = v) : ¬(u = v + 1 ∨ (u = 0 ∧ v + 1 = h)) := by
  have hlt := hτ.lt u hu
  rintro (e | ⟨e1, e2⟩)
  · have hi := hτ.invol u hu
    rw [hc] at hi
    exact hτ.simple v (by omega) (by omega)
  · subst e1
    exact hτ.wrap (by omega)

/-- The vertex of the triangle of `u` that has the edge to `v`, in the root of length `h`:
the forward port `3 u + 2`, the backward port `3 u`, or the chord port `3 u + 1`. -/
def triPort (h u v : Nat) : Nat :=
  if v = u + 1 ∨ (v = 0 ∧ u + 1 = h) then 3 * u + 2
  else if u = v + 1 ∨ (u = 0 ∧ v + 1 = h) then 3 * u else 3 * u + 1

/-- The forward port. -/
theorem triPort_of_fwd {h u v : Nat} (hf : v = u + 1 ∨ (v = 0 ∧ u + 1 = h)) :
    triPort h u v = 3 * u + 2 := by
  unfold triPort
  split
  · rfl
  · contradiction

/-- The backward port. -/
theorem triPort_of_bwd {h u v : Nat} (hnf : ¬(v = u + 1 ∨ (v = 0 ∧ u + 1 = h)))
    (hb : u = v + 1 ∨ (u = 0 ∧ v + 1 = h)) : triPort h u v = 3 * u := by
  unfold triPort
  split <;> first | rfl | contradiction | (split <;> first | rfl | contradiction)

/-- The chord port. -/
theorem triPort_of_chord {h u v : Nat} (hnf : ¬(v = u + 1 ∨ (v = 0 ∧ u + 1 = h)))
    (hnb : ¬(u = v + 1 ∨ (u = 0 ∧ v + 1 = h))) : triPort h u v = 3 * u + 1 := by
  unfold triPort
  split <;> first | rfl | contradiction | (split <;> first | rfl | contradiction)

/-- Each edge of the root has one of the three ports. -/
theorem triPort_cases {h : Nat} {τ : Nat → Nat} (hτ : IsDiagram h τ) (h3 : 3 ≤ h) {u v : Nat}
    (hu : u < h) (hadj : DAdj h τ u v) :
    ((v = u + 1 ∨ (v = 0 ∧ u + 1 = h)) ∧ triPort h u v = 3 * u + 2) ∨
      ((u = v + 1 ∨ (u = 0 ∧ v + 1 = h)) ∧ triPort h u v = 3 * u) ∨
      (τ u = v ∧ triPort h u v = 3 * u + 1) := by
  rcases edge_cases hadj with f | b | ⟨c, _⟩
  · exact Or.inl ⟨f, triPort_of_fwd f⟩
  · have hnf : ¬(v = u + 1 ∨ (v = 0 ∧ u + 1 = h)) := fun f => not_bwd_of_fwd h3 f b
    exact Or.inr (Or.inl ⟨b, triPort_of_bwd hnf b⟩)
  · exact Or.inr (Or.inr ⟨c, triPort_of_chord (not_fwd_of_chord hτ hu c)
      (not_bwd_of_chord hτ hu c)⟩)

/-- The ports of an edge lie in the triangle of its first end. -/
theorem triPort_range {h : Nat} {τ : Nat → Nat} (hτ : IsDiagram h τ) (h3 : 3 ≤ h) {u v : Nat}
    (hu : u < h) (hadj : DAdj h τ u v) :
    3 * u ≤ triPort h u v ∧ triPort h u v ≤ 3 * u + 2 := by
  rcases triPort_cases hτ h3 hu hadj with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;>
    constructor <;> omega

/-- The forward ports of two consecutive positions are adjacent in the diagram. -/
theorem fwd_port_adj {V h : Nat} {σ : Nat → Nat} (hVh : V = 3 * h)
    {u v : Nat} (hv : v < h) (hf : v = u + 1 ∨ (v = 0 ∧ u + 1 = h)) :
    DAdj V σ (3 * u + 2) (3 * v) := by
  rcases hf with e | ⟨e1, e2⟩
  · subst e
    exact adj_of_succ (by omega) (by omega) (by omega)
  · subst e1
    exact adj_of_wrap_last (by omega) (by omega) (by omega) (by omega)

/-- The triangle replacement is compatible with the edges of the root. -/
theorem cross_adj {V h : Nat} {σ τ : Nat → Nat} (hd : IsDiagram V σ) (hτ : IsDiagram h τ)
    (hVh : V = 3 * h) (hsig : ∀ j, j < h → σ (3 * j + 1) = 3 * τ j + 1) (h3 : 3 ≤ h)
    {u v : Nat} (hadj : DAdj h τ u v) : DAdj V σ (triPort h u v) (triPort h v u) := by
  have hu : u < h := hadj.1
  have hv : v < h := hadj.2.1
  rcases edge_cases hadj with f | b | ⟨c, hne⟩
  · have hnb : ¬(u = v + 1 ∨ (u = 0 ∧ v + 1 = h)) := not_bwd_of_fwd h3 f
    rw [triPort_of_fwd f, triPort_of_bwd hnb f]
    exact fwd_port_adj hVh hv f
  · have hnf : ¬(v = u + 1 ∨ (v = 0 ∧ u + 1 = h)) := fun f => not_bwd_of_fwd h3 f b
    rw [triPort_of_bwd hnf b, triPort_of_fwd b]
    exact dadj_symm hd (fwd_port_adj hVh hu b)
  · have hnf := not_fwd_of_chord hτ hu c
    have hnb := not_bwd_of_chord hτ hu c
    rw [triPort_of_chord hnf hnb, triPort_of_chord hnb hnf]
    exact adj_of_chord (by omega) (by omega) (by rw [hsig u hu, c]) (by omega)

/-- The triangle replacement is injective on the edges of the root. -/
theorem triPort_inj {h : Nat} {τ : Nat → Nat} (hτ : IsDiagram h τ) (h3 : 3 ≤ h)
    {u v u' v' : Nat} (hA : DAdj h τ u v) (hB : DAdj h τ u' v')
    (heq : triPort h u v = triPort h u' v') : u = u' ∧ v = v' := by
  have hu : u < h := hA.1
  have hu' : u' < h := hB.1
  have hv : v < h := hA.2.1
  have hv' : v' < h := hB.2.1
  rcases triPort_cases hτ h3 hu hA with ⟨fA, eA⟩ | ⟨bA, eA⟩ | ⟨cA, eA⟩ <;>
    rcases triPort_cases hτ h3 hu' hB with ⟨fB, eB⟩ | ⟨bB, eB⟩ | ⟨cB, eB⟩ <;>
    rw [eA, eB] at heq
  all_goals
    have huu : u = u' := by omega
    subst huu
    first
    | omega
    | exact ⟨rfl, fwd_unique fA fB hv hv'⟩
    | exact ⟨rfl, bwd_unique bA bB hv hv'⟩
    | exact ⟨rfl, by omega⟩

/-- The three ports of a triangle of the root are pairwise adjacent in the diagram. -/
theorem tri_port {V h : Nat} {σ τ : Nat → Nat} (hd : IsDiagram V σ) (hτ : IsDiagram h τ)
    (ht : IsTriples V σ) (hVh : V = 3 * h) (h3 : 3 ≤ h) {u v w : Nat}
    (hA : DAdj h τ u v) (hB : DAdj h τ u w) (hvw : v ≠ w) :
    DAdj V σ (triPort h u v) (triPort h u w) := by
  have hne : triPort h u v ≠ triPort h u w := fun e => hvw (triPort_inj hτ h3 hA hB e).2
  have hu : u < h := hA.1
  exact triangle_adj hd ht (by omega) (triPort_range hτ h3 hu hA).1
    (triPort_range hτ h3 hu hA).2 (triPort_range hτ h3 hu hB).1
    (triPort_range hτ h3 hu hB).2 hne

/-- The forward neighbour of `u` in the root. -/
theorem fwd_nbr {h u : Nat} (hu : u < h) :
    ∃ x, x < h ∧ (x = u + 1 ∨ (x = 0 ∧ u + 1 = h)) := by
  by_cases h1 : u + 1 = h
  · exact ⟨0, by omega, Or.inr ⟨rfl, h1⟩⟩
  · exact ⟨u + 1, by omega, Or.inl rfl⟩

/-- The backward neighbour of `u` in the root. -/
theorem bwd_nbr {h u : Nat} (hu : u < h) :
    ∃ x, x < h ∧ (u = x + 1 ∨ (u = 0 ∧ x + 1 = h)) := by
  by_cases h1 : u = 0
  · exact ⟨h - 1, by omega, Or.inr ⟨h1, by omega⟩⟩
  · exact ⟨u - 1, by omega, Or.inl (by omega)⟩

/-- A forward neighbour is adjacent in the root. -/
theorem adj_of_fwd {h : Nat} {τ : Nat → Nat} {u x : Nat} (hu : u < h) (hx : x < h)
    (f : x = u + 1 ∨ (x = 0 ∧ u + 1 = h)) : DAdj h τ u x := by
  rcases f with e | ⟨e1, e2⟩
  · exact adj_of_succ hu hx e
  · exact ⟨hu, hx, Or.inr (Or.inr (Or.inr (Or.inl ⟨e1, e2⟩)))⟩

/-- A backward neighbour is adjacent in the root. -/
theorem adj_of_bwd {h : Nat} {τ : Nat → Nat} {u x : Nat} (hu : u < h) (hx : x < h)
    (b : u = x + 1 ∨ (u = 0 ∧ x + 1 = h)) : DAdj h τ u x := by
  rcases b with e | ⟨e1, e2⟩
  · exact adj_of_pred hu hx e
  · exact ⟨hu, hx, Or.inr (Or.inr (Or.inl ⟨e1, e2⟩))⟩

/-- Two neighbours of `u` in the root have a third neighbour of `u` different from both. -/
theorem third_nbr {h : Nat} {τ : Nat → Nat} (hτ : IsDiagram h τ)
    (hfix : ∀ j, j < h → τ j ≠ j) (h3 : 3 ≤ h) {u v w : Nat}
    (hv : DAdj h τ u v) (hw : DAdj h τ u w) (hvw : v ≠ w) :
    ∃ x, DAdj h τ u x ∧ x ≠ v ∧ x ≠ w := by
  have hu : u < h := hv.1
  have hvh : v < h := hv.2.1
  have hwh : w < h := hw.2.1
  have hτu : τ u < h := hτ.lt u hu
  have hchord : DAdj h τ u (τ u) := adj_of_chord hu hτu rfl (hfix u hu).symm
  obtain ⟨xf, hxf, hf⟩ := fwd_nbr hu
  obtain ⟨xb, hxb, hb⟩ := bwd_nbr hu
  rcases edge_cases hv with fv | bv | ⟨cv, -⟩
  · rcases edge_cases hw with fw | bw | ⟨cw, -⟩
    · exact absurd (fwd_unique fv fw hvh hwh) hvw
    · exact ⟨τ u, hchord, fun e => not_fwd_of_chord hτ hu e fv,
        fun e => not_bwd_of_chord hτ hu e bw⟩
    · refine ⟨xb, adj_of_bwd hu hxb hb, fun e => ?_, fun e => ?_⟩
      · exact not_bwd_of_fwd h3 fv (by rw [← e]; exact hb)
      · exact not_bwd_of_chord hτ hu cw (by rw [← e]; exact hb)
  · rcases edge_cases hw with fw | bw | ⟨cw, -⟩
    · exact ⟨τ u, hchord, fun e => not_bwd_of_chord hτ hu e bv,
        fun e => not_fwd_of_chord hτ hu e fw⟩
    · exact absurd (bwd_unique bv bw) hvw
    · refine ⟨xf, adj_of_fwd hu hxf hf, fun e => ?_, fun e => ?_⟩
      · exact not_bwd_of_fwd h3 (by rw [← e]; exact hf) bv
      · exact not_fwd_of_chord hτ hu cw (by rw [← e]; exact hf)
  · rcases edge_cases hw with fw | bw | ⟨cw, -⟩
    · refine ⟨xb, adj_of_bwd hu hxb hb, fun e => ?_, fun e => ?_⟩
      · exact not_bwd_of_chord hτ hu cv (by rw [← e]; exact hb)
      · exact not_bwd_of_fwd h3 fw (by rw [← e]; exact hb)
    · refine ⟨xf, adj_of_fwd hu hxf hf, fun e => ?_, fun e => ?_⟩
      · exact not_fwd_of_chord hτ hu cv (by rw [← e]; exact hf)
      · exact not_bwd_of_fwd h3 (by rw [← e]; exact hf) bw
    · exact absurd (cv.symm.trans cw) hvw

end Root

open Root

/-- A diagram with a chord at each position that is a cycle of triangles has a cycle of length
`2 ^ k` with `k ≥ 2`. -/
theorem exists_isCyc_two_pow_of_isTriples {V : Nat} {σ : Nat → Nat} (hV : 5 ≤ V)
    (hd : IsDiagram V σ) (hn : ∀ i, i < V → σ i ≠ i) (ht : IsTriples V σ) :
    ∃ l, IsCyc (DAdj V σ) l ∧ ∃ k, 2 ≤ k ∧ l.length = 2 ^ k := by
  have hV3 := three_dvd_of_isTriples hd ht
  obtain ⟨h, hVh⟩ : ∃ h, V = 3 * h := ⟨V / 3, by omega⟩
  have h2 : 2 ≤ h := by omega
  have hsig : ∀ j, j < h → σ (3 * j + 1) = 3 * rootOf σ j + 1 :=
    fun j hj => sigma_eq_rootOf hd ht hVh hj
  have hlt : ∀ j, j < h → rootOf σ j < h := fun j hj => rootOf_lt hd hVh hj
  have hinv : ∀ j, j < h → rootOf σ (rootOf σ j) = j :=
    fun j hj => rootOf_inv hd ht hVh hj
  have hfix : ∀ j, j < h → rootOf σ j ≠ j := fun j hj => rootOf_ne hd ht hn hVh hj
  by_cases ha : ∃ j, j < h ∧ rootOf σ j = j + 1
  · obtain ⟨j, hj, hτj⟩ := ha
    have hjh : j + 1 < h := by
      have := hlt j hj
      omega
    have hc : σ (3 * j + 1) = 3 * j + 4 := by
      have := hsig j hj
      rw [hτj] at this
      omega
    have hi : σ (3 * j + 4) = 3 * j + 1 := by
      have := hd.invol (3 * j + 1) (by omega)
      rw [hc] at this
      exact this
    refine ⟨[3 * j + 1, 3 * j + 2, 3 * j + 3, 3 * j + 4],
      isCyc_four (adj_of_succ (by omega) (by omega) (by omega))
        (adj_of_succ (by omega) (by omega) (by omega))
        (adj_of_succ (by omega) (by omega) (by omega))
        (adj_of_chord (by omega) (by omega) hi (by omega))
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      2, Nat.le_refl 2, by simp⟩
  · by_cases hb : rootOf σ 0 = h - 1
    · have hs1 : σ 1 = 3 * rootOf σ 0 + 1 := hsig 0 (by omega)
      rw [hb] at hs1
      have hs1' : σ 1 = V - 2 := by omega
      have hi : σ (V - 2) = 1 := by
        have := hd.invol 1 (by omega)
        rw [hs1'] at this
        exact this
      refine ⟨[1, 0, V - 1, V - 2],
        isCyc_four (adj_of_pred (by omega) (by omega) (by omega))
          (adj_of_wrap_zero (by omega) (by omega) rfl (by omega))
          (adj_of_pred (by omega) (by omega) (by omega))
          (adj_of_chord (by omega) (by omega) hi (by omega))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        2, Nat.le_refl 2, by simp⟩
    · have hτd : IsDiagram h (rootOf σ) :=
        ⟨hlt, hinv, fun i hi e => ha ⟨i, hi, e⟩, hb⟩
      have h4 : 4 ≤ h := by
        have h1 : rootOf σ 0 ≠ 0 + 1 := fun e => ha ⟨0, by omega, e⟩
        have h0 := hfix 0 (by omega)
        have hl0 := hlt 0 (by omega)
        omega
      obtain ⟨l, hl, hU⟩ := hasUCycle_of_noHole (V := h) (σ := rootOf σ) (by omega) hτd hfix
      obtain ⟨hl3, j, hj1, hj2⟩ := hU
      have h3 : 3 ≤ h := by omega
      have htri : IsTriExp (DAdj h (rootOf σ)) (DAdj V σ) (triPort h) :=
        ⟨fun _ _ hadj => cross_adj hd hτd hVh hsig h3 hadj,
          fun _ _ _ hA hB hvw => tri_port hd hτd ht hVh h3 hA hB hvw,
          fun _ _ _ _ hA hB heq => triPort_inj hτd h3 hA hB heq⟩
      obtain ⟨l', hl', hlen⟩ := exists_isCyc_of_isTriExp htri
        (fun _ _ e => dadj_symm hτd e)
        (fun _ _ _ hA hB hvw => third_nbr hτd hfix h3 hA hB hvw) hl hj1 hj2
      have hj : 2 ≤ j := by
        rcases Nat.lt_or_ge j 2 with hj | hj
        · exfalso
          have h21 : 2 ^ j ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.pow_one] at h21
          omega
        · exact hj
      exact ⟨l', hl', j, hj, hlen⟩

end Erdos64
