/-
Erdős Problem 64: the results for Hamiltonian cubic graphs, in the terms of Mathlib's `SimpleGraph`.
-/
module

public import Erdos64.Core.Graph
public import Erdos64.Statement
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Hamiltonian cubic graphs: the results for `SimpleGraph`

The files in `Erdos64/Core` do not use Mathlib. There, a graph is a relation on a type, and a
cycle is a list of vertices. This file gives the same results for a `SimpleGraph`, with the
definitions of Mathlib: `SimpleGraph.IsRegularOfDegree`, `SimpleGraph.IsHamiltonian` and
`SimpleGraph.Walk.IsCycle`.

## Main results

* `Erdos64.exists_isCycle_inU_of_isHamiltonian`: a `3`-regular Hamiltonian graph has a cycle with
  its length in the set `U`. `InU l` says that `3 ≤ l` and that some power of two is between
  `2 * l` and `3 * l`.
* `Erdos64.exists_isCycle_two_pow_of_isHamiltonian`: a `3`-regular Hamiltonian graph with no claw
  has a cycle of length `2 ^ k` with `k ≥ 2`. The condition "no claw" is in elementary terms.
* `Erdos64.exists_isCycle_two_pow_of_not_isIndContained`: the same result, with the condition that
  the graph `K_{1,3}` is not an induced subgraph.
* `Erdos64.not_isIndContained_iff_forall_adj_or_adj_or_adj`: the two conditions "no claw" are
  equivalent.

The second and the third result have the conclusion of the Erdős–Gyárfás conjecture
(`Erdos64.Statement`) for a smaller class of graphs. Thus they are special cases of the
conjecture. The first result has a different conclusion. It is not a special case. This file
does not prove the conjecture for all graphs with minimum degree at least `3`.

## Steps

* `Erdos64.isHamCubic_of_isHamiltonianCycle`: a Hamiltonian cycle of Mathlib in a `3`-regular
  graph gives the structure `Erdos64.IsHamCubic` of the core.
* `Erdos64.exists_walk_isCycle_of_isCyc`: a cycle list of the core gives a closed walk of Mathlib
  that is a cycle, with the same length.
-/

@[expose] public section

namespace Erdos64

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A path list of the core is a chain of the relation `G.Adj`. -/
theorem isChain_of_isPath : ∀ {l : List V}, IsPath G.Adj l → l.IsChain G.Adj
  | [], _ => .nil
  | [_], _ => .singleton _
  | _ :: _ :: _, h => .cons_cons h.1 (isChain_of_isPath h.2)

/-- A cycle list of the core gives a closed walk that is a cycle, with the same length. -/
theorem exists_walk_isCycle_of_isCyc {l : List V} (hl : IsCyc G.Adj l) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = l.length := by
  obtain ⟨h3, hnd, hpath, hclose⟩ := hl
  have hne : l ≠ [] := by
    rintro rfl
    simp at h3
  have hadj : G.Adj (l.getLast hne) (l.head hne) :=
    hclose _ _ (List.head?_eq_some_head hne) (List.getLast?_eq_some_getLast hne)
  have hlen : (Walk.ofSupport l hne (isChain_of_isPath hpath)).length + 1 = l.length := by
    rw [Walk.length_ofSupport]
    omega
  refine ⟨l.getLast hne, Walk.cons hadj (Walk.ofSupport l hne (isChain_of_isPath hpath)), ?_, ?_⟩
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, ?_⟩
    · rw [Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).mpr
        (Walk.IsPath.mk' (by rw [Walk.support_ofSupport]; exact hnd))
    · rw [Walk.length_cons, hlen]
      exact h3
  · rw [Walk.length_cons, hlen]

/-- A `3`-regular graph does not have exactly one vertex. -/
theorem card_ne_one_of_isRegularOfDegree_three [Fintype V] [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) : Fintype.card V ≠ 1 := by
  intro h1
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hlt := G.degree_lt_card_verts v
  rw [hreg.degree_eq v] at hlt
  omega

/-- A Hamiltonian cycle in a `3`-regular graph gives the structure `IsHamCubic` of the core. The
length is the number of vertices, and the function is `p.getVert`. -/
theorem isHamCubic_of_isHamiltonianCycle [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {a : V} {p : G.Walk a a} (hp : p.IsHamiltonianCycle) (hreg : G.IsRegularOfDegree 3) :
    IsHamCubic G.Adj (Fintype.card V) p.getVert := by
  have h3 : 3 ≤ p.length := hp.isCycle.three_le_length
  rw [← hp.length_eq]
  refine ⟨?_, ?_, ?_, ?_, fun _ _ h => h.symm, fun _ h => G.irrefl h, ?_⟩
  · intro i j hi hj hij
    exact hp.isCycle.getVert_injOn' (Nat.le_sub_one_of_lt hi) (Nat.le_sub_one_of_lt hj) hij
  · intro b
    obtain ⟨n, hn, hle⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support b)
    rcases Nat.lt_or_ge n p.length with h | h
    · exact ⟨n, h, hn⟩
    · have hn' : n = p.length := Nat.le_antisymm hle h
      refine ⟨0, by omega, ?_⟩
      rw [Walk.getVert_zero, ← hn, hn', Walk.getVert_length]
  · intro i hi
    exact p.adj_getVert_succ (by omega)
  · intro i hi
    have hadj := p.adj_getVert_succ (i := i) (by omega)
    rw [hi, Walk.getVert_length] at hadj
    rw [Walk.getVert_zero]
    exact hadj
  · intro b
    have hdeg : (G.neighborFinset b).card = 3 := hreg.degree_eq b
    obtain ⟨x, y, z, hxy, hxz, hyz, hs⟩ := Finset.card_eq_three.mp hdeg
    refine ⟨x, y, z, hxy, hxz, hyz, fun c => ?_⟩
    rw [← G.mem_neighborFinset, hs]
    simp

/-- A `3`-regular Hamiltonian graph has a cycle with its length in the set `U`: some power of two
is between `2 * l` and `3 * l`, where `l` is the length of the cycle. -/
theorem exists_isCycle_inU_of_isHamiltonian [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hham : G.IsHamiltonian) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ InU c.length := by
  obtain ⟨a, p, hp⟩ := hham (card_ne_one_of_isRegularOfDegree_three hreg)
  obtain ⟨l, hl, hU⟩ := (isHamCubic_of_isHamiltonianCycle hp hreg).exists_isCyc_inU
  obtain ⟨v, c, hc, hlen⟩ := exists_walk_isCycle_of_isCyc hl
  exact ⟨v, c, hc, hlen ▸ hU⟩

/-- A `3`-regular Hamiltonian graph with no claw has a cycle of length `2 ^ k` with `k ≥ 2`. The
assumption `hclaw` says: among each three different neighbours of a vertex, some two are adjacent.
The conclusion is the conclusion of `Erdos64.Statement`. -/
theorem exists_isCycle_two_pow_of_isHamiltonian [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hham : G.IsHamiltonian)
    (hclaw : ∀ a x y z, G.Adj a x → G.Adj a y → G.Adj a z → x ≠ y → x ≠ z → y ≠ z →
      G.Adj x y ∨ G.Adj x z ∨ G.Adj y z) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  obtain ⟨a, p, hp⟩ := hham (card_ne_one_of_isRegularOfDegree_three hreg)
  obtain ⟨l, hl, k, hk, hpow⟩ :=
    (isHamCubic_of_isHamiltonianCycle hp hreg).exists_isCyc_two_pow hclaw
  obtain ⟨v, c, hc, hlen⟩ := exists_walk_isCycle_of_isCyc hl
  exact ⟨k, v, c, hk, hc, hlen.trans hpow⟩

/-- If the graph `K_{1,3}` is not an induced subgraph of `G`, then among each three different
neighbours of a vertex, some two are adjacent. -/
theorem adj_or_adj_or_adj_of_not_isIndContained
    (hclaw : ¬ completeBipartiteGraph (Fin 1) (Fin 3) ⊴ G) {a x y z : V}
    (hx : G.Adj a x) (hy : G.Adj a y) (hz : G.Adj a z) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : G.Adj x y ∨ G.Adj x z ∨ G.Adj y z := by
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨nxy, nxz, nyz⟩ := hno
  refine hclaw ⟨⟨⟨Sum.elim (fun _ => a) ![x, y, z], ?_⟩, ?_⟩⟩
  · rintro (i | i) (j | j) hij
    · exact congrArg Sum.inl (Subsingleton.elim i j)
    · exfalso
      fin_cases j
      · exact hx.ne hij
      · exact hy.ne hij
      · exact hz.ne hij
    · exfalso
      fin_cases i
      · exact hx.ne hij.symm
      · exact hy.ne hij.symm
      · exact hz.ne hij.symm
    · refine congrArg Sum.inr ?_
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp_all)
  · have key : ∀ i j : Fin 3, ¬ G.Adj (![x, y, z] i) (![x, y, z] j) := by
      intro i j h
      fin_cases i <;> fin_cases j
      · exact G.irrefl h
      · exact nxy h
      · exact nxz h
      · exact nxy h.symm
      · exact G.irrefl h
      · exact nyz h
      · exact nxz h.symm
      · exact nyz h.symm
      · exact G.irrefl h
    intro u v
    change G.Adj (Sum.elim (fun _ => a) ![x, y, z] u) (Sum.elim (fun _ => a) ![x, y, z] v) ↔ _
    rcases u with i | i <;> rcases v with j | j
    · simp
    · fin_cases j
      · simpa using hx
      · simpa using hy
      · simpa using hz
    · fin_cases i
      · simpa using hx.symm
      · simpa using hy.symm
      · simpa using hz.symm
    · simpa using key i j

/-- The graph `K_{1,3}` is not an induced subgraph of `G` if and only if, among each three
different neighbours of a vertex, some two are adjacent. -/
theorem not_isIndContained_iff_forall_adj_or_adj_or_adj :
    ¬ completeBipartiteGraph (Fin 1) (Fin 3) ⊴ G ↔
      ∀ a x y z, G.Adj a x → G.Adj a y → G.Adj a z → x ≠ y → x ≠ z → y ≠ z →
        G.Adj x y ∨ G.Adj x z ∨ G.Adj y z := by
  refine ⟨fun h _ _ _ _ hx hy hz hxy hxz hyz =>
    adj_or_adj_or_adj_of_not_isIndContained h hx hy hz hxy hxz hyz, ?_⟩
  rintro h ⟨f⟩
  have hadj : ∀ i : Fin 3, G.Adj (f (Sum.inl 0)) (f (Sum.inr i)) := fun i =>
    f.map_rel_iff.mpr (by simp)
  have hne : ∀ i j : Fin 3, i ≠ j → f (Sum.inr i) ≠ f (Sum.inr j) := fun i j hij e =>
    hij (Sum.inr_injective (f.injective e))
  have hnadj : ∀ i j : Fin 3, ¬ G.Adj (f (Sum.inr i)) (f (Sum.inr j)) := by
    intro i j hij
    have := f.map_rel_iff.mp hij
    simp at this
  rcases h _ _ _ _ (hadj 0) (hadj 1) (hadj 2) (hne 0 1 (by decide)) (hne 0 2 (by decide))
      (hne 1 2 (by decide)) with h01 | h02 | h12
  · exact hnadj 0 1 h01
  · exact hnadj 0 2 h02
  · exact hnadj 1 2 h12

/-- A `3`-regular Hamiltonian graph in which `K_{1,3}` is not an induced subgraph has a cycle of
length `2 ^ k` with `k ≥ 2`. The conclusion is the conclusion of `Erdos64.Statement`. -/
theorem exists_isCycle_two_pow_of_not_isIndContained [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (hham : G.IsHamiltonian)
    (hclaw : ¬ completeBipartiteGraph (Fin 1) (Fin 3) ⊴ G) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k :=
  exists_isCycle_two_pow_of_isHamiltonian hreg hham
    (not_isIndContained_iff_forall_adj_or_adj_or_adj.mp hclaw)

end Erdos64
