/-
Erdős Problem 64 for cubic planar graphs: the U7 transfer from the necklace graph to the graph
`R` minus the edge `s t`.
-/
module

public import Erdos64.Core.Defs
public import Erdos64.Planar.Connectivity
public import Erdos64.Planar.HK.Interface
public import Erdos64.Planar.Necklace.Graph
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# The U7 transfer

Let `R` be a simple graph on `W`, let `s t : W` with `R.Adj s t`, and let `43 ≤ k`. Write `N` for
the necklace `necklace R s t k` and `R'` for `R.deleteEdges {s(s, t)}`. The connector `c_j` of `N`
is the edge `s((s, j), (t, j + 1))`.

* `Erdos64.Planar.Necklace.u7_transfer`: a cycle of `N` whose length is in `U7` gives a cycle of
  `R'` with the same length.
* `Erdos64.Planar.Necklace.embed_sheet0`: `R'` embeds into the sheet `0` of `N`.
* `Erdos64.Planar.Necklace.noU7_necklace`: if `R'` has no cycle with length in `U7`, then neither
  has `N`.

The proof of `u7_transfer` uses three facts about a cycle `C` of `N`, given as a closed walk.

* If `C` uses no connector, its sheets are constant, and the first coordinates of its vertices
  form a cycle of `R'`.
* If `C` uses one connector `c_j`, it uses every connector `c_m`. Otherwise `c_j` is a bridge of
  `N` minus `c_m`: the sheets `j + 1, …, m` (cyclically) have exactly two boundary edges, `c_m`
  and `c_j`.
* If `C` uses every connector, each sheet `m` holds three vertices of `C`: `(s, m)`, `(t, m)` and
  `(y, m)` with `y ≠ s, t`. So `C` has at least `3 k ≥ 129` vertices, which is more than `128`.
-/

-- The linters `unusedDecidableInType` and `unusedFintypeInType` flag the instance binders that
-- the proofs use internally (finite sums over darts and decidable membership). Removing them
-- from the statements would change the statements, so the linters are off in this file.
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

@[expose] public section

namespace Erdos64.Planar.Necklace

open SimpleGraph

variable {W : Type*} [Fintype W] [DecidableEq W] {R : SimpleGraph W} [DecidableRel R.Adj]
  {s t : W} {k : ℕ} [NeZero k]

/-! ### Lists and walks -/

/-- A path list of a relation is a chain of the relation. -/
theorem isChain_of_isPath_aux {α : Type*} {r : α → α → Prop} :
    ∀ {l : List α}, Erdos64.IsPath r l → List.IsChain r l
  | [], _ => .nil
  | [_], _ => .singleton _
  | _ :: _ :: _, h => .cons_cons h.1 (isChain_of_isPath_aux h.2)

/-- A chain of a relation is a path list of the relation. -/
theorem isPath_of_isChain_aux {α : Type*} {r : α → α → Prop} :
    ∀ {l : List α}, List.IsChain r l → Erdos64.IsPath r l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => ⟨h.rel, isPath_of_isChain_aux h.of_cons⟩

/-- A cycle list of a graph is the vertex list of a cycle walk: the walk starts at the last vertex,
and its support without the first vertex is the list. -/
theorem exists_walk_of_isCyc_aux {V : Type*} {G : SimpleGraph V} {l : List V}
    (hl : Erdos64.IsCyc G.Adj l) :
    ∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ p.support.tail = l := by
  obtain ⟨h3, hnd, hpath, hclose⟩ := hl
  have hne : l ≠ [] := by
    rintro rfl
    simp at h3
  have hadj : G.Adj (l.getLast hne) (l.head hne) :=
    hclose _ _ (List.head?_eq_some_head hne) (List.getLast?_eq_some_getLast hne)
  have hlen : (Walk.ofSupport l hne (isChain_of_isPath_aux hpath)).length + 1 = l.length := by
    rw [Walk.length_ofSupport]
    omega
  refine ⟨l.getLast hne, Walk.cons hadj (Walk.ofSupport l hne (isChain_of_isPath_aux hpath)),
    ?_, ?_⟩
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, ?_⟩
    · rw [Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).mpr
        (Walk.IsPath.mk' (by rw [Walk.support_ofSupport]; exact hnd))
    · rw [Walk.length_cons, hlen]
      exact h3
  · rw [Walk.support_cons, List.tail_cons, Walk.support_ofSupport]

/-! ### The twist and the connectors -/

omit [Fintype W] [NeZero k] in
theorem twist_of_fst_snd {x y : W} (h : x = s ∧ y = t) : twist s t k x y = 1 := by
  unfold twist
  rw [ite_eq_left h]

omit [Fintype W] [NeZero k] in
theorem twist_of_snd_fst {x y : W} (h1 : ¬(x = s ∧ y = t)) (h2 : x = t ∧ y = s) :
    twist s t k x y = -1 := by
  unfold twist
  rw [ite_eq_right h1, ite_eq_left h2]

omit [Fintype W] [NeZero k] in
theorem twist_eq_zero_of_not {x y : W} (h1 : ¬(x = s ∧ y = t)) (h2 : ¬(x = t ∧ y = s)) :
    twist s t k x y = 0 := by
  unfold twist
  rw [ite_eq_right h1, ite_eq_right h2]

/-- The connector `c_j` of the necklace: the edge from `(s, j)` to `(t, j + 1)`. -/
def connEdge (s t : W) (k : ℕ) (j : ZMod k) : Sym2 (W × ZMod k) :=
  s((s, j), (t, j + 1))

omit [DecidableRel R.Adj] [Fintype W] [NeZero k] in
/-- Two adjacent vertices of the necklace lie in one sheet when no connector joins them. -/
theorem sheet_eq_of_adj {x y : W × ZMod k} (hxy : (necklace R s t k).Adj x y)
    (hn : ∀ j : ZMod k, s(x, y) ≠ connEdge s t k j) : x.2 = y.2 := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  obtain ⟨hR, hy2⟩ := adj_necklace.1 hxy
  dsimp only at hR hy2
  by_contra hne
  by_cases h1 : x1 = s ∧ y1 = t
  · rw [twist_of_fst_snd h1] at hy2
    apply hn x2
    have ex : (x1, x2) = (s, x2) := Prod.ext h1.1 rfl
    have ey : (y1, y2) = (t, x2 + 1) := Prod.ext h1.2 hy2
    rw [connEdge, ex, ey]
  · by_cases h2 : x1 = t ∧ y1 = s
    · rw [twist_of_snd_fst h1 h2] at hy2
      apply hn y2
      have ex : (x1, x2) = (t, y2 + 1) :=
        Prod.ext h2.1 (show x2 = y2 + 1 by rw [hy2]; ring)
      have ey : (y1, y2) = (s, y2) := Prod.ext h2.2 rfl
      rw [connEdge, ex, ey, Sym2.eq_swap]
    · rw [twist_eq_zero_of_not h1 h2, add_zero] at hy2
      exact hne (show x2 = y2 from hy2.symm)

omit [DecidableRel R.Adj] [Fintype W] [NeZero k] in
/-- A walk of the necklace without connector edges stays in the sheet of its start. -/
theorem sheet_const_of_no_conn {x y : W × ZMod k} (q : (necklace R s t k).Walk x y) :
    (∀ j : ZMod k, connEdge s t k j ∉ q.edges) → ∀ z ∈ q.support, z.2 = x.2 := by
  induction q with
  | nil =>
    intro _ z hz
    rw [Walk.support_nil, List.mem_singleton] at hz
    rw [hz]
  | @cons u v w h q ih =>
    intro hc z hz
    have huv : u.2 = v.2 := sheet_eq_of_adj h (fun j hj => hc j (by
      rw [Walk.edges_cons]
      exact List.mem_cons.2 (Or.inl hj.symm)))
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · rfl
    · rw [ih (fun j hj => hc j (by
        rw [Walk.edges_cons]
        exact List.mem_cons_of_mem _ hj)) z hz, huv]

/-! ### The sheet offsets and the cut -/

/-- The offset of the sheet `i` after the sheet `j`: a natural number in `[0, k)`. -/
def offs (j i : ZMod k) : ℕ := (i - (j + 1)).val

omit [NeZero k] in
theorem offs_self_succ (j : ZMod k) : offs j (j + 1) = 0 := by
  unfold offs
  rw [sub_self, ZMod.val_zero]

theorem offs_inj {j i i' : ZMod k} (h : offs j i = offs j i') : i = i' := by
  unfold offs at h
  exact sub_left_inj.1 (ZMod.val_injective k h)

theorem offs_lt (j i : ZMod k) : offs j i < k := ZMod.val_lt _

theorem offs_self (j : ZMod k) : offs j j = k - 1 := by
  unfold offs
  have e : j - (j + 1) = -1 := by ring
  rw [e]
  have h1 : (((-1 : ZMod k).val : ℕ) : ZMod k) = -1 := ZMod.natCast_zmod_val _
  have h2 : (((-1 : ZMod k).val + 1 : ℕ) : ZMod k) = 0 := by
    rw [Nat.cast_add, Nat.cast_one, h1]
    ring
  have h3 : k ∣ (-1 : ZMod k).val + 1 := (ZMod.natCast_eq_zero_iff _ _).1 h2
  have h4 : k ≤ (-1 : ZMod k).val + 1 := Nat.le_of_dvd (by omega) h3
  have h5 : (-1 : ZMod k).val < k := ZMod.val_lt _
  omega

theorem offs_succ_of_ne (hk : 2 ≤ k) {i j : ZMod k} (hij : i ≠ j) :
    offs j (i + 1) = offs j i + 1 := by
  have hval : (i - (j + 1)).val + 1 < k := by
    by_contra hcon
    have hle : (i - (j + 1)).val < k := ZMod.val_lt _
    have heq : (i - (j + 1)).val + 1 = k := by omega
    have h0 : (((i - (j + 1)).val + 1 : ℕ) : ZMod k) = 0 := by
      rw [heq, ZMod.natCast_self]
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at h0
    have h1 : i - (j + 1) = -1 := by linear_combination h0
    exact hij (by linear_combination h1)
  have h1 : (1 : ZMod k).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (show 1 < k by omega)]
  have hlt : (i - (j + 1)).val + (1 : ZMod k).val < k := by
    rw [h1]
    exact hval
  unfold offs
  rw [show i + 1 - (j + 1) = (i - (j + 1)) + 1 by ring, ZMod.val_add_of_lt hlt, h1]

/-- The sheets `j + 1, …, m` (cyclically): the vertices whose sheet has offset at most
`offs j m`. -/
def cutSet (j m : ZMod k) : Set (W × ZMod k) := {z | offs j z.2 ≤ offs j m}

omit [Fintype W] [DecidableEq W] [NeZero k] in
theorem mem_cutSet {j m : ZMod k} {z : W × ZMod k} :
    z ∈ cutSet j m ↔ offs j z.2 ≤ offs j m :=
  Iff.rfl

omit [DecidableRel R.Adj] [Fintype W] in
/-- An edge of the necklace that leaves the cut `cutSet j m` is the connector `c_m` or `c_j`. -/
theorem cross_conn (hk : 2 ≤ k) {j m : ZMod k} {a b : W × ZMod k}
    (hab : (necklace R s t k).Adj a b) (ha : offs j a.2 ≤ offs j m)
    (hb : ¬offs j b.2 ≤ offs j m) :
    s(a, b) = connEdge s t k m ∨ s(a, b) = connEdge s t k j := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨hR, hb2⟩ := adj_necklace.1 hab
  dsimp only at hR hb2 ha hb
  by_cases h1 : a1 = s ∧ b1 = t
  · rw [twist_of_fst_snd h1] at hb2
    have ex : (a1, a2) = (s, a2) := Prod.ext h1.1 rfl
    have ey : (b1, b2) = (t, a2 + 1) := Prod.ext h1.2 hb2
    have hedge : s((a1, a2), (b1, b2)) = connEdge s t k a2 := by
      rw [connEdge, ex, ey]
    rw [hedge]
    by_cases hi : a2 = j
    · exact Or.inr (by rw [hi])
    · left
      rw [hb2, offs_succ_of_ne hk hi] at hb
      have heq : offs j a2 = offs j m := by omega
      rw [offs_inj heq]
  · by_cases h2 : a1 = t ∧ b1 = s
    · rw [twist_of_snd_fst h1 h2] at hb2
      have ha2 : a2 = b2 + 1 := by
        rw [hb2]
        ring
      have ex : (a1, a2) = (t, b2 + 1) := Prod.ext h2.1 ha2
      have ey : (b1, b2) = (s, b2) := Prod.ext h2.2 rfl
      have hedge : s((a1, a2), (b1, b2)) = connEdge s t k b2 := by
        rw [connEdge, ex, ey, Sym2.eq_swap]
      rw [hedge]
      have hbj : b2 = j := by
        by_contra hi
        have hs := offs_succ_of_ne hk hi
        rw [← ha2] at hs
        omega
      exact Or.inr (by rw [hbj])
    · exfalso
      rw [twist_eq_zero_of_not h1 h2, add_zero] at hb2
      rw [hb2] at hb
      exact hb ha

/-! ### Cycles through connectors -/

omit [DecidableRel R.Adj] [Fintype W] in
/-- A cycle of the necklace that uses the connector `c_j` uses every connector `c_m`. -/
theorem connEdge_of_mem (hk : 2 ≤ k) {a : W × ZMod k} {p : (necklace R s t k).Walk a a}
    (hp : p.IsCycle) {j : ZMod k} (hj : connEdge s t k j ∈ p.edges) (m : ZMod k) :
    connEdge s t k m ∈ p.edges := by
  by_cases hmj : m = j
  · rw [hmj]
    exact hj
  by_contra hm
  have hdis : ∀ e ∈ p.edges, e ∉ ({connEdge s t k m} : Set (Sym2 (W × ZMod k))) := by
    intro e he heq
    rw [Set.mem_singleton_iff] at heq
    exact hm (heq ▸ he)
  have hcyc : (p.toDeleteEdges _ hdis).IsCycle := Walk.IsCycle.toDeleteEdges _ _ hp hdis
  have hedges : (p.toDeleteEdges _ hdis).edges = p.edges := p.edges_transfer _
  have hmem : connEdge s t k j ∈ (p.toDeleteEdges _ hdis).edges := by
    rw [hedges]
    exact hj
  have hy : (t, j + 1) ∈ cutSet j m := by
    rw [mem_cutSet]
    change offs j (j + 1) ≤ offs j m
    rw [offs_self_succ]
    exact Nat.zero_le _
  have hlt : offs j m < k - 1 := by
    have h1 := offs_lt j m
    have h2 : offs j m ≠ k - 1 := by
      rw [← offs_self j]
      exact fun h => hmj (offs_inj h)
    omega
  have hy' : (s, j) ∉ cutSet j m := by
    rw [mem_cutSet]
    change ¬offs j j ≤ offs j m
    rw [offs_self]
    omega
  have hbound : ∀ a b : W × ZMod k,
      ((necklace R s t k).deleteEdges {connEdge s t k m}).Adj a b →
      a ∈ cutSet j m → b ∉ cutSet j m →
      s(a, b) ∈ ({connEdge s t k j} : Set (Sym2 (W × ZMod k))) := by
    intro a b hab ha hb
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hab
    rw [mem_cutSet] at ha hb
    rcases cross_conn hk hab.1 ha hb with h | h
    · exact absurd h hab.2
    · exact Set.mem_singleton_iff.2 h
  have hbridge : ((necklace R s t k).deleteEdges {connEdge s t k m}).IsBridge
      (connEdge s t k j) := by
    have hconn : connEdge s t k j = s((s, j), (t, j + 1)) := rfl
    rw [hconn, isBridge_iff]
    intro hreach
    exact Erdos64.Planar.not_reachable_deleteEdges_of_boundary hbound hy hy' hreach.symm
  exact hbridge.notMem_edges_of_isCycle hcyc hmem

omit [DecidableRel R.Adj] [Fintype W] in
/-- A cycle of the necklace that uses every connector has at least `3 k` vertices. -/
theorem three_mul_le_length_of_all (hst : R.Adj s t) {a : W × ZMod k}
    {p : (necklace R s t k).Walk a a} (hp : p.IsCycle)
    (hall : ∀ m : ZMod k, connEdge s t k m ∈ p.edges) : 3 * k ≤ p.length := by
  have hall' : ∀ m : ZMod k, s((s, m), (t, m + 1)) ∈ p.edges := hall
  have hmem : ∀ x ∈ p.support, x ∈ p.support.tail := by
    intro x hx
    rcases p.mem_support_iff.1 hx with h | h
    · rw [h]
      exact p.end_mem_tail_support hp.not_nil
    · exact h
  have hTmem : ∀ x ∈ p.support, x ∈ p.support.tail.toFinset := fun x hx =>
    List.mem_toFinset.2 (hmem x hx)
  have hTcard : p.support.tail.toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup hp.support_nodup]
    simp [List.length_tail, Walk.length_support]
  have hsheet : ∀ m : ZMod k, (s, m) ∈ p.support ∧ (t, m) ∈ p.support ∧
      ∃ y : W, y ≠ s ∧ y ≠ t ∧ (y, m) ∈ p.support := by
    intro m
    have hsm : (s, m) ∈ p.support := p.fst_mem_support_of_mem_edges (hall' m)
    have htm : (t, m) ∈ p.support := by
      have h := p.snd_mem_support_of_mem_edges (hall' (m - 1))
      rwa [sub_add_cancel] at h
    have hcard := hp.ncard_neighborSet_toSubgraph_eq_two hsm
    have hgt : 1 < (p.toSubgraph.neighborSet (s, m)).ncard := by
      rw [hcard]
      exact Nat.one_lt_two
    obtain ⟨z, hz, hzne⟩ := Set.exists_ne_of_one_lt_ncard hgt (t, m + 1)
    have hadj : p.toSubgraph.Adj (s, m) z := hz
    have hN : (necklace R s t k).Adj (s, m) z := p.toSubgraph.adj_sub hadj
    have hzsupp : z ∈ p.support := p.mem_verts_toSubgraph.1 hadj.snd_mem
    obtain ⟨y, m'⟩ := z
    obtain ⟨hRy, hm'⟩ := adj_necklace.1 hN
    dsimp only at hRy hm'
    have hyt : y ≠ t := by
      intro hyt
      apply hzne
      have h1 : twist s t k s y = 1 := by
        rw [hyt]
        exact twist_of_fst_snd ⟨rfl, rfl⟩
      rw [h1] at hm'
      rw [hyt, hm']
    have hw0 : twist s t k s y = 0 :=
      twist_eq_zero_of_not (fun h => hyt h.2) (fun h => hst.ne h.1)
    rw [hw0, add_zero] at hm'
    rw [hm'] at hzsupp
    exact ⟨hsm, htm, y, hRy.ne.symm, hyt, hzsupp⟩
  have hfib : ∀ m : ZMod k,
      3 ≤ (p.support.tail.toFinset.filter (fun x => x.2 = m)).card := by
    intro m
    obtain ⟨hsm, htm, y, hys, hyt, hym⟩ := hsheet m
    have hA : (s, m) ∈ p.support.tail.toFinset.filter (fun x => x.2 = m) :=
      Finset.mem_filter.2 ⟨hTmem _ hsm, rfl⟩
    have hB : (t, m) ∈ p.support.tail.toFinset.filter (fun x => x.2 = m) :=
      Finset.mem_filter.2 ⟨hTmem _ htm, rfl⟩
    have hC : (y, m) ∈ p.support.tail.toFinset.filter (fun x => x.2 = m) :=
      Finset.mem_filter.2 ⟨hTmem _ hym, rfl⟩
    have hne1 : (s, m) ≠ (t, m) := fun h => hst.ne (congrArg Prod.fst h)
    have hne2 : (s, m) ≠ (y, m) := fun h => hys (congrArg Prod.fst h).symm
    have hne3 : (t, m) ≠ (y, m) := fun h => hyt (congrArg Prod.fst h).symm
    have h2 := Finset.two_lt_card.2 ⟨_, hA, _, hB, _, hC, hne1, hne2, hne3⟩
    omega
  calc 3 * k = ∑ _m : ZMod k, 3 := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_comm]
    _ ≤ ∑ m : ZMod k, (p.support.tail.toFinset.filter (fun x => x.2 = m)).card :=
        Finset.sum_le_sum (fun m _ => hfib m)
    _ = p.support.tail.toFinset.card :=
        (Finset.card_eq_sum_card_fiberwise (s := p.support.tail.toFinset)
          (f := fun x : W × ZMod k => x.2) (t := Finset.univ)
          (by intro x _; exact Finset.mem_coe.2 (Finset.mem_univ _))).symm
    _ = p.length := hTcard

/-! ### Projection of a cycle in one sheet -/

omit [DecidableRel R.Adj] [Fintype W] [NeZero k] in
/-- Two adjacent vertices of one sheet are adjacent in `R` minus the edge `s t`. -/
theorem deleteEdges_adj_of_sheet (hst : R.Adj s t) (hk : 2 ≤ k) {x y : W × ZMod k}
    (hxy : (necklace R s t k).Adj x y) (hsh : x.2 = y.2) :
    (R.deleteEdges {s(s, t)}).Adj x.1 y.1 := by
  obtain ⟨hR, hy2⟩ := adj_necklace.1 hxy
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  refine ⟨hR, fun heq => ?_⟩
  rw [Sym2.eq_iff] at heq
  have : Fact (1 < k) := ⟨by omega⟩
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [twist_of_fst_snd ⟨h1, h2⟩] at hy2
    have h10 : (1 : ZMod k) = 0 := by linear_combination -hy2 - hsh
    exact one_ne_zero h10
  · rw [twist_of_snd_fst (fun h => hst.ne (h.1.symm.trans h1)) ⟨h1, h2⟩] at hy2
    have h10 : (1 : ZMod k) = 0 := by linear_combination hy2 + hsh
    exact one_ne_zero h10

omit [DecidableRel R.Adj] [Fintype W] [NeZero k] in
/-- A chain of the necklace whose vertices lie in one sheet `m` projects to a chain of `R` minus
the edge `s t`. -/
theorem isChain_map_fst_of_sheet (hst : R.Adj s t) (hk : 2 ≤ k) {m : ZMod k} :
    ∀ {l : List (W × ZMod k)}, (∀ z ∈ l, z.2 = m) →
      List.IsChain (necklace R s t k).Adj l →
      List.IsChain (R.deleteEdges {s(s, t)}).Adj (l.map Prod.fst)
  | [], _, _ => .nil
  | [_], _, _ => .singleton _
  | x :: y :: l, hm, hc => by
      rw [List.map_cons, List.map_cons]
      exact .cons_cons
        (deleteEdges_adj_of_sheet hst hk hc.rel (by rw [hm x (by simp), hm y (by simp)]))
        (isChain_map_fst_of_sheet hst hk (fun z hz => hm z (List.mem_cons_of_mem _ hz))
          hc.of_cons)

omit [DecidableRel R.Adj] [Fintype W] [NeZero k] in
/-- A cycle of the necklace in one sheet projects to a cycle of `R` minus the edge `s t`. -/
theorem isCyc_map_fst (hst : R.Adj s t) (hk : 2 ≤ k) {m : ZMod k} {l : List (W × ZMod k)}
    (hl : Erdos64.IsCyc (necklace R s t k).Adj l) (hm : ∀ z ∈ l, z.2 = m) :
    Erdos64.IsCyc (R.deleteEdges {s(s, t)}).Adj (l.map Prod.fst) := by
  obtain ⟨h3, hnd, hpath, hclose⟩ := hl
  refine ⟨by simpa using h3, ?_,
    isPath_of_isChain_aux (isChain_map_fst_of_sheet hst hk hm (isChain_of_isPath_aux hpath)), ?_⟩
  · refine List.Nodup.map_on ?_ hnd
    intro x hx y hy hxy
    exact Prod.ext hxy (by rw [hm x hx, hm y hy])
  · intro a b ha hb
    cases hh : l.head? with
    | none => simp [List.head?_map, hh] at ha
    | some a' =>
      cases hg : l.getLast? with
      | none => simp [List.getLast?_map, hg] at hb
      | some b' =>
        simp only [List.head?_map, hh, Option.map_some, Option.some.injEq] at ha
        simp only [List.getLast?_map, hg, Option.map_some, Option.some.injEq] at hb
        subst ha hb
        exact deleteEdges_adj_of_sheet hst hk (hclose a' b' hh hg)
          ((hm b' (List.mem_of_mem_getLast? (Option.mem_def.2 hg))).trans
            (hm a' (List.mem_of_mem_head? (Option.mem_def.2 hh))).symm)

/-! ### The main results -/

omit [Fintype W] [DecidableRel R.Adj] in
/-- **The U7 transfer.** A cycle of the necklace whose length is in `U7` gives a cycle of `R` minus
the edge `s t` with the same length. -/
theorem u7_transfer (hst : R.Adj s t) (hk : 43 ≤ k) (l : List (W × ZMod k))
    (hl : Erdos64.IsCyc (necklace R s t k).Adj l) (hU : l.length ∈ Erdos64.Planar.HK.U7) :
    ∃ l' : List W, Erdos64.IsCyc (R.deleteEdges {s(s, t)}).Adj l' ∧ l'.length = l.length := by
  have hle : l.length ≤ 128 := by
    simp only [Erdos64.Planar.HK.U7, Finset.mem_insert, Finset.mem_singleton] at hU
    omega
  obtain ⟨a, p, hp, htail⟩ := exists_walk_of_isCyc_aux hl
  have hplen : p.length = l.length := by
    rw [← htail, List.length_tail, Walk.length_support]
    omega
  by_cases hc : ∃ j : ZMod k, connEdge s t k j ∈ p.edges
  · exfalso
    obtain ⟨j, hj⟩ := hc
    have hall : ∀ m : ZMod k, connEdge s t k m ∈ p.edges :=
      fun m => connEdge_of_mem (by omega) hp hj m
    have h3 := three_mul_le_length_of_all hst hp hall
    omega
  · have hc' : ∀ j : ZMod k, connEdge s t k j ∉ p.edges := fun j hj => hc ⟨j, hj⟩
    have hsh : ∀ z ∈ l, z.2 = a.2 := by
      intro z hz
      apply sheet_const_of_no_conn p hc' z
      rw [Walk.mem_support_iff]
      exact Or.inr (by rw [htail]; exact hz)
    exact ⟨l.map Prod.fst, isCyc_map_fst hst (by omega) hl hsh, by simp⟩

omit [DecidableRel R.Adj] [Fintype W] [NeZero k] in
/-- The graph `R` minus the edge `s t` embeds into the sheet `0` of the necklace. -/
theorem embed_sheet0 (x y : W)
    (h : (R.deleteEdges {s(s, t)}).Adj x y) : (necklace R s t k).Adj (x, 0) (y, 0) := by
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at h
  obtain ⟨hR, hne⟩ := h
  have h1 : ¬(x = s ∧ y = t) := fun h => hne (by rw [h.1, h.2])
  have h2 : ¬(x = t ∧ y = s) := fun h => hne (by rw [h.1, h.2, Sym2.eq_swap])
  rw [adj_necklace]
  refine ⟨hR, ?_⟩
  change (0 : ZMod k) = 0 + twist s t k x y
  rw [twist_eq_zero_of_not h1 h2, add_zero]

omit [Fintype W] [DecidableRel R.Adj] in
/-- If `R` minus the edge `s t` has no cycle with length in `U7`, then the necklace has none. -/
theorem noU7_necklace (hst : R.Adj s t) (hk : 43 ≤ k)
    (hR : ∀ l' : List W, Erdos64.IsCyc (R.deleteEdges {s(s, t)}).Adj l' →
      l'.length ∉ Erdos64.Planar.HK.U7) :
    ∀ l : List (W × ZMod k), Erdos64.IsCyc (necklace R s t k).Adj l →
      l.length ∉ Erdos64.Planar.HK.U7 := by
  intro l hl hU
  obtain ⟨l', hl', hlen⟩ := u7_transfer hst hk l hl hU
  exact hR l' hl' (by rw [hlen]; exact hU)

end Erdos64.Planar.Necklace
