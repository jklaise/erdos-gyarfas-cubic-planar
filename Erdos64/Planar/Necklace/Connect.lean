/-
Erdős Problem 64 for cubic planar graphs: connectivity of the necklace graph `N_k` (Track N).
-/
module

public import Erdos64.Planar.Necklace.Graph
public import Erdos64.Planar.Connectivity

/-!
# Connectivity of the necklace graph

Let `R` be a `3`-regular `3`-edge-connected graph on `W` and `s t` an edge of `R`. The necklace
`necklace R s t k` is a ring of `k` copies of `R` (sheets), where the edge `s t` of each sheet is
replaced by the connector `(s, i) (t, i + 1)`. The sheet graph `sheetG R s t` is `R` without the
edge `s t`.

The proof uses the boundary argument `Erdos64.Planar.false_of_boundary_card_le_two` in `R`. It
gives `claimQ`: the sheet graph minus one vertex is connected. It gives `claimS`: after removing
two non-pole vertices, each vertex reaches `s` or `t`.
-/

-- The linters `unusedDecidableInType` and `unusedFintypeInType` flag the instance binders that
-- the proofs use internally (the neighbour finsets of `R`). Removing them from the statements
-- would change the statements, so the linters are off in this file, as in `Faces.lean`.
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

@[expose] public section

namespace Erdos64.Planar.Necklace

open SimpleGraph Finset

variable {W : Type*} [DecidableEq W]

/-- The sheet graph: `R` without the edge `s t`. -/
abbrev sheetG (R : SimpleGraph W) (s t : W) : SimpleGraph W := R.deleteEdges {s(s, t)}

omit [DecidableEq W] in
theorem sheetG_adj {R : SimpleGraph W} {s t x y : W} :
    (sheetG R s t).Adj x y ↔ R.Adj x y ∧ s(x, y) ≠ s(s, t) := by
  simp [sheetG, deleteEdges_adj]

theorem twist_zero_sheet {R : SimpleGraph W} {s t : W} {k : ℕ} {x y : W}
    (h : (sheetG R s t).Adj x y) : twist s t k x y = 0 := by
  rw [sheetG_adj] at h
  have h1 : ¬(x = s ∧ y = t) := fun h1 => h.2 (by rw [h1.1, h1.2])
  have h2 : ¬(x = t ∧ y = s) := fun h2 => h.2 (by rw [h2.1, h2.2, Sym2.eq_swap])
  simp [twist, h1, h2]

theorem twist_zero_avoid {s t : W} {k : ℕ} {c x y : W} (hc : c = s ∨ c = t)
    (hx : x ≠ c) (hy : y ≠ c) : twist s t k x y = 0 := by
  have h1 : ¬(x = s ∧ y = t) := by
    rintro ⟨h1, h2⟩
    rcases hc with hc | hc
    · exact hx (h1.trans hc.symm)
    · exact hy (h2.trans hc.symm)
  have h2 : ¬(x = t ∧ y = s) := by
    rintro ⟨h1, h2⟩
    rcases hc with hc | hc
    · exact hy (h2.trans hc.symm)
    · exact hx (h1.trans hc.symm)
  simp [twist, h1, h2]

theorem twist_st {s t : W} {k : ℕ} : twist s t k s t = 1 := by
  simp [twist]

section Av

variable {V : Type*} {N : SimpleGraph V} {a b : V}

/-- An `N`-walk from `y` to `z` that avoids `a` and `b`. -/
def Av (N : SimpleGraph V) (a b : V) (y z : V) : Prop :=
  ∃ p : N.Walk y z, ∀ v ∈ p.support, v ≠ a ∧ v ≠ b

theorem Av.refl {y : V} (hy : y ≠ a ∧ y ≠ b) : Av N a b y y := by
  refine ⟨Walk.nil, fun v hv => ?_⟩
  rw [Walk.support_nil, List.mem_singleton] at hv
  rw [hv]
  exact hy

theorem Av.symm {y z : V} (h : Av N a b y z) : Av N a b z y := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.reverse, fun v hv => hp v ?_⟩
  rw [Walk.support_reverse, List.mem_reverse] at hv
  exact hv

theorem Av.trans {y z w : V} (h1 : Av N a b y z) (h2 : Av N a b z w) : Av N a b y w := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  refine ⟨p.append q, fun v hv => ?_⟩
  rw [Walk.mem_support_append_iff] at hv
  rcases hv with hv | hv
  · exact hp v hv
  · exact hq v hv

theorem Av.of_adj {y z : V} (h : N.Adj y z) (hy : y ≠ a ∧ y ≠ b) (hz : z ≠ a ∧ z ≠ b) :
    Av N a b y z := by
  refine ⟨Walk.cons h Walk.nil, fun v hv => ?_⟩
  have hv' : v = y ∨ v = z := by simpa using hv
  rcases hv' with hv' | hv'
  · rw [hv']; exact hy
  · rw [hv']; exact hz

theorem Av.comm {y z : V} (h : Av N a b y z) : Av N b a y z := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun v hv => ⟨(hp v hv).2, (hp v hv).1⟩⟩

end Av

/-- The inclusion of the sheet graph into sheet `m` of the necklace. -/
def sheetHom (R : SimpleGraph W) (s t : W) (k : ℕ) (m : ZMod k) :
    sheetG R s t →g necklace R s t k where
  toFun x := (x, m)
  map_rel' := fun {x y} h =>
    adj_necklace.2 ⟨(sheetG_adj.1 h).1, by simp [twist_zero_sheet h]⟩

/-- A walk in the sheet graph gives an `N`-walk inside one sheet, avoiding `a` and `b`. -/
theorem Av.of_sheet {R : SimpleGraph W} {s t : W} {k : ℕ} {a b : W × ZMod k} {m : ZMod k}
    {x y : W} (p : (sheetG R s t).Walk x y)
    (hp : ∀ z ∈ p.support, (z, m) ≠ a ∧ (z, m) ≠ b) :
    Av (necklace R s t k) a b (x, m) (y, m) := by
  induction p with
  | nil => exact Av.refl (hp _ (by simp))
  | @cons u w v hadj q ih =>
    have hu := hp u (by simp)
    have hw := hp w (by simp [Walk.start_mem_support])
    have h0 : twist s t k u w = 0 := twist_zero_sheet hadj
    have hadjN : (necklace R s t k).Adj (u, m) (w, m) :=
      adj_necklace.2 ⟨(sheetG_adj.1 hadj).1, by simp [h0]⟩
    exact Av.trans (Av.of_adj hadjN hu hw) (ih fun z hz => hp z (by simp [hz]))

/-- An `R`-walk avoiding the pole `c` (`c = s` or `c = t`) gives an `N`-walk inside one sheet. -/
theorem Av.of_Rwalk {R : SimpleGraph W} {s t : W} {k : ℕ} {c : W} (hc : c = s ∨ c = t)
    {a b : W × ZMod k} {m : ZMod k} {x y : W} (q : R.Walk x y)
    (hq : ∀ z ∈ q.support, z ≠ c ∧ (z, m) ≠ a ∧ (z, m) ≠ b) :
    Av (necklace R s t k) a b (x, m) (y, m) := by
  induction q with
  | nil => exact Av.refl (hq _ (by simp)).2
  | @cons u w v hadj q ih =>
    have hu := hq u (by simp)
    have hw := hq w (by simp [Walk.start_mem_support])
    have h0 : twist s t k u w = 0 := twist_zero_avoid hc hu.1 hw.1
    have hadjN : (necklace R s t k).Adj (u, m) (w, m) :=
      adj_necklace.2 ⟨hadj, by simp [h0]⟩
    exact Av.trans (Av.of_adj hadjN hu.2 hw.2) (ih fun z hz => hq z (by simp [hz]))

/-- The side lemma: if `D` contains `y` but not `y'`, and every edge of `R` leaving `D` ends at
`α` or is the edge `s t`, then `D` contains at least two neighbours of `α`. -/
theorem two_le_card_nbr {R : SimpleGraph W} [Fintype W] [DecidableRel R.Adj]
    (h3 : R.IsEdgeConnected 3) (s t α : W) (D : W → Prop) [DecidablePred D] {y y' : W}
    (hy : D y) (hy' : ¬ D y')
    (hD : ∀ u v, R.Adj u v → D u → ¬ D v → v = α ∨ s(u, v) = s(s, t)) :
    2 ≤ ((R.neighborFinset α).filter D).card := by
  by_contra hlt
  rw [not_le] at hlt
  have hcard : (((R.neighborFinset α).filter D).image (fun z => s(α, z)) ∪
      ({s(s, t)} : Finset (Sym2 W))).card ≤ 2 := by
    have h1 := Finset.card_union_le (((R.neighborFinset α).filter D).image (fun z => s(α, z)))
      ({s(s, t)} : Finset (Sym2 W))
    have h2 : (((R.neighborFinset α).filter D).image (fun z => s(α, z))).card ≤
        ((R.neighborFinset α).filter D).card := Finset.card_image_le
    have h4 : ({s(s, t)} : Finset (Sym2 W)).card = 1 := Finset.card_singleton _
    omega
  refine Erdos64.Planar.false_of_boundary_card_le_two h3 (X := {z | D z}) hcard ?_ hy hy'
  intro u v huv hu hv
  rcases hD u v huv hu hv with hvα | he
  · apply Finset.mem_union_left
    rw [hvα] at huv ⊢
    refine Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨?_, hu⟩, ?_⟩
    · rw [SimpleGraph.mem_neighborFinset]
      exact huv.symm
    · show s(α, u) = s(u, α)
      exact Sym2.eq_swap
  · apply Finset.mem_union_right
    rw [Finset.mem_singleton]
    exact he

/-- The vertices `z` that `y` reaches in the sheet graph by a walk avoiding `α`, with `z ≠ α`. -/
abbrev ReachAvoid (R : SimpleGraph W) (s t : W) (α y z : W) : Prop :=
  z ≠ α ∧ ∃ p : (sheetG R s t).Walk y z, ∀ w ∈ p.support, w ≠ α

/-- Claim Q: the sheet graph minus one vertex `α` is connected. -/
theorem claimQ {R : SimpleGraph W} [Fintype W] [DecidableRel R.Adj] (h3 : R.IsEdgeConnected 3)
    (hreg : R.IsRegularOfDegree 3) (s t α y y' : W) (hy : y ≠ α) (hy' : y' ≠ α) :
    ∃ p : (sheetG R s t).Walk y y', ∀ z ∈ p.support, z ≠ α := by
  classical
  by_contra hcon
  have hyD : ReachAvoid R s t α y y :=
    ⟨hy, Walk.nil, fun w hw => by
      rw [Walk.support_nil, List.mem_singleton] at hw
      rw [hw]
      exact hy⟩
  have hy'notD : ¬ ReachAvoid R s t α y y' := fun h => hcon h.2
  -- the boundary of `ReachAvoid R s t α y`
  have hb1 : ∀ u v, R.Adj u v → ReachAvoid R s t α y u → ¬ ReachAvoid R s t α y v →
      v = α ∨ s(u, v) = s(s, t) := by
    intro u v huv hu hv
    by_cases hvα : v = α
    · exact Or.inl hvα
    by_cases he : s(u, v) = s(s, t)
    · exact Or.inr he
    exfalso
    obtain ⟨_, p, hp⟩ := hu
    have hadj : (sheetG R s t).Adj u v := sheetG_adj.2 ⟨huv, he⟩
    apply hv
    refine ⟨hvα, p.concat hadj, fun w hw => ?_⟩
    exact (avoid_concat (fun x hx => ⟨hp x hx, hp x hx⟩) hadj hvα hvα w hw).1
  have c1 : 2 ≤ ((R.neighborFinset α).filter (ReachAvoid R s t α y)).card :=
    two_le_card_nbr h3 s t α (ReachAvoid R s t α y) hyD hy'notD hb1
  -- the complementary side `D2`
  have hy2 : (fun z => z ≠ α ∧ ¬ ReachAvoid R s t α y z) y' := ⟨hy', hy'notD⟩
  have hy2n : ¬ (fun z => z ≠ α ∧ ¬ ReachAvoid R s t α y z) y := fun h => h.2 hyD
  have hb2 : ∀ u v, R.Adj u v → (fun z => z ≠ α ∧ ¬ ReachAvoid R s t α y z) u →
      ¬ (fun z => z ≠ α ∧ ¬ ReachAvoid R s t α y z) v → v = α ∨ s(u, v) = s(s, t) := by
    intro u v huv hu hv
    by_cases hvα : v = α
    · exact Or.inl hvα
    by_cases he : s(u, v) = s(s, t)
    · exact Or.inr he
    exfalso
    have hv1 : ReachAvoid R s t α y v := by
      by_contra hnr
      exact hv ⟨hvα, hnr⟩
    obtain ⟨_, p, hp⟩ := hv1
    have hadj : (sheetG R s t).Adj v u := sheetG_adj.2 ⟨huv.symm, by rw [Sym2.eq_swap]; exact he⟩
    exact hu.2 ⟨hu.1, p.concat hadj, fun w hw =>
      (avoid_concat (fun x hx => ⟨hp x hx, hp x hx⟩) hadj hu.1 hu.1 w hw).1⟩
  have c2 : 2 ≤ ((R.neighborFinset α).filter
      (fun z => z ≠ α ∧ ¬ ReachAvoid R s t α y z)).card :=
    two_le_card_nbr h3 s t α (fun z => z ≠ α ∧ ¬ ReachAvoid R s t α y z) hy2 hy2n hb2
  -- the two sides are disjoint subsets of the neighbourhood of `α`, which has `3` elements
  have hNA : (R.neighborFinset α).card = 3 := by
    rw [card_neighborFinset_eq_degree, hreg α]
  have hdisj : Disjoint ((R.neighborFinset α).filter (ReachAvoid R s t α y))
      ((R.neighborFinset α).filter (fun z => z ≠ α ∧ ¬ ReachAvoid R s t α y z)) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    exact (Finset.mem_filter.1 h2).2.2 (Finset.mem_filter.1 h1).2
  have hU : ((R.neighborFinset α).filter (ReachAvoid R s t α y)) ∪
      ((R.neighborFinset α).filter (fun z => z ≠ α ∧ ¬ ReachAvoid R s t α y z)) ⊆
      R.neighborFinset α :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hle := Finset.card_le_card hU
  rw [Finset.card_union_of_disjoint hdisj, hNA] at hle
  omega

/-- Claim S: two non-pole vertices `α`, `β` removed from a sheet; a vertex `x` outside them
reaches `s` or `t` in the sheet graph avoiding `α` and `β`. -/
theorem claimS {R : SimpleGraph W} [Fintype W] [DecidableRel R.Adj]
    (hreg : R.IsRegularOfDegree 3) (h3 : R.IsEdgeConnected 3) (s t : W) {α β x : W}
    (hαs : α ≠ s) (hβs : β ≠ s) (hxα : x ≠ α) (hxβ : x ≠ β) :
    (∃ p : (sheetG R s t).Walk x s, ∀ z ∈ p.support, z ≠ α ∧ z ≠ β) ∨
      (∃ p : (sheetG R s t).Walk x t, ∀ z ∈ p.support, z ≠ α ∧ z ≠ β) := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  -- one edge of the sheet graph extends a walk from `x` avoiding `α` and `β`
  have hcl : ∀ u v, R.Adj u v →
      (∃ p : (sheetG R s t).Walk x u, ∀ z ∈ p.support, z ≠ α ∧ z ≠ β) →
      v ≠ α → v ≠ β → ∃ p : (sheetG R s t).Walk x v, ∀ z ∈ p.support, z ≠ α ∧ z ≠ β := by
    rintro u v huv ⟨p, hp⟩ hvα hvβ
    by_cases he : s(u, v) = s(s, t)
    · exfalso
      rcases Sym2.eq_iff.1 he with ⟨hu, _⟩ | ⟨hu, _⟩
      · exact hcon.1 (by subst hu; exact ⟨p, hp⟩)
      · exact hcon.2 (by subst hu; exact ⟨p, hp⟩)
    · have hadj : (sheetG R s t).Adj u v := sheetG_adj.2 ⟨huv, he⟩
      exact ⟨p.concat hadj, avoid_concat hp hadj hvα hvβ⟩
  -- the set of vertices reached from `x` is closed along any walk of `R` avoiding `α`, `β`
  have hclosed : ∀ {u v : W} (q : R.Walk u v), (∀ z ∈ q.support, z ≠ α ∧ z ≠ β) →
      (∃ p : (sheetG R s t).Walk x u, ∀ z ∈ p.support, z ≠ α ∧ z ≠ β) →
      ∃ p : (sheetG R s t).Walk x v, ∀ z ∈ p.support, z ≠ α ∧ z ≠ β := by
    intro u v q
    induction q with
    | nil => exact fun _ h => h
    | @cons u' w v' hadj q ih =>
      intro hq h
      have hw := hq w (by simp [Walk.start_mem_support])
      exact ih (fun z hz => hq z (by simp [hz])) (hcl _ _ hadj h hw.1 hw.2)
  obtain ⟨q, hq⟩ := exists_walk_avoiding_of_isEdgeConnected_three hreg h3 (a := α) (b := β)
    (y := x) (y' := s) hxα hxβ hαs.symm hβs.symm
  have hx0 : ∃ p : (sheetG R s t).Walk x x, ∀ z ∈ p.support, z ≠ α ∧ z ≠ β :=
    ⟨Walk.nil, fun z hz => by
      rw [Walk.support_nil, List.mem_singleton] at hz
      rw [hz]
      exact ⟨hxα, hxβ⟩⟩
  exact hcon.1 (hclosed q hq hx0)

omit [DecidableEq W] in
/-- A point of `W × ZMod k` whose sheet is not `m` differs from `(z, m)`. -/
theorem ne_of_snd {k : ℕ} {p : W × ZMod k} {m : ZMod k} (h : p.2 ≠ m) (z : W) :
    (z, m) ≠ p := by
  rintro rfl
  exact h rfl

omit [DecidableEq W] in
/-- Two points that avoid the removed points `a` and `b` in the same sheet give the removed
points' coordinates. -/
theorem avoid_of_cover {k : ℕ} {a b : W × ZMod k} {m : ZMod k} {α β z : W}
    (hcov : ∀ v : W, (v, m) = a ∨ (v, m) = b → v = α ∨ v = β) (hz : z ≠ α ∧ z ≠ β) :
    (z, m) ≠ a ∧ (z, m) ≠ b := by
  constructor
  · intro h
    rcases hcov z (Or.inl h) with h' | h'
    · exact hz.1 h'
    · exact hz.2 h'
  · intro h
    rcases hcov z (Or.inr h) with h' | h'
    · exact hz.1 h'
    · exact hz.2 h'

omit [DecidableEq W] in
theorem pair_eq {k : ℕ} (p : W × ZMod k) {m : ZMod k} (h : p.2 = m) : (p.1, m) = p :=
  Prod.ext rfl h.symm

/-- A sheet with no removed point: `R` minus the edge `s t` is connected. -/
theorem sheet_free {R : SimpleGraph W} [Fintype W] [DecidableRel R.Adj] {s t : W} {k : ℕ}
    {a b : W × ZMod k} {m : ZMod k} (h3 : R.IsEdgeConnected 3) (ha : a.2 ≠ m) (hb : b.2 ≠ m)
    (x x' : W) : Av (necklace R s t k) a b (x, m) (x', m) := by
  have hlt : ({s(s, t)} : Set (Sym2 W)).encard < 3 := by
    rw [Set.encard_singleton]
    norm_num
  obtain ⟨p⟩ := h3 x x' hlt
  exact Av.of_sheet p (fun z _ => ⟨ne_of_snd ha z, ne_of_snd hb z⟩)

/-- A sheet with one removed `W`-vertex `α` (pole or not): `claimQ` gives the walk. -/
theorem sheet_single {R : SimpleGraph W} [Fintype W] [DecidableRel R.Adj] {s t : W} {k : ℕ}
    {a b : W × ZMod k} {m : ZMod k} (hreg : R.IsRegularOfDegree 3) (h3 : R.IsEdgeConnected 3)
    {α x x' : W} (hα : (α, m) = a ∨ (α, m) = b)
    (hcov : ∀ v : W, (v, m) = a ∨ (v, m) = b → v = α)
    (hx : (x, m) ≠ a ∧ (x, m) ≠ b) (hx' : (x', m) ≠ a ∧ (x', m) ≠ b) :
    Av (necklace R s t k) a b (x, m) (x', m) := by
  have hxα : x ≠ α := by
    rintro rfl
    rcases hα with h | h
    · exact hx.1 h
    · exact hx.2 h
  have hx'α : x' ≠ α := by
    rintro rfl
    rcases hα with h | h
    · exact hx'.1 h
    · exact hx'.2 h
  obtain ⟨p, hp⟩ := claimQ h3 hreg s t α x x' hxα hx'α
  exact Av.of_sheet p (fun z hz => avoid_of_cover (β := α) (fun v hv => Or.inl (hcov v hv))
    ⟨hp z hz, hp z hz⟩)

/-- A sheet with two removed `W`-vertices `α`, `β` one of which is a pole: the walk in `R`
avoiding `α` and `β` lies in the sheet graph. -/
theorem sheet_pole {R : SimpleGraph W} [Fintype W] [DecidableRel R.Adj] {s t : W} {k : ℕ}
    {a b : W × ZMod k} {m : ZMod k} (hreg : R.IsRegularOfDegree 3) (h3 : R.IsEdgeConnected 3)
    {α β x x' : W} (hpole : (α = s ∨ α = t) ∨ (β = s ∨ β = t))
    (hα : (α, m) = a ∨ (α, m) = b) (hβ : (β, m) = a ∨ (β, m) = b)
    (hcov : ∀ v : W, (v, m) = a ∨ (v, m) = b → v = α ∨ v = β)
    (hx : (x, m) ≠ a ∧ (x, m) ≠ b) (hx' : (x', m) ≠ a ∧ (x', m) ≠ b) :
    Av (necklace R s t k) a b (x, m) (x', m) := by
  have hxα : x ≠ α := by
    rintro rfl
    rcases hα with h | h
    · exact hx.1 h
    · exact hx.2 h
  have hxβ : x ≠ β := by
    rintro rfl
    rcases hβ with h | h
    · exact hx.1 h
    · exact hx.2 h
  have hx'α : x' ≠ α := by
    rintro rfl
    rcases hα with h | h
    · exact hx'.1 h
    · exact hx'.2 h
  have hx'β : x' ≠ β := by
    rintro rfl
    rcases hβ with h | h
    · exact hx'.1 h
    · exact hx'.2 h
  obtain ⟨q, hq⟩ := exists_walk_avoiding_of_isEdgeConnected_three hreg h3 hxα hxβ hx'α hx'β
  have hF : ∀ z ∈ q.support, (z, m) ≠ a ∧ (z, m) ≠ b :=
    fun z hz => avoid_of_cover hcov (hq z hz)
  rcases hpole with hc | hc
  · exact Av.of_Rwalk hc q (fun z hz => ⟨(hq z hz).1, hF z hz⟩)
  · exact Av.of_Rwalk hc q (fun z hz => ⟨(hq z hz).2, hF z hz⟩)

/-- A sheet with two removed `W`-vertices `α`, `β`, neither a pole: each vertex reaches a pole. -/
theorem sheet_nonpole {R : SimpleGraph W} [Fintype W] [DecidableRel R.Adj] {s t : W} {k : ℕ}
    {a b : W × ZMod k} {m : ZMod k} (hreg : R.IsRegularOfDegree 3) (h3 : R.IsEdgeConnected 3)
    {α β x : W} (hα : (α, m) = a ∨ (α, m) = b) (hβ : (β, m) = a ∨ (β, m) = b)
    (hcov : ∀ v : W, (v, m) = a ∨ (v, m) = b → v = α ∨ v = β)
    (hs : (s, m) ≠ a ∧ (s, m) ≠ b) (hx : (x, m) ≠ a ∧ (x, m) ≠ b) :
    Av (necklace R s t k) a b (x, m) (s, m) ∨ Av (necklace R s t k) a b (x, m) (t, m) := by
  have hαs : α ≠ s := by
    rintro rfl
    rcases hα with h | h
    · exact hs.1 h
    · exact hs.2 h
  have hβs : β ≠ s := by
    rintro rfl
    rcases hβ with h | h
    · exact hs.1 h
    · exact hs.2 h
  have hxα : x ≠ α := by
    rintro rfl
    rcases hα with h | h
    · exact hx.1 h
    · exact hx.2 h
  have hxβ : x ≠ β := by
    rintro rfl
    rcases hβ with h | h
    · exact hx.1 h
    · exact hx.2 h
  rcases claimS hreg h3 s t hαs hβs hxα hxβ with ⟨p, hp⟩ | ⟨p, hp⟩
  · exact Or.inl (Av.of_sheet p (fun z hz => avoid_of_cover hcov (hp z hz)))
  · exact Or.inr (Av.of_sheet p (fun z hz => avoid_of_cover hcov (hp z hz)))

omit [DecidableEq W] in
/-- The removed points of a sheet are covered by two `W`-vertices. -/
theorem pole_cover {k : ℕ} {s t : W} {a b : W × ZMod k} {m : ZMod k} {c : W}
    (hc : (c, m) = a ∨ (c, m) = b) (hcp : c = s ∨ c = t) :
    ∃ α β : W, ((α, m) = a ∨ (α, m) = b) ∧ ((β, m) = a ∨ (β, m) = b) ∧
      (∀ v : W, (v, m) = a ∨ (v, m) = b → v = α ∨ v = β) ∧
      ((α = s ∨ α = t) ∨ (β = s ∨ β = t)) := by
  by_cases ha : a.2 = m
  · by_cases hb : b.2 = m
    · refine ⟨a.1, b.1, Or.inl (pair_eq a ha), Or.inr (pair_eq b hb), ?_, ?_⟩
      · intro v hv
        rcases hv with h | h
        · exact Or.inl (congrArg Prod.fst h)
        · exact Or.inr (congrArg Prod.fst h)
      · rcases hc with h | h
        · have e : c = a.1 := congrArg Prod.fst h
          left
          rw [← e]
          exact hcp
        · have e : c = b.1 := congrArg Prod.fst h
          right
          rw [← e]
          exact hcp
    · refine ⟨a.1, a.1, Or.inl (pair_eq a ha), Or.inl (pair_eq a ha), ?_, ?_⟩
      · intro v hv
        rcases hv with h | h
        · exact Or.inl (congrArg Prod.fst h)
        · exact absurd (congrArg Prod.snd h).symm hb
      · rcases hc with h | h
        · have e : c = a.1 := congrArg Prod.fst h
          left
          rw [← e]
          exact hcp
        · exact absurd (congrArg Prod.snd h).symm hb
  · by_cases hb : b.2 = m
    · refine ⟨b.1, b.1, Or.inr (pair_eq b hb), Or.inr (pair_eq b hb), ?_, ?_⟩
      · intro v hv
        rcases hv with h | h
        · exact absurd (congrArg Prod.snd h).symm ha
        · exact Or.inl (congrArg Prod.fst h)
      · rcases hc with h | h
        · exact absurd (congrArg Prod.snd h).symm ha
        · have e : c = b.1 := congrArg Prod.fst h
          left
          rw [← e]
          exact hcp
    · exfalso
      rcases hc with h | h
      · exact ha (congrArg Prod.snd h).symm
      · exact hb (congrArg Prod.snd h).symm

/-- A vertex outside the removed points reaches a free pole `q` of its sheet when the other pole
`c` is removed. -/
theorem attach_pole {R : SimpleGraph W} [Fintype W] [DecidableRel R.Adj] {s t : W} {k : ℕ}
    {a b : W × ZMod k} {m : ZMod k} (hreg : R.IsRegularOfDegree 3) (h3 : R.IsEdgeConnected 3)
    {c q x : W} (hcp : c = s ∨ c = t) (hc : (c, m) = a ∨ (c, m) = b)
    (hq : (q, m) ≠ a ∧ (q, m) ≠ b) (hx : (x, m) ≠ a ∧ (x, m) ≠ b) :
    Av (necklace R s t k) a b (x, m) (q, m) := by
  obtain ⟨α, β, hα, hβ, hcov, hpole⟩ := pole_cover hc hcp
  exact sheet_pole hreg h3 hpole hα hβ hcov hx hq

/-- A vertex outside the removed points reaches `s` or `t` of its sheet when both poles are free. -/
theorem attach_free {R : SimpleGraph W} [Fintype W] [DecidableRel R.Adj] {s t : W} {k : ℕ}
    {a b : W × ZMod k} {m : ZMod k} (hreg : R.IsRegularOfDegree 3) (h3 : R.IsEdgeConnected 3)
    (hs : (s, m) ≠ a ∧ (s, m) ≠ b) (x : W) (hx : (x, m) ≠ a ∧ (x, m) ≠ b) :
    Av (necklace R s t k) a b (x, m) (s, m) ∨ Av (necklace R s t k) a b (x, m) (t, m) := by
  by_cases ha : a.2 = m
  · by_cases hb : b.2 = m
    · by_cases hab : a.1 = b.1
      · refine Or.inl (sheet_single hreg h3 (α := a.1) (Or.inl (pair_eq a ha)) ?_ hx hs)
        intro v hv
        rcases hv with h | h
        · exact congrArg Prod.fst h
        · exact (congrArg Prod.fst h).trans hab.symm
      · have hcov : ∀ v : W, (v, m) = a ∨ (v, m) = b → v = a.1 ∨ v = b.1 := by
          intro v hv
          rcases hv with h | h
          · exact Or.inl (congrArg Prod.fst h)
          · exact Or.inr (congrArg Prod.fst h)
        exact sheet_nonpole hreg h3 (Or.inl (pair_eq a ha)) (Or.inr (pair_eq b hb)) hcov hs hx
    · refine Or.inl (sheet_single hreg h3 (α := a.1) (Or.inl (pair_eq a ha)) ?_ hx hs)
      intro v hv
      rcases hv with h | h
      · exact congrArg Prod.fst h
      · exact absurd (congrArg Prod.snd h).symm hb
  · by_cases hb : b.2 = m
    · refine Or.inl (sheet_single hreg h3 (α := b.1) (Or.inr (pair_eq b hb)) ?_ hx hs)
      intro v hv
      rcases hv with h | h
      · exact absurd (congrArg Prod.snd h).symm ha
      · exact congrArg Prod.fst h
    · exact Or.inl (sheet_free h3 ha hb x s)

/-- A natural number `r` with `0 < r < k` is nonzero in `ZMod k`. -/
theorem natCast_ne_zero_of_lt {k r : ℕ} (hr0 : 0 < r) (hrk : r < k) : (r : ZMod k) ≠ 0 := by
  intro h
  have hdvd : k ∣ r := (ZMod.natCast_eq_zero_iff r k).1 h
  exact absurd (Nat.le_of_dvd hr0 hdvd) (by omega)

omit [DecidableEq W] in
/-- A point `p` of sheet `m` is not the point `(z, m + r)` for `0 < r < k`. -/
theorem shift_ne {k : ℕ} {p : W × ZMod k} {m : ZMod k} {r : ℕ} (hp : p.2 = m) (hr0 : 0 < r)
    (hrk : r < k) (z : W) : (z, m + (r : ZMod k)) ≠ p := by
  intro h
  have e : m + (r : ZMod k) = m := (congrArg Prod.snd h).trans hp
  have h0 : (r : ZMod k) = 0 := by simpa using e
  exact natCast_ne_zero_of_lt hr0 hrk h0

/-- The chain of connectors and sheet bridges from `(s, m)` to `(t, m + (n + 1))`. -/
theorem chain_connect {R : SimpleGraph W} {s t : W} {k : ℕ} {a b : W × ZMod k}
    (hst : R.Adj s t) (m : ZMod k) (n : ℕ)
    (hc : ∀ r : ℕ, r ≤ n → (s, m + (r : ZMod k)) ≠ a ∧ (s, m + (r : ZMod k)) ≠ b ∧
      (t, m + ((r + 1 : ℕ) : ZMod k)) ≠ a ∧ (t, m + ((r + 1 : ℕ) : ZMod k)) ≠ b)
    (hb : ∀ r : ℕ, 1 ≤ r → r ≤ n →
      Av (necklace R s t k) a b (t, m + (r : ZMod k)) (s, m + (r : ZMod k))) :
    Av (necklace R s t k) a b (s, m) (t, m + ((n + 1 : ℕ) : ZMod k)) := by
  induction n with
  | zero =>
    have h := hc 0 (Nat.le_refl 0)
    simp only [Nat.cast_zero, add_zero, Nat.zero_add, Nat.cast_one] at h ⊢
    have hadj : (necklace R s t k).Adj (s, m) (t, m + 1) :=
      adj_necklace.2 ⟨hst, by simp [twist_st]⟩
    exact Av.of_adj hadj ⟨h.1, h.2.1⟩ ⟨h.2.2.1, h.2.2.2⟩
  | succ n ih =>
    have h1 := ih (fun r hr => hc r (by omega)) (fun r hr1 hr2 => hb r hr1 (by omega))
    have h2 := hb (n + 1) (by omega) (Nat.le_refl _)
    have h := hc (n + 1) (Nat.le_refl _)
    have hadj : (necklace R s t k).Adj (s, m + ((n + 1 : ℕ) : ZMod k))
        (t, m + ((n + 1 + 1 : ℕ) : ZMod k)) :=
      adj_necklace.2 ⟨hst, by
        change m + ((n + 1 + 1 : ℕ) : ZMod k) = m + ((n + 1 : ℕ) : ZMod k) + twist s t k s t
        rw [twist_st]
        push_cast
        abel⟩
    exact Av.trans h1 (Av.trans h2 (Av.of_adj hadj ⟨h.1, h.2.1⟩ ⟨h.2.2.1, h.2.2.2⟩))

/-- The ring through all sheets from `(s, m)` to `(t, m)`, when the other sheets are free. -/
theorem ring_avoid {R : SimpleGraph W} [Fintype W] [DecidableRel R.Adj] {s t : W} {k : ℕ}
    {a b : W × ZMod k} {m : ZMod k} (hst : R.Adj s t) (h3 : R.IsEdgeConnected 3) (hk : 3 ≤ k)
    (hs : (s, m) ≠ a ∧ (s, m) ≠ b) (ht : (t, m) ≠ a ∧ (t, m) ≠ b)
    (hfree : ∀ r : ℕ, 0 < r → r < k → ∀ z : W,
      (z, m + (r : ZMod k)) ≠ a ∧ (z, m + (r : ZMod k)) ≠ b) :
    Av (necklace R s t k) a b (s, m) (t, m) := by
  have hlt : ({s(s, t)} : Set (Sym2 W)).encard < 3 := by
    rw [Set.encard_singleton]
    norm_num
  have hbr : ∀ r : ℕ, 1 ≤ r → r ≤ k - 1 →
      Av (necklace R s t k) a b (t, m + (r : ZMod k)) (s, m + (r : ZMod k)) := by
    intro r hr1 hr2
    obtain ⟨p⟩ := h3 t s hlt
    exact Av.of_sheet p (fun z _ => hfree r (by omega) (by omega) z)
  have hc : ∀ r : ℕ, r ≤ k - 1 →
      (s, m + (r : ZMod k)) ≠ a ∧ (s, m + (r : ZMod k)) ≠ b ∧
      (t, m + ((r + 1 : ℕ) : ZMod k)) ≠ a ∧ (t, m + ((r + 1 : ℕ) : ZMod k)) ≠ b := by
    intro r hr
    have hsr : (s, m + (r : ZMod k)) ≠ a ∧ (s, m + (r : ZMod k)) ≠ b := by
      rcases Nat.eq_zero_or_pos r with h0 | hpos
      · subst h0
        simpa using hs
      · exact hfree r hpos (by omega) s
    have htr : (t, m + ((r + 1 : ℕ) : ZMod k)) ≠ a ∧ (t, m + ((r + 1 : ℕ) : ZMod k)) ≠ b := by
      rcases Nat.lt_or_ge (r + 1) k with hlt' | hge
      · exact hfree (r + 1) (by omega) hlt' t
      · have hrk : r + 1 = k := by omega
        rw [hrk, ZMod.natCast_self, add_zero]
        exact ht
    exact ⟨hsr.1, hsr.2, htr.1, htr.2⟩
  have hfin := chain_connect hst m (k - 1) hc hbr
  have hk1 : k - 1 + 1 = k := by omega
  rw [hk1, ZMod.natCast_self, add_zero] at hfin
  exact hfin

/-- Two free poles of one sheet are joined in `N` minus the removed points `a`, `b`. -/
theorem bridge {R : SimpleGraph W} [Fintype W] [DecidableRel R.Adj] {s t : W} {k : ℕ}
    {a b : W × ZMod k} {m : ZMod k} (hreg : R.IsRegularOfDegree 3) (h3 : R.IsEdgeConnected 3)
    (hst : R.Adj s t) (hk : 3 ≤ k) (hs : (s, m) ≠ a ∧ (s, m) ≠ b)
    (ht : (t, m) ≠ a ∧ (t, m) ≠ b) :
    Av (necklace R s t k) a b (s, m) (t, m) := by
  by_cases ha : a.2 = m
  · by_cases hb : b.2 = m
    · by_cases hab : a.1 = b.1
      · refine sheet_single hreg h3 (α := a.1) (Or.inl (pair_eq a ha)) ?_ hs ht
        intro v hv
        rcases hv with h | h
        · exact congrArg Prod.fst h
        · exact (congrArg Prod.fst h).trans hab.symm
      · refine ring_avoid hst h3 hk hs ht ?_
        intro r hr0 hrk z
        exact ⟨shift_ne ha hr0 hrk z, shift_ne hb hr0 hrk z⟩
    · refine sheet_single hreg h3 (α := a.1) (Or.inl (pair_eq a ha)) ?_ hs ht
      intro v hv
      rcases hv with h | h
      · exact congrArg Prod.fst h
      · exact absurd (congrArg Prod.snd h).symm hb
  · by_cases hb : b.2 = m
    · refine sheet_single hreg h3 (α := b.1) (Or.inr (pair_eq b hb)) ?_ hs ht
      intro v hv
      rcases hv with h | h
      · exact absurd (congrArg Prod.snd h).symm ha
      · exact congrArg Prod.fst h
    · exact sheet_free h3 ha hb s t

/-- Case I: neither removed point is a pole. Any two vertices outside `{a, b}` are joined. -/
theorem caseI {R : SimpleGraph W} [Fintype W] [DecidableRel R.Adj] {s t : W} {k : ℕ}
    {a b : W × ZMod k} (hreg : R.IsRegularOfDegree 3) (h3 : R.IsEdgeConnected 3)
    (hst : R.Adj s t) (hk : 3 ≤ k) (ha : a.1 ≠ s ∧ a.1 ≠ t) (hb : b.1 ≠ s ∧ b.1 ≠ t)
    {x x' : W} {m m' : ZMod k} (hx : (x, m) ≠ a ∧ (x, m) ≠ b)
    (hx' : (x', m') ≠ a ∧ (x', m') ≠ b) :
    Av (necklace R s t k) a b (x, m) (x', m') := by
  have : NeZero k := ⟨by omega⟩
  have hsfree : ∀ j : ZMod k, (s, j) ≠ a ∧ (s, j) ≠ b := fun j =>
    ⟨fun e => ha.1 (congrArg Prod.fst e).symm, fun e => hb.1 (congrArg Prod.fst e).symm⟩
  have htfree : ∀ j : ZMod k, (t, j) ≠ a ∧ (t, j) ≠ b := fun j =>
    ⟨fun e => ha.2 (congrArg Prod.fst e).symm, fun e => hb.2 (congrArg Prod.fst e).symm⟩
  -- the sweep from `(s, 0)` around the ring of sheets
  have hsweep : ∀ n : ℕ, Av (necklace R s t k) a b (s, 0) (s, (n : ZMod k)) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero]
      exact Av.refl (hsfree 0)
    | succ n ih =>
      rw [Nat.cast_succ]
      have hadj : (necklace R s t k).Adj (s, (n : ZMod k)) (t, (n : ZMod k) + 1) :=
        adj_necklace.2 ⟨hst, by simp [twist_st]⟩
      exact Av.trans ih (Av.trans (Av.of_adj hadj (hsfree _) (htfree _))
        (bridge (m := (n : ZMod k) + 1) hreg h3 hst hk (hsfree _) (htfree _)).symm)
  -- every vertex outside `{a, b}` reaches `(s, 0)`
  have hall : ∀ (y : W) (j : ZMod k), (y, j) ≠ a → (y, j) ≠ b →
      Av (necklace R s t k) a b (y, j) (s, 0) := by
    intro y j h1 h2
    have hs0 : Av (necklace R s t k) a b (s, j) (s, 0) := by
      have h := hsweep j.val
      rw [ZMod.natCast_zmod_val] at h
      exact h.symm
    rcases attach_free hreg h3 (hsfree j) y ⟨h1, h2⟩ with h | h
    · exact Av.trans h hs0
    · exact Av.trans (Av.trans h (bridge hreg h3 hst hk (hsfree j) (htfree j)).symm) hs0
  exact Av.trans (hall x m hx.1 hx.2) (hall x' m' hx'.1 hx'.2).symm

/-- Case II: the removed point `b = (s, l)` is a pole; `a` is not a pole of the other sheets and
is not `(t, l)`. Any two vertices outside `{a, b}` are joined. -/
theorem caseIIs {R : SimpleGraph W} [Fintype W] [DecidableRel R.Adj] {s t : W} {k : ℕ}
    {a b : W × ZMod k} (hreg : R.IsRegularOfDegree 3) (h3 : R.IsEdgeConnected 3)
    (hst : R.Adj s t) (hk : 3 ≤ k) {l : ZMod k} (hb : b = (s, l))
    (ha : ∀ j : ZMod k, j ≠ l → a ≠ (s, j) ∧ a ≠ (t, j)) (ha' : a ≠ (t, l))
    {x x' : W} {m m' : ZMod k} (hx : (x, m) ≠ a ∧ (x, m) ≠ b)
    (hx' : (x', m') ≠ a ∧ (x', m') ≠ b) :
    Av (necklace R s t k) a b (x, m) (x', m') := by
  have : NeZero k := ⟨by omega⟩
  have hst_ne : s ≠ t := hst.ne
  have hsj : ∀ j : ZMod k, j ≠ l → (s, j) ≠ a ∧ (s, j) ≠ b := fun j hj =>
    ⟨fun e => (ha j hj).1 e.symm, fun e => hj (congrArg Prod.snd (e.trans hb))⟩
  have htj : ∀ j : ZMod k, j ≠ l → (t, j) ≠ a ∧ (t, j) ≠ b := fun j hj =>
    ⟨fun e => (ha j hj).2 e.symm, fun e => hst_ne (congrArg Prod.fst (e.trans hb)).symm⟩
  have htl : (t, l) ≠ a ∧ (t, l) ≠ b :=
    ⟨fun e => ha' e.symm, fun e => hst_ne (congrArg Prod.fst (e.trans hb)).symm⟩
  have htall : ∀ j : ZMod k, (t, j) ≠ a ∧ (t, j) ≠ b := fun j => by
    by_cases hj : j = l
    · rw [hj]
      exact htl
    · exact htj j hj
  have hbr : ∀ j : ZMod k, j ≠ l → Av (necklace R s t k) a b (s, j) (t, j) :=
    fun j hj => bridge hreg h3 hst hk (hsj j hj) (htall j)
  -- the chain of `t`-poles from `(t, l + 1)` forward, around the ring
  have hchain : ∀ n : ℕ, n < k →
      Av (necklace R s t k) a b (t, l + 1) (t, l + 1 + (n : ZMod k)) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.cast_zero, add_zero]
      exact Av.refl (htall (l + 1))
    | succ n ih =>
      intro hn
      have hm : l + 1 + (n : ZMod k) ≠ l := by
        intro e
        have hz : ((n + 1 : ℕ) : ZMod k) = 0 := by
          push_cast
          calc (n : ZMod k) + 1 = (l + 1 + (n : ZMod k)) - l := by abel
            _ = l - l := by rw [e]
            _ = 0 := sub_self l
        exact natCast_ne_zero_of_lt (r := n + 1) (by omega) hn hz
      have hstep : Av (necklace R s t k) a b (t, l + 1 + (n : ZMod k))
          (t, l + 1 + (n : ZMod k) + 1) :=
        Av.trans (Av.symm (hbr _ hm))
          (Av.of_adj (adj_necklace.2 ⟨hst, by simp [twist_st]⟩) (hsj _ hm) (htall _))
      have he : l + 1 + ((n + 1 : ℕ) : ZMod k) = l + 1 + (n : ZMod k) + 1 := by
        push_cast
        abel
      rw [he]
      exact Av.trans (ih (by omega)) hstep
  -- every sheet's `t`-pole is joined to `(t, l + 1)`
  have hall_t : ∀ j : ZMod k, Av (necklace R s t k) a b (t, l + 1) (t, j) := by
    intro j
    have hn : (j - (l + 1)).val < k := ZMod.val_lt _
    have h := hchain (j - (l + 1)).val hn
    have e : l + 1 + (((j - (l + 1)).val : ℕ) : ZMod k) = j := by
      rw [ZMod.natCast_zmod_val]
      abel
    rw [e] at h
    exact h
  -- every vertex outside `{a, b}` reaches `(t, l + 1)`
  have hall : ∀ (y : W) (j : ZMod k), (y, j) ≠ a → (y, j) ≠ b →
      Av (necklace R s t k) a b (y, j) (t, l + 1) := by
    intro y j h1 h2
    by_cases hj : j = l
    · have hsj' : (s, j) = b := by rw [hj, hb]
      have h := attach_pole hreg h3 (s := s) (t := t) (c := s) (q := t) (Or.inl rfl)
        (Or.inr hsj') (htall j) ⟨h1, h2⟩
      exact Av.trans h (Av.symm (hall_t j))
    · rcases attach_free hreg h3 (hsj j hj) y ⟨h1, h2⟩ with h | h
      · exact Av.trans (Av.trans h (hbr j hj)) (Av.symm (hall_t j))
      · exact Av.trans h (Av.symm (hall_t j))
  exact Av.trans (hall x m hx.1 hx.2) (hall x' m' hx'.1 hx'.2).symm

omit [DecidableEq W] in
/-- The reflection `(x, i) ↦ (x, -i)`, which turns the necklace `R s t k` into `R t s k`. -/
def negSheet {k : ℕ} (p : W × ZMod k) : W × ZMod k := (p.1, -p.2)

omit [DecidableEq W] in
theorem negSheet_negSheet {k : ℕ} (p : W × ZMod k) : negSheet (negSheet p) = p := by
  simp [negSheet]

omit [DecidableEq W] in
theorem negSheet_inj {k : ℕ} {p q : W × ZMod k} (h : negSheet p = negSheet q) : p = q := by
  calc p = negSheet (negSheet p) := (negSheet_negSheet p).symm
    _ = negSheet (negSheet q) := by rw [h]
    _ = q := negSheet_negSheet q

omit [DecidableEq W] in
theorem negSheet_ne {k : ℕ} {p q : W × ZMod k} (h : p ≠ q) : negSheet p ≠ negSheet q :=
  fun e => h (negSheet_inj e)

theorem twist_swap {s t : W} {k : ℕ} (hne : s ≠ t) (x y : W) :
    twist t s k x y = -twist s t k x y := by
  by_cases h1 : x = s ∧ y = t
  · obtain ⟨rfl, rfl⟩ := h1
    simp [twist, hne]
  · by_cases h2 : x = t ∧ y = s
    · obtain ⟨rfl, rfl⟩ := h2
      simp [twist, hne]
    · simp [twist, h1, h2]

/-- The reflection maps the edges of `necklace R s t k` to the edges of `necklace R t s k`. -/
theorem negSheet_adj {R : SimpleGraph W} {s t : W} {k : ℕ} (hne : s ≠ t) {p q : W × ZMod k}
    (h : (necklace R s t k).Adj p q) : (necklace R t s k).Adj (negSheet p) (negSheet q) := by
  obtain ⟨hR, hq⟩ := adj_necklace.1 h
  refine adj_necklace.2 ⟨hR, ?_⟩
  change -q.2 = -p.2 + twist t s k p.1 q.1
  rw [twist_swap hne, hq]
  abel

/-- A walk of `necklace R t s k` is reflected to a walk of `necklace R s t k`. -/
theorem transport_walk {R : SimpleGraph W} {s t : W} {k : ℕ} (hne : s ≠ t) {p0 q0 : W × ZMod k}
    (w : (necklace R t s k).Walk p0 q0) :
    ∃ w' : (necklace R s t k).Walk (negSheet p0) (negSheet q0),
      ∀ z ∈ w'.support, ∃ u ∈ w.support, z = negSheet u := by
  induction w with
  | @nil u =>
    refine ⟨Walk.nil, fun z hz => ?_⟩
    rw [Walk.support_nil, List.mem_singleton] at hz
    exact ⟨u, Walk.start_mem_support _, hz⟩
  | @cons u v e h w0 ih =>
    obtain ⟨w0', hw0'⟩ := ih
    refine ⟨Walk.cons (negSheet_adj hne.symm h) w0', fun z hz => ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with hz | hz
    · exact ⟨u, Walk.start_mem_support _, hz⟩
    · obtain ⟨u', hu', hz'⟩ := hw0' z hz
      exact ⟨u', by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hu', hz'⟩

/-- Avoidance transports along the reflection. -/
theorem transport_av {R : SimpleGraph W} {s t : W} {k : ℕ} (hne : s ≠ t) {a b y z : W × ZMod k}
    (h : Av (necklace R t s k) (negSheet a) (negSheet b) (negSheet y) (negSheet z)) :
    Av (necklace R s t k) a b y z := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := transport_walk hne w
  refine ⟨w'.copy (negSheet_negSheet y) (negSheet_negSheet z), fun v hv => ?_⟩
  rw [Walk.support_copy] at hv
  obtain ⟨u, hu, rfl⟩ := hw' v hv
  have h1 := hw u hu
  exact ⟨fun e => h1.1 (negSheet_inj (e.trans (negSheet_negSheet a).symm)),
    fun e => h1.2 (negSheet_inj (e.trans (negSheet_negSheet b).symm))⟩

/-- Case II for the pole `(t, l)`: the mirror image of `caseIIs`. -/
theorem caseIIt {R : SimpleGraph W} [Fintype W] [DecidableRel R.Adj] {s t : W} {k : ℕ}
    {a b : W × ZMod k} (hreg : R.IsRegularOfDegree 3) (h3 : R.IsEdgeConnected 3)
    (hst : R.Adj s t) (hk : 3 ≤ k) {l : ZMod k} (hb : b = (t, l))
    (ha : ∀ j : ZMod k, j ≠ l → a ≠ (s, j) ∧ a ≠ (t, j)) (ha' : a ≠ (s, l))
    {x x' : W} {m m' : ZMod k} (hx : (x, m) ≠ a ∧ (x, m) ≠ b)
    (hx' : (x', m') ≠ a ∧ (x', m') ≠ b) :
    Av (necklace R s t k) a b (x, m) (x', m') := by
  have hst' : R.Adj t s := hst.symm
  have hb' : negSheet b = (t, -l) := by
    rw [hb]
    rfl
  have hneg : ∀ (x : W) (j : ZMod k) (p : W × ZMod k), p ≠ (x, -j) → negSheet p ≠ (x, j) := by
    intro x j p hp e
    apply hp
    apply negSheet_inj
    rw [e]
    simp [negSheet]
  have ha2 : ∀ j : ZMod k, j ≠ -l → negSheet a ≠ (t, j) ∧ negSheet a ≠ (s, j) := by
    intro j hj
    have hj' : -j ≠ l := by
      intro h
      apply hj
      rw [← h, neg_neg]
    exact ⟨hneg t j a (ha (-j) hj').2, hneg s j a (ha (-j) hj').1⟩
  have ha2' : negSheet a ≠ (s, -l) := by
    apply hneg s (-l) a
    rw [neg_neg]
    exact ha'
  have hx1 : (x, -m) ≠ negSheet a ∧ (x, -m) ≠ negSheet b :=
    ⟨negSheet_ne hx.1, negSheet_ne hx.2⟩
  have hx1' : (x', -m') ≠ negSheet a ∧ (x', -m') ≠ negSheet b :=
    ⟨negSheet_ne hx'.1, negSheet_ne hx'.2⟩
  have key := caseIIs (s := t) (t := s) hreg h3 hst' hk hb' ha2 ha2' hx1 hx1'
  exact transport_av (y := (x, m)) (z := (x', m')) hst.ne key

/-- Two vertices of one sheet are joined in `N` minus the removed points `a`, `b`. -/
theorem same_sheet_av {R : SimpleGraph W} [Fintype W] [DecidableRel R.Adj] {s t : W} {k : ℕ}
    (hst : R.Adj s t) (hreg : R.IsRegularOfDegree 3) (h3 : R.IsEdgeConnected 3) (hk : 3 ≤ k)
    {a b : W × ZMod k} {x x' : W} {m : ZMod k} (hx : (x, m) ≠ a ∧ (x, m) ≠ b)
    (hx' : (x', m) ≠ a ∧ (x', m) ≠ b) : Av (necklace R s t k) a b (x, m) (x', m) := by
  by_cases hsF : (s, m) = a ∨ (s, m) = b
  · by_cases htF : (t, m) = a ∨ (t, m) = b
    · have hcov : ∀ v : W, (v, m) = a ∨ (v, m) = b → v = s ∨ v = t := by
        rcases hsF with hs1 | hs1 <;> rcases htF with ht1 | ht1
        · exact absurd (congrArg Prod.fst (hs1.trans ht1.symm)) hst.ne
        · intro v hv
          rcases hv with h | h
          · exact Or.inl (congrArg Prod.fst (h.trans hs1.symm))
          · exact Or.inr (congrArg Prod.fst (h.trans ht1.symm))
        · intro v hv
          rcases hv with h | h
          · exact Or.inr (congrArg Prod.fst (h.trans ht1.symm))
          · exact Or.inl (congrArg Prod.fst (h.trans hs1.symm))
        · exact absurd (congrArg Prod.fst (hs1.trans ht1.symm)) hst.ne
      exact sheet_pole hreg h3 (α := s) (β := t) (Or.inl (Or.inl rfl)) hsF htF hcov hx hx'
    · have hht : (t, m) ≠ a ∧ (t, m) ≠ b :=
        ⟨fun e => htF (Or.inl e), fun e => htF (Or.inr e)⟩
      exact Av.trans
        (attach_pole hreg h3 (s := s) (t := t) (c := s) (q := t) (Or.inl rfl) hsF hht hx)
        (Av.symm (attach_pole hreg h3 (s := s) (t := t) (c := s) (q := t) (Or.inl rfl) hsF hht
          hx'))
  · by_cases htF : (t, m) = a ∨ (t, m) = b
    · have hhs : (s, m) ≠ a ∧ (s, m) ≠ b :=
        ⟨fun e => hsF (Or.inl e), fun e => hsF (Or.inr e)⟩
      exact Av.trans
        (attach_pole hreg h3 (s := s) (t := t) (c := t) (q := s) (Or.inr rfl) htF hhs hx)
        (Av.symm (attach_pole hreg h3 (s := s) (t := t) (c := t) (q := s) (Or.inr rfl) htF hhs
          hx'))
    · have hss : (s, m) ≠ a ∧ (s, m) ≠ b :=
        ⟨fun e => hsF (Or.inl e), fun e => hsF (Or.inr e)⟩
      have hht : (t, m) ≠ a ∧ (t, m) ≠ b :=
        ⟨fun e => htF (Or.inl e), fun e => htF (Or.inr e)⟩
      have hall : ∀ y : W, (y, m) ≠ a → (y, m) ≠ b →
          Av (necklace R s t k) a b (y, m) (s, m) := by
        intro y h1 h2
        rcases attach_free hreg h3 hss y ⟨h1, h2⟩ with h | h
        · exact h
        · exact Av.trans h (bridge hreg h3 hst hk hss hht).symm
      exact Av.trans (hall x hx.1 hx.2) (Av.symm (hall x' hx'.1 hx'.2))

/-- **T2.** If `y` and `y'` lie in one sheet, they are joined by a walk avoiding `a` and `b`. -/
theorem factS_necklace {R : SimpleGraph W} [Fintype W] [DecidableRel R.Adj] {s t : W} {k : ℕ}
    (hst : R.Adj s t) (hreg : R.IsRegularOfDegree 3) (h3 : R.IsEdgeConnected 3) (hk : 3 ≤ k)
    (a b y y' : W × ZMod k) (hsheet : y.2 = y'.2) (hya : y ≠ a) (hyb : y ≠ b)
    (hy'a : y' ≠ a) (hy'b : y' ≠ b) :
    ∃ p : (necklace R s t k).Walk y y', ∀ z ∈ p.support, z ≠ a ∧ z ≠ b := by
  obtain ⟨x, m⟩ := y
  obtain ⟨x', m'⟩ := y'
  have hm : m = m' := hsheet
  subst hm
  exact same_sheet_av hst hreg h3 hk ⟨hya, hyb⟩ ⟨hy'a, hy'b⟩

/-- **T3.** Removing one vertex `a` leaves the necklace connected. -/
theorem noCut_necklace {R : SimpleGraph W} [Fintype W] [DecidableRel R.Adj] {s t : W} {k : ℕ}
    (hst : R.Adj s t) (hreg : R.IsRegularOfDegree 3) (h3 : R.IsEdgeConnected 3) (hk : 3 ≤ k)
    (a y y' : W × ZMod k) (hya : y ≠ a) (hy'a : y' ≠ a) :
    ∃ p : (necklace R s t k).Walk y y', ∀ z ∈ p.support, z ≠ a := by
  obtain ⟨α, j⟩ := a
  obtain ⟨x, m⟩ := y
  obtain ⟨x', m'⟩ := y'
  have hav : Av (necklace R s t k) (α, j) (α, j) (x, m) (x', m') := by
    by_cases hαs : α = s
    · exact caseIIs hreg h3 hst hk (a := (α, j)) (b := (α, j)) (l := j) (by rw [hαs])
        (fun j' hj' => ⟨fun e => hj' (congrArg Prod.snd e).symm,
          fun e => hst.ne (hαs.symm.trans (congrArg Prod.fst e))⟩)
        (fun e => hst.ne (hαs.symm.trans (congrArg Prod.fst e))) ⟨hya, hya⟩ ⟨hy'a, hy'a⟩
    · by_cases hαt : α = t
      · exact caseIIt hreg h3 hst hk (a := (α, j)) (b := (α, j)) (l := j) (by rw [hαt])
          (fun j' hj' => ⟨fun e => hst.ne ((congrArg Prod.fst e).symm.trans hαt),
            fun e => hj' (congrArg Prod.snd e).symm⟩)
          (fun e => hst.ne ((congrArg Prod.fst e).symm.trans hαt)) ⟨hya, hya⟩ ⟨hy'a, hy'a⟩
      · exact caseI hreg h3 hst hk ⟨hαs, hαt⟩ ⟨hαs, hαt⟩ ⟨hya, hya⟩ ⟨hy'a, hy'a⟩
  obtain ⟨p, hp⟩ := hav
  exact ⟨p, fun z hz => (hp z hz).1⟩

/-- If the first coordinate of `a` is not a pole, then `a` and any `b` leave every two vertices
outside `{a, b}` joined. -/
theorem av_of_nonpole {R : SimpleGraph W} [Fintype W] [DecidableRel R.Adj] {s t : W} {k : ℕ}
    (hst : R.Adj s t) (hreg : R.IsRegularOfDegree 3) (h3 : R.IsEdgeConnected 3) (hk : 3 ≤ k)
    {a b : W × ZMod k} (ha : a.1 ≠ s ∧ a.1 ≠ t) {y y' : W × ZMod k} (hy : y ≠ a ∧ y ≠ b)
    (hy' : y' ≠ a ∧ y' ≠ b) : Av (necklace R s t k) a b y y' := by
  obtain ⟨x, m⟩ := y
  obtain ⟨x', m'⟩ := y'
  by_cases hbs : b.1 = s
  · exact caseIIs hreg h3 hst hk (l := b.2) (Prod.ext hbs rfl)
      (fun j _ => ⟨fun e => ha.1 (congrArg Prod.fst e), fun e => ha.2 (congrArg Prod.fst e)⟩)
      (fun e => ha.2 (congrArg Prod.fst e)) hy hy'
  · by_cases hbt : b.1 = t
    · exact caseIIt hreg h3 hst hk (l := b.2) (Prod.ext hbt rfl)
        (fun j _ => ⟨fun e => ha.1 (congrArg Prod.fst e), fun e => ha.2 (congrArg Prod.fst e)⟩)
        (fun e => ha.1 (congrArg Prod.fst e)) hy hy'
    · exact caseI hreg h3 hst hk ha ⟨hbs, hbt⟩ hy hy'

/-- **T4.** If `y` and `y'` are not joined in `N` minus `{a, b}`, then `a` and `b` are poles. -/
theorem poles_of_not_reachable {R : SimpleGraph W} [Fintype W] [DecidableRel R.Adj] {s t : W}
    {k : ℕ} (hst : R.Adj s t) (hreg : R.IsRegularOfDegree 3) (h3 : R.IsEdgeConnected 3)
    (hk : 3 ≤ k) (a b y y' : W × ZMod k) (hya : y ≠ a) (hyb : y ≠ b) (hy'a : y' ≠ a)
    (hy'b : y' ≠ b)
    (hnot : ¬ ∃ p : (necklace R s t k).Walk y y', ∀ z ∈ p.support, z ≠ a ∧ z ≠ b) :
    (a.1 = s ∨ a.1 = t) ∧ (b.1 = s ∨ b.1 = t) := by
  by_cases ha : a.1 ≠ s ∧ a.1 ≠ t
  · exact absurd (av_of_nonpole hst hreg h3 hk ha ⟨hya, hyb⟩ ⟨hy'a, hy'b⟩) hnot
  · by_cases hb : b.1 ≠ s ∧ b.1 ≠ t
    · exact absurd (Av.comm (av_of_nonpole hst hreg h3 hk hb ⟨hyb, hya⟩ ⟨hy'b, hy'a⟩)) hnot
    · have ha' : a.1 = s ∨ a.1 = t := by
        by_contra h
        exact ha ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩
      have hb' : b.1 = s ∨ b.1 = t := by
        by_contra h
        exact hb ⟨fun e => h (Or.inl e), fun e => h (Or.inr e)⟩
      exact ⟨ha', hb'⟩

/-- **T1.** The necklace is connected. -/
theorem connected_necklace {R : SimpleGraph W} [Fintype W] [DecidableRel R.Adj] {s t : W}
    {k : ℕ} (hst : R.Adj s t) (_hreg : R.IsRegularOfDegree 3) (h3 : R.IsEdgeConnected 3)
    (hk : 3 ≤ k) : (necklace R s t k).Connected := by
  have : NeZero k := ⟨by omega⟩
  have hlt : ({s(s, t)} : Set (Sym2 W)).encard < 3 := by
    rw [Set.encard_singleton]
    norm_num
  -- every vertex of sheet `m` is reachable from the pole `(s, m)`
  have hsheet : ∀ (x : W) (m : ZMod k), (necklace R s t k).Reachable (s, m) (x, m) :=
    fun x m => (h3 s x hlt).map (sheetHom R s t k m)
  -- the poles `(s, n)` are reached from `(s, 0)` around the ring
  have hsweep : ∀ n : ℕ, (necklace R s t k).Reachable (s, 0) (s, (n : ZMod k)) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero]
    | succ n ih =>
      rw [Nat.cast_succ]
      have hadj : (necklace R s t k).Adj (s, (n : ZMod k)) (t, (n : ZMod k) + 1) :=
        adj_necklace.2 ⟨hst, by simp [twist_st]⟩
      have h2 : (necklace R s t k).Reachable (t, (n : ZMod k) + 1) (s, (n : ZMod k) + 1) :=
        (h3 t s hlt).map (sheetHom R s t k ((n : ZMod k) + 1))
      exact ih.trans (hadj.reachable.trans h2)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨(s, 0), fun v => ?_⟩
  obtain ⟨x, m⟩ := v
  have h1 := hsweep m.val
  rw [ZMod.natCast_zmod_val] at h1
  exact h1.trans (hsheet x m)

end Erdos64.Planar.Necklace
