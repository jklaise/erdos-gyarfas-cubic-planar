/-
Erdős Problem 64 for cubic planar graphs. Track D: the graph `R = G[A] + st`.
-/
module

public import Erdos64.Planar.Decomp.Minimal

/-!
# The graph `R = G[A] + st`

Let `M` be a minimum split (`Erdos64.Planar.Decomp.MinSplit`) with cut darts `d₁`, `d₂`. The graph
`MinSplit.rGraph M` lives on the subtype of `A`: it is `G[A]` with one new edge `st`, where
`s = d₁.fst` and `t = d₂.fst`.

Its darts correspond to the darts of `G` whose tail lies in `A`: the new dart `s → t` corresponds to
the cut dart `d₁`, and `t → s` to `d₂`. This is the equivalence `MinSplit.dartEquiv`. It gives:

* `MinSplit.rGraph_degree`: `rGraph M` is cubic;
* `MinSplit.rGraph_isEdgeConnected`: `rGraph M` is `3`-edge-connected;
* `MinSplit.card_rDart`: `rGraph M` has `3 * #A` darts.
-/

@[expose] public section

namespace Erdos64.Planar.Decomp

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A graph is `3`-edge-connected as soon as every nonempty proper set of vertices has three darts
leaving it. -/
theorem isEdgeConnected_three_of_outD {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (h : ∀ Y : Finset W, Y.Nonempty → Yᶜ.Nonempty → 3 ≤ (outD H Y).card) :
    H.IsEdgeConnected 3 := by
  classical
  intro u v s hs
  by_contra hr
  let X : Finset W := univ.filter fun x => (H.deleteEdges s).Reachable u x
  have huX : u ∈ X := by simp [X]
  have hvX : v ∉ X := by simp [X, hr]
  have hmaps : ∀ d ∈ outD H X, d.edge ∈ s := by
    intro d hd
    rw [mem_outD] at hd
    by_contra hds
    have hreach : (H.deleteEdges s).Reachable u d.fst := by simpa [X] using hd.1
    have hadj : (H.deleteEdges s).Adj d.fst d.snd := by
      rw [deleteEdges_adj]
      exact ⟨d.adj, hds⟩
    have hr' : (H.deleteEdges s).Reachable u d.snd := hreach.trans hadj.reachable
    exact hd.2 (by simpa [X] using hr')
  have hinj : Set.InjOn Dart.edge (outD H X : Set H.Dart) := by
    intro d hd e he hde
    have hd' := mem_outD.1 (Finset.mem_coe.1 hd)
    have he' := mem_outD.1 (Finset.mem_coe.1 he)
    rcases (dart_edge_eq_iff d e).1 hde with h' | h'
    · exact h'
    · exfalso
      apply he'.2
      rw [h'] at hd'
      exact hd'.1
  have hS : (Dart.edge '' (outD H X : Set H.Dart)).encard = ((outD H X).card : ℕ∞) := by
    rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard]
  have hsub : Dart.edge '' (outD H X : Set H.Dart) ⊆ s := by
    rintro _ ⟨d, hd, rfl⟩
    exact hmaps d (Finset.mem_coe.1 hd)
  have hle : ((outD H X).card : ℕ∞) ≤ s.encard := by
    rw [← hS]
    exact Set.encard_le_encard hsub
  have hlt : ((outD H X).card : ℕ∞) < 3 := lt_of_le_of_lt hle hs
  have h2 : (outD H X).card < 3 := by exact_mod_cast hlt
  have h3 := h X ⟨u, huX⟩ ⟨v, Finset.mem_compl.2 hvX⟩
  omega

/-- The number of darts of `G` whose tail lies in `X`: three for each vertex of `X`. -/
theorem card_dart_fst_mem {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (X : Finset V) : (univ.filter fun δ : G.Dart => δ.fst ∈ X).card = 3 * X.card := by
  rw [Finset.card_eq_sum_card_fiberwise (s := univ.filter fun δ : G.Dart => δ.fst ∈ X)
    (f := fun δ : G.Dart => δ.fst) (t := X)
    (fun δ hδ => (Finset.mem_filter.1 hδ).2)]
  have hfib : ∀ b ∈ X, ((univ.filter fun δ : G.Dart => δ.fst ∈ X).filter
      (fun a => a.fst = b)).card = 3 := by
    intro b hb
    rw [← hreg b, ← dart_fst_fiber_card_eq_degree]
    congr 1
    ext δ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨by rw [h]; exact hb, h⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

namespace MinSplit

variable {G : SimpleGraph V} [DecidableRel G.Adj] (M : MinSplit G)

theorem mem_A_d₁fst : M.d₁.fst ∈ M.A := ((M.out_iff M.d₁).2 (Or.inl rfl)).1

theorem mem_A_d₂fst : M.d₂.fst ∈ M.A := ((M.out_iff M.d₂).2 (Or.inr rfl)).1

theorem not_mem_A_d₁snd : M.d₁.snd ∉ M.A := ((M.out_iff M.d₁).2 (Or.inl rfl)).2

theorem not_mem_A_d₂snd : M.d₂.snd ∉ M.A := ((M.out_iff M.d₂).2 (Or.inr rfl)).2

/-- The graph `R = G[A] + st` on the subtype of `A`. -/
def rGraph : SimpleGraph M.A where
  Adj x y := G.Adj x.1 y.1 ∨ (x.1 = M.d₁.fst ∧ y.1 = M.d₂.fst) ∨
    (x.1 = M.d₂.fst ∧ y.1 = M.d₁.fst)
  symm := ⟨fun x y h => by
    rcases h with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
    · exact Or.inr (Or.inl ⟨h.2, h.1⟩)⟩
  loopless := ⟨fun x h => by
    rcases h with h | h | h
    · exact G.irrefl h
    · exact M.fst_ne (h.1.symm.trans h.2)
    · exact M.fst_ne (h.2.symm.trans h.1)⟩

instance rGraph_decRel : DecidableRel (rGraph M).Adj := fun x y =>
  inferInstanceAs (Decidable (G.Adj x.1 y.1 ∨ (x.1 = M.d₁.fst ∧ y.1 = M.d₂.fst) ∨
    (x.1 = M.d₂.fst ∧ y.1 = M.d₁.fst)))

/-- The dart of `G` corresponding to a dart of `rGraph M`: the new dart `s → t` goes to `d₁` and
`t → s` goes to `d₂`. -/
def toG (d : (rGraph M).Dart) : G.Dart :=
  if h₁ : d.fst.1 = M.d₁.fst ∧ d.snd.1 = M.d₂.fst then M.d₁
  else if h₂ : d.fst.1 = M.d₂.fst ∧ d.snd.1 = M.d₁.fst then M.d₂
  else ⟨(d.fst.1, d.snd.1), by
    rcases (d.adj : G.Adj d.fst.1 d.snd.1 ∨ (d.fst.1 = M.d₁.fst ∧ d.snd.1 = M.d₂.fst) ∨
        (d.fst.1 = M.d₂.fst ∧ d.snd.1 = M.d₁.fst)) with h | h | h
    · exact h
    · exact absurd h h₁
    · exact absurd h h₂⟩

theorem toG_cond₁ (d : (rGraph M).Dart) (h : d.fst.1 = M.d₁.fst ∧ d.snd.1 = M.d₂.fst) :
    toG M d = M.d₁ := by
  unfold toG
  rw [dite_eq_left h]

theorem toG_cond₂ (d : (rGraph M).Dart) (h₁ : ¬ (d.fst.1 = M.d₁.fst ∧ d.snd.1 = M.d₂.fst))
    (h₂ : d.fst.1 = M.d₂.fst ∧ d.snd.1 = M.d₁.fst) : toG M d = M.d₂ := by
  unfold toG
  rw [dite_eq_right h₁, dite_eq_left h₂]

theorem toG_neither (d : (rGraph M).Dart) (h₁ : ¬ (d.fst.1 = M.d₁.fst ∧ d.snd.1 = M.d₂.fst))
    (h₂ : ¬ (d.fst.1 = M.d₂.fst ∧ d.snd.1 = M.d₁.fst)) :
    (toG M d).toProd = (d.fst.1, d.snd.1) := by
  unfold toG
  rw [dite_eq_right h₁, dite_eq_right h₂]

theorem toG_mem (d : (rGraph M).Dart) : (toG M d).fst ∈ M.A := by
  by_cases h₁ : d.fst.1 = M.d₁.fst ∧ d.snd.1 = M.d₂.fst
  · rw [toG_cond₁ M d h₁]
    exact M.mem_A_d₁fst
  by_cases h₂ : d.fst.1 = M.d₂.fst ∧ d.snd.1 = M.d₁.fst
  · rw [toG_cond₂ M d h₁ h₂]
    exact M.mem_A_d₂fst
  rw [show (toG M d).fst = d.fst.1 from congrArg Prod.fst (toG_neither M d h₁ h₂)]
  exact d.fst.2

theorem toG_fst (d : (rGraph M).Dart) : (toG M d).fst = d.fst.1 := by
  by_cases h₁ : d.fst.1 = M.d₁.fst ∧ d.snd.1 = M.d₂.fst
  · rw [toG_cond₁ M d h₁]
    exact h₁.1.symm
  by_cases h₂ : d.fst.1 = M.d₂.fst ∧ d.snd.1 = M.d₁.fst
  · rw [toG_cond₂ M d h₁ h₂]
    exact h₂.1.symm
  exact congrArg Prod.fst (toG_neither M d h₁ h₂)

/-- The darts of `rGraph M`, as darts of `G` with tail in `A`. -/
def toSub (d : (rGraph M).Dart) : {δ : G.Dart // δ.fst ∈ M.A} := ⟨toG M d, toG_mem M d⟩

/-- The inverse of `toSub`. -/
def ofSub (δ : {δ : G.Dart // δ.fst ∈ M.A}) : (rGraph M).Dart :=
  if h₁ : δ.1 = M.d₁ then
    ⟨(⟨M.d₁.fst, M.mem_A_d₁fst⟩, ⟨M.d₂.fst, M.mem_A_d₂fst⟩), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  else if h₂ : δ.1 = M.d₂ then
    ⟨(⟨M.d₂.fst, M.mem_A_d₂fst⟩, ⟨M.d₁.fst, M.mem_A_d₁fst⟩), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  else
    have hsnd : δ.1.snd ∈ M.A := by
      by_contra hc
      rcases (M.out_iff δ.1).1 ⟨δ.2, hc⟩ with h | h
      · exact h₁ h
      · exact h₂ h
    ⟨(⟨δ.1.fst, δ.2⟩, ⟨δ.1.snd, hsnd⟩), Or.inl δ.1.adj⟩

theorem ofSub_cond₁ (δ : {δ : G.Dart // δ.fst ∈ M.A}) (h : δ.1 = M.d₁) :
    (ofSub M δ).fst.1 = M.d₁.fst ∧ (ofSub M δ).snd.1 = M.d₂.fst := by
  unfold ofSub
  rw [dite_eq_left h]
  exact ⟨rfl, rfl⟩

theorem ofSub_cond₂ (δ : {δ : G.Dart // δ.fst ∈ M.A}) (h₁ : ¬ δ.1 = M.d₁) (h : δ.1 = M.d₂) :
    (ofSub M δ).fst.1 = M.d₂.fst ∧ (ofSub M δ).snd.1 = M.d₁.fst := by
  unfold ofSub
  rw [dite_eq_right h₁, dite_eq_left h]
  exact ⟨rfl, rfl⟩

theorem ofSub_neither (δ : {δ : G.Dart // δ.fst ∈ M.A}) (h₁ : ¬ δ.1 = M.d₁)
    (h₂ : ¬ δ.1 = M.d₂) : (ofSub M δ).fst.1 = δ.1.fst ∧ (ofSub M δ).snd.1 = δ.1.snd := by
  unfold ofSub
  rw [dite_eq_right h₁, dite_eq_right h₂]
  exact ⟨rfl, rfl⟩

theorem ofSub_fst (δ : {δ : G.Dart // δ.fst ∈ M.A}) : (ofSub M δ).fst.1 = δ.1.fst := by
  by_cases h₁ : δ.1 = M.d₁
  · rw [(ofSub_cond₁ M δ h₁).1, h₁]
  by_cases h₂ : δ.1 = M.d₂
  · rw [(ofSub_cond₂ M δ h₁ h₂).1, h₂]
  exact (ofSub_neither M δ h₁ h₂).1

theorem toG_snd_mem (d : (rGraph M).Dart) (h₁ : ¬ (d.fst.1 = M.d₁.fst ∧ d.snd.1 = M.d₂.fst))
    (h₂ : ¬ (d.fst.1 = M.d₂.fst ∧ d.snd.1 = M.d₁.fst)) : (toG M d).snd ∈ M.A := by
  rw [show (toG M d).snd = d.snd.1 from congrArg Prod.snd (toG_neither M d h₁ h₂)]
  exact d.snd.2

theorem toSub_ofSub (δ : {δ : G.Dart // δ.fst ∈ M.A}) : toSub M (ofSub M δ) = δ := by
  apply Subtype.ext
  change toG M (ofSub M δ) = δ.1
  by_cases h₁ : δ.1 = M.d₁
  · rw [toG_cond₁ M _ (ofSub_cond₁ M δ h₁), h₁]
  by_cases h₂ : δ.1 = M.d₂
  · have hc1 : ¬ ((ofSub M δ).fst.1 = M.d₁.fst ∧ (ofSub M δ).snd.1 = M.d₂.fst) := by
      rintro ⟨e1, -⟩
      exact M.fst_ne (e1.symm.trans (ofSub_cond₂ M δ h₁ h₂).1)
    rw [toG_cond₂ M _ hc1 (ofSub_cond₂ M δ h₁ h₂), h₂]
  have hr := ofSub_neither M δ h₁ h₂
  have c1 : ¬ ((ofSub M δ).fst.1 = M.d₁.fst ∧ (ofSub M δ).snd.1 = M.d₂.fst) := by
    rintro ⟨e1, e2⟩
    have hadj : G.Adj δ.1.fst δ.1.snd := δ.1.adj
    rw [hr.1] at e1
    rw [hr.2] at e2
    rw [e1, e2] at hadj
    exact M.not_adj hadj
  have c2 : ¬ ((ofSub M δ).fst.1 = M.d₂.fst ∧ (ofSub M δ).snd.1 = M.d₁.fst) := by
    rintro ⟨e1, e2⟩
    have hadj : G.Adj δ.1.fst δ.1.snd := δ.1.adj
    rw [hr.1] at e1
    rw [hr.2] at e2
    rw [e1, e2] at hadj
    exact M.not_adj hadj.symm
  apply Dart.ext
  apply Prod.ext
  · exact (toG_fst M _).trans hr.1
  · exact (congrArg Prod.snd (toG_neither M _ c1 c2)).trans hr.2

theorem ofSub_toSub (d : (rGraph M).Dart) : ofSub M (toSub M d) = d := by
  apply Dart.ext
  apply Prod.ext
  · apply Subtype.ext
    rw [ofSub_fst]
    exact toG_fst M d
  · apply Subtype.ext
    by_cases h₁ : d.fst.1 = M.d₁.fst ∧ d.snd.1 = M.d₂.fst
    · have hδ : (toSub M d).1 = M.d₁ := toG_cond₁ M d h₁
      rw [(ofSub_cond₁ M (toSub M d) hδ).2]
      exact h₁.2.symm
    · by_cases h₂ : d.fst.1 = M.d₂.fst ∧ d.snd.1 = M.d₁.fst
      · have hδ : (toSub M d).1 = M.d₂ := toG_cond₂ M d h₁ h₂
        have hn : ¬ (toSub M d).1 = M.d₁ := fun h =>
          M.fst_ne (congrArg (fun e : G.Dart => e.fst) (hδ.symm.trans h)).symm
        rw [(ofSub_cond₂ M (toSub M d) hn hδ).2]
        exact h₂.2.symm
      · have hsn : (toG M d).snd ∈ M.A := toG_snd_mem M d h₁ h₂
        have hn1 : ¬ (toSub M d).1 = M.d₁ := fun h => by
          have h' : (toG M d).snd ∈ M.A := hsn
          change (toG M d).snd ∈ M.A at h'
          rw [show toG M d = M.d₁ from h] at h'
          exact M.not_mem_A_d₁snd h'
        have hn2 : ¬ (toSub M d).1 = M.d₂ := fun h => by
          have h' : (toG M d).snd ∈ M.A := hsn
          rw [show toG M d = M.d₂ from h] at h'
          exact M.not_mem_A_d₂snd h'
        rw [(ofSub_neither M (toSub M d) hn1 hn2).2]
        exact congrArg Prod.snd (toG_neither M d h₁ h₂)

/-- The equivalence between the darts of `rGraph M` and the darts of `G` with tail in `A`. -/
def dartEquiv : (rGraph M).Dart ≃ {δ : G.Dart // δ.fst ∈ M.A} where
  toFun := toSub M
  invFun := ofSub M
  left_inv := ofSub_toSub M
  right_inv := toSub_ofSub M

/-- The darts of `rGraph M` with tail `x` correspond to the darts of `G` with tail `x`. -/
theorem fiber_card (x : M.A) :
    (univ.filter fun d : (rGraph M).Dart => d.fst = x).card =
      (univ.filter fun δ : G.Dart => δ.fst = x.1).card := by
  apply Finset.card_bij (fun d _ => toG M d)
  · intro d hd
    rw [Finset.mem_filter] at hd ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [toG_fst, hd.2]
  · intro a _ b _ h
    have hab : toSub M a = toSub M b := Subtype.ext h
    calc a = ofSub M (toSub M a) := (ofSub_toSub M a).symm
      _ = ofSub M (toSub M b) := by rw [hab]
      _ = b := ofSub_toSub M b
  · intro δ hδ
    rw [Finset.mem_filter] at hδ
    have hmem : δ.fst ∈ M.A := by
      rw [hδ.2]
      exact x.2
    refine ⟨ofSub M ⟨δ, hmem⟩, ?_, congrArg Subtype.val (toSub_ofSub M ⟨δ, hmem⟩)⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
    rw [ofSub_fst]
    exact hδ.2

/-- The graph `rGraph M` is cubic. -/
theorem rGraph_degree (hreg : G.IsRegularOfDegree 3) (x : M.A) : (rGraph M).degree x = 3 := by
  rw [← dart_fst_fiber_card_eq_degree, fiber_card M x, dart_fst_fiber_card_eq_degree, hreg x.1]

theorem rGraph_regular (hreg : G.IsRegularOfDegree 3) : (rGraph M).IsRegularOfDegree 3 :=
  fun x => rGraph_degree M hreg x

/-- The number of darts of `rGraph M`: three for each vertex of `A`. -/
theorem card_rDart (hreg : G.IsRegularOfDegree 3) :
    Fintype.card (rGraph M).Dart = 3 * M.A.card := by
  rw [Fintype.card_congr (M.dartEquiv), Fintype.card_subtype, card_dart_fst_mem hreg]

/-- In `rGraph M`, every nonempty proper set of vertices has at least three darts leaving it. -/
theorem three_le_outD (Y : Finset M.A) (hY : Y.Nonempty) (hYc : Yᶜ.Nonempty) :
    3 ≤ (outD (rGraph M) Y).card := by
  classical
  set Y₀ : Finset V := Y.image Subtype.val with hY₀
  have memY₀ : ∀ x : V, x ∈ Y₀ ↔ ∃ y : M.A, y ∈ Y ∧ y.1 = x := by
    intro x
    simp [Y₀]
  have memY : ∀ y : M.A, y ∈ Y ↔ y.1 ∈ Y₀ := by
    intro y
    rw [memY₀]
    constructor
    · intro hy
      exact ⟨y, hy, rfl⟩
    · rintro ⟨z, hz, hzy⟩
      have hzy' : z = y := Subtype.ext hzy
      rw [← hzy']
      exact hz
  have hY₀A : Y₀ ⊆ M.A := fun x hx => by
    obtain ⟨y, -, rfl⟩ := (memY₀ x).1 hx
    exact y.2
  obtain ⟨z, hz⟩ := hYc
  have hzY₀ : z.1 ∉ Y₀ := fun h => (Finset.mem_compl.1 hz) ((memY z).2 h)
  obtain ⟨y₀, hy₀⟩ := hY
  have hy₀Y₀ : y₀.1 ∈ Y₀ := (memY y₀).1 hy₀
  by_cases hboth : M.d₁.fst ∈ Y₀ ∧ M.d₂.fst ∈ Y₀
  · -- the set `X = A \ Y₀`; the dart `e` of `X` is sent to `e.symm` as a dart of `rGraph M`
    have hXA : M.A \ Y₀ ⊂ M.A := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun h => ?_⟩
      have hmem : M.d₁.fst ∈ M.A \ Y₀ := by
        rw [h]
        exact M.mem_A_d₁fst
      exact (Finset.mem_sdiff.1 hmem).2 hboth.1
    have hXne : (M.A \ Y₀).Nonempty := ⟨z.1, Finset.mem_sdiff.2 ⟨z.2, hzY₀⟩⟩
    have h3 := M.three_le _ hXA hXne
    let pick : G.Dart → G.Dart := fun e => if h : e.snd ∈ M.A then e.symm else M.d₁
    have pick_mem : ∀ e : G.Dart, (pick e).fst ∈ M.A := by
      intro e
      by_cases h : e.snd ∈ M.A
      · change (if h' : e.snd ∈ M.A then e.symm else M.d₁).fst ∈ M.A
        rw [dite_eq_left h]
        exact h
      · change (if h' : e.snd ∈ M.A then e.symm else M.d₁).fst ∈ M.A
        rw [dite_eq_right h]
        exact M.mem_A_d₁fst
    have pick_eq : ∀ e : G.Dart, e.snd ∈ M.A → pick e = e.symm := by
      intro e h
      change (if h' : e.snd ∈ M.A then e.symm else M.d₁) = e.symm
      rw [dite_eq_left h]
    have hsnd : ∀ e : G.Dart, e ∈ outD G (M.A \ Y₀) → e.snd ∈ M.A := by
      intro e he
      rw [mem_outD] at he
      by_contra hc
      rcases (M.out_iff e).1 ⟨(Finset.mem_sdiff.1 he.1).1, hc⟩ with h | h
      · exact (Finset.mem_sdiff.1 he.1).2 (h ▸ hboth.1)
      · exact (Finset.mem_sdiff.1 he.1).2 (h ▸ hboth.2)
    refine le_trans h3 (Finset.card_le_card_of_injOn
      (fun e : G.Dart => ofSub M ⟨pick e, pick_mem e⟩) ?_ ?_)
    · intro e he
      rw [Finset.mem_coe, mem_outD] at he
      have hfA : e.fst ∈ M.A := (Finset.mem_sdiff.1 he.1).1
      have hfX : e.fst ∉ Y₀ := (Finset.mem_sdiff.1 he.1).2
      have hsA : e.snd ∈ M.A := hsnd e (mem_outD.2 he)
      have hsY₀ : e.snd ∈ Y₀ := by
        by_contra hc
        exact he.2 (Finset.mem_sdiff.2 ⟨hsA, hc⟩)
      have hpick : pick e = e.symm := pick_eq e hsA
      refine Finset.mem_coe.2 (mem_outD.2 ⟨(memY _).2 ?_, fun h => ?_⟩)
      · rw [ofSub_fst]
        change (pick e).fst ∈ Y₀
        rw [hpick]
        exact hsY₀
      · have h' := (memY _).1 h
        have hn1 : ¬ pick e = M.d₁ := fun h1 => by
          have e1 := congrArg (fun x : G.Dart => x.snd) (hpick.symm.trans h1)
          exact M.not_mem_A_d₁snd (e1 ▸ hfA)
        have hn2 : ¬ pick e = M.d₂ := fun h2 => by
          have e2 := congrArg (fun x : G.Dart => x.snd) (hpick.symm.trans h2)
          exact M.not_mem_A_d₂snd (e2 ▸ hfA)
        have hval := (ofSub_neither M ⟨pick e, pick_mem e⟩ hn1 hn2).2
        change (ofSub M ⟨pick e, pick_mem e⟩).snd.1 ∈ Y₀ at h'
        rw [hval] at h'
        change (pick e).snd ∈ Y₀ at h'
        rw [hpick] at h'
        exact hfX h'
    · intro e he e' he' h
      have h2 := congrArg (toSub M) h
      rw [toSub_ofSub, toSub_ofSub] at h2
      have h3' : pick e = pick e' := congrArg Subtype.val h2
      rw [Finset.mem_coe, mem_outD] at he he'
      rw [pick_eq e (hsnd e (mem_outD.2 he)), pick_eq e' (hsnd e' (mem_outD.2 he'))] at h3'
      have h4 := congrArg Dart.symm h3'
      rwa [Dart.symm_symm, Dart.symm_symm] at h4
  · -- the set `Y₀` itself
    have hXA : Y₀ ⊂ M.A :=
      Finset.ssubset_iff_subset_ne.2 ⟨hY₀A, fun h => hzY₀ (by rw [h]; exact z.2)⟩
    have hXne : Y₀.Nonempty := ⟨y₀.1, hy₀Y₀⟩
    have h3 := M.three_le Y₀ hXA hXne
    let pickB : G.Dart → G.Dart := fun e => if h : e.fst ∈ M.A then e else M.d₁
    have pickB_mem : ∀ e : G.Dart, (pickB e).fst ∈ M.A := by
      intro e
      by_cases h : e.fst ∈ M.A
      · change (if h' : e.fst ∈ M.A then e else M.d₁).fst ∈ M.A
        rw [dite_eq_left h]
        exact h
      · change (if h' : e.fst ∈ M.A then e else M.d₁).fst ∈ M.A
        rw [dite_eq_right h]
        exact M.mem_A_d₁fst
    have pickB_eq : ∀ e : G.Dart, e.fst ∈ M.A → pickB e = e := by
      intro e h
      change (if h' : e.fst ∈ M.A then e else M.d₁) = e
      rw [dite_eq_left h]
    refine le_trans h3 (Finset.card_le_card_of_injOn
      (fun e : G.Dart => ofSub M ⟨pickB e, pickB_mem e⟩) ?_ ?_)
    · intro e he
      rw [Finset.mem_coe, mem_outD] at he
      have hfY : e.fst ∈ M.A := hY₀A he.1
      have hpB : pickB e = e := pickB_eq e hfY
      refine Finset.mem_coe.2 (mem_outD.2 ⟨(memY _).2 ?_, fun h => ?_⟩)
      · rw [ofSub_fst]
        change (pickB e).fst ∈ Y₀
        rw [hpB]
        exact he.1
      · have h' := (memY _).1 h
        by_cases he1 : e = M.d₁
        · have hδ : pickB e = M.d₁ := by rw [hpB, he1]
          have hv := (ofSub_cond₁ M ⟨pickB e, pickB_mem e⟩ hδ).2
          change (ofSub M ⟨pickB e, pickB_mem e⟩).snd.1 ∈ Y₀ at h'
          rw [hv] at h'
          exact hboth ⟨he1 ▸ he.1, h'⟩
        · by_cases he2 : e = M.d₂
          · have hδ : pickB e = M.d₂ := by rw [hpB, he2]
            have hv := (ofSub_cond₂ M ⟨pickB e, pickB_mem e⟩ (fun h1 => he1 (hpB.symm.trans h1))
              hδ).2
            change (ofSub M ⟨pickB e, pickB_mem e⟩).snd.1 ∈ Y₀ at h'
            rw [hv] at h'
            exact hboth ⟨h', he2 ▸ he.1⟩
          · have hn1 : ¬ pickB e = M.d₁ := fun h1 => he1 (hpB.symm.trans h1)
            have hn2 : ¬ pickB e = M.d₂ := fun h2 => he2 (hpB.symm.trans h2)
            have hval := (ofSub_neither M ⟨pickB e, pickB_mem e⟩ hn1 hn2).2
            change (ofSub M ⟨pickB e, pickB_mem e⟩).snd.1 ∈ Y₀ at h'
            rw [hval] at h'
            change (pickB e).snd ∈ Y₀ at h'
            rw [hpB] at h'
            exact he.2 h'
    · intro e he e' he' h
      have h2 := congrArg (toSub M) h
      rw [toSub_ofSub, toSub_ofSub] at h2
      have h3' : pickB e = pickB e' := congrArg Subtype.val h2
      rw [Finset.mem_coe, mem_outD] at he he'
      rw [pickB_eq e (hY₀A he.1), pickB_eq e' (hY₀A he'.1)] at h3'
      exact h3'

/-- The graph `rGraph M` is `3`-edge-connected. -/
theorem rGraph_isEdgeConnected : (rGraph M).IsEdgeConnected 3 :=
  isEdgeConnected_three_of_outD _ fun Y hY hYc => M.three_le_outD Y hY hYc

/-- The graph `rGraph M` is connected. -/
theorem rGraph_connected : (rGraph M).Connected := by
  have : Nonempty M.A := ⟨⟨M.d₁.fst, M.mem_A_d₁fst⟩⟩
  exact ⟨(M.rGraph_isEdgeConnected).preconnected (by decide)⟩

/-- The graph `rGraph M` has an edge. -/
theorem rGraph_edgeSet_nonempty : (rGraph M).edgeSet.Nonempty :=
  ⟨(M.dartEquiv.symm ⟨M.d₁, M.mem_A_d₁fst⟩).edge, Dart.edge_mem _⟩

end MinSplit

end Erdos64.Planar.Decomp
