/-
Erdős Problem 64 for cubic planar graphs. Track D: edge cuts, bridge sides and splits.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Data.Finset.Card

/-!
# Edge cuts, bridge sides and splits

For a finite set `X` of vertices, `outD G X` is the finset of darts that leave `X`: the darts with
tail in `X` and head outside `X`. Each edge with exactly one end in `X` is the edge of exactly one
such dart, so `(outD G X).card` is the number of edges of the cut `δ(X)`.

* `Erdos64.Planar.Decomp.card_outD_compl`: a set and its complement have the same cut.
* `Erdos64.Planar.Decomp.card_outD_eq_add`: if `C` is closed in `X` (no edge from `C` to
  `X \ C`), the cut of `X` is the disjoint union of the cuts of `C` and of `X \ C`.
* `Erdos64.Planar.Decomp.InsideConn`: the vertices of `X` are joined by walks inside `X`.
* `Erdos64.Planar.Decomp.IsSplit`: exactly two darts leave `X`, and both sides are inside
  connected.
* `Erdos64.Planar.Decomp.exists_split_of_bridge`: a side with one dart leaving it contains a split.
* `Erdos64.Planar.Decomp.exists_isSplit_of_not_isEdgeConnected`: a connected cubic graph that is
  not `3`-edge-connected has a split.
-/

@[expose] public section

namespace Erdos64.Planar.Decomp

open SimpleGraph Finset

variable {V : Type*}

/-- The vertices of `X` are pairwise joined by walks that stay in `X`. -/
def InsideConn (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ X

/-- If the vertices of `X` are not inside connected, some nonempty proper subset `C` of `X` is
closed in `X` (no edge from `C` to `X \ C`). -/
theorem exists_closed_of_not_insideConn {G : SimpleGraph V} {X : Finset V}
    (h : ¬ InsideConn G X) :
    ∃ C ⊆ X, C.Nonempty ∧ C ≠ X ∧ ∀ x ∈ C, ∀ y ∈ X, G.Adj x y → y ∈ C := by
  classical
  unfold InsideConn at h
  push Not at h
  obtain ⟨x, hx, y, hy, hno⟩ := h
  let C : Finset V := X.filter fun z => ∃ p : G.Walk x z, ∀ w ∈ p.support, w ∈ X
  have memC : ∀ z, z ∈ C ↔ z ∈ X ∧ ∃ p : G.Walk x z, ∀ w ∈ p.support, w ∈ X := fun z => by
    simp [C]
  have hxC : x ∈ C := (memC x).2 ⟨hx, SimpleGraph.Walk.nil, by simp [hx]⟩
  have hyC : y ∉ C := by
    intro hyC
    obtain ⟨-, p, hp⟩ := (memC y).1 hyC
    obtain ⟨z, hz, hzX⟩ := hno p
    exact hzX (hp z hz)
  refine ⟨C, Finset.filter_subset _ _, ⟨x, hxC⟩, fun hCX => hyC ?_, ?_⟩
  · rw [hCX]
    exact hy
  · intro a ha b hb hab
    obtain ⟨-, p, hp⟩ := (memC a).1 ha
    refine (memC b).2 ⟨hb, p.concat hab, ?_⟩
    intro w hw
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact hp w hw
    · exact hb

/-- If every vertex of `X` reaches a fixed vertex `b` inside `X`, then `X` is inside connected. -/
theorem insideConn_of_hub {G : SimpleGraph V} {X : Finset V} {b : V}
    (h : ∀ z ∈ X, ∃ p : G.Walk z b, ∀ w ∈ p.support, w ∈ X) : InsideConn G X := by
  intro x hx y hy
  obtain ⟨p, hp⟩ := h x hx
  obtain ⟨q, hq⟩ := h y hy
  refine ⟨p.append q.reverse, fun z hz => ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at hz
  rcases hz with hz | hz
  · exact hp z hz
  · exact hq z hz

section Cut

variable [Fintype V] [DecidableEq V]

/-- The darts of `G` that leave `X`: the darts with tail in `X` and head outside `X`. -/
def outD (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset G.Dart :=
  univ.filter fun d => d.fst ∈ X ∧ d.snd ∉ X

/-- A split: exactly two darts leave `X`, and both `G[X]` and `G[Xᶜ]` are connected. -/
def IsSplit (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Prop :=
  (outD G X).card = 2 ∧ InsideConn G X ∧ InsideConn G Xᶜ

variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem mem_outD {X : Finset V} {d : G.Dart} : d ∈ outD G X ↔ d.fst ∈ X ∧ d.snd ∉ X := by
  simp [outD]

/-- The cut of the complement has the same number of darts: reverse the darts. -/
theorem card_outD_compl (X : Finset V) : (outD G Xᶜ).card = (outD G X).card := by
  apply Finset.card_bij (fun d _ => d.symm)
  · intro d hd
    rw [mem_outD] at hd ⊢
    simp only [Finset.mem_compl, Dart.fst_symm] at hd ⊢
    exact ⟨not_not.1 hd.2, hd.1⟩
  · intro a _ b _ h
    rw [← Dart.symm_symm a, h, Dart.symm_symm]
  · intro b hb
    refine ⟨b.symm, ?_, Dart.symm_symm b⟩
    rw [mem_outD] at hb ⊢
    simp only [Finset.mem_compl, Dart.fst_symm]
    exact ⟨hb.2, not_not.2 hb.1⟩

/-- A nonempty proper set of vertices of a connected graph has a dart leaving it. -/
theorem outD_nonempty (hconn : G.Connected) {X : Finset V} (hX : X.Nonempty)
    (hXc : Xᶜ.Nonempty) : (outD G X).Nonempty := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hXc
  have hy' : y ∉ X := Finset.mem_compl.1 hy
  obtain ⟨p⟩ := hconn.preconnected x y
  obtain ⟨d, -, h1, h2⟩ :=
    p.exists_boundary_dart (X : Set V) (Finset.mem_coe.2 hx) (fun h => hy' (Finset.mem_coe.1 h))
  exact ⟨d, mem_outD.2 ⟨Finset.mem_coe.1 h1, fun h => h2 (Finset.mem_coe.2 h)⟩⟩

/-- If `C ⊆ X` is closed in `X`, the cut of `X` splits into the cut of `C` and the cut of
`X \ C`. -/
theorem card_outD_eq_add {X C : Finset V} (hC : C ⊆ X)
    (hcl : ∀ x ∈ C, ∀ y ∈ X, G.Adj x y → y ∈ C) :
    (outD G X).card = (outD G C).card + (outD G (X \ C)).card := by
  have hdisj : Disjoint (outD G C) (outD G (X \ C)) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    rw [mem_outD] at h1 h2
    exact (Finset.mem_sdiff.1 h2.1).2 h1.1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext d
  rw [Finset.mem_union, mem_outD, mem_outD, mem_outD]
  constructor
  · rintro ⟨hx, hy⟩
    by_cases hdC : d.fst ∈ C
    · exact Or.inl ⟨hdC, fun h => hy (hC h)⟩
    · exact Or.inr ⟨Finset.mem_sdiff.2 ⟨hx, hdC⟩, fun h => hy (Finset.mem_sdiff.1 h).1⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact ⟨hC hx, fun hd => hy (hcl d.fst hx d.snd hd d.adj)⟩
    · refine ⟨(Finset.mem_sdiff.1 hx).1, fun hd => ?_⟩
      by_cases hdC : d.snd ∈ C
      · exact (Finset.mem_sdiff.1 hx).2
          (hcl d.snd hdC d.fst (Finset.mem_sdiff.1 hx).1 (G.adj_symm d.adj))
      · exact hy (Finset.mem_sdiff.2 ⟨hd, hdC⟩)

/-- A side `X` with exactly one dart leaving it is inside connected. -/
theorem insideConn_of_card_outD_eq_one (hconn : G.Connected) {X : Finset V}
    (h1 : (outD G X).card = 1) (hXc : Xᶜ.Nonempty) : InsideConn G X := by
  by_contra h
  obtain ⟨C, hCX, hCne, hCne', hcl⟩ := exists_closed_of_not_insideConn h
  rw [card_outD_eq_add hCX hcl] at h1
  have hCc : Cᶜ.Nonempty := hXc.mono (Finset.compl_subset_compl.2 hCX)
  have hXC : (X \ C).Nonempty :=
    Finset.sdiff_nonempty.2 fun hsub => hCne' (Finset.Subset.antisymm hCX hsub)
  have hXCc : (X \ C)ᶜ.Nonempty := hXc.mono (Finset.compl_subset_compl.2 Finset.sdiff_subset)
  have h2 := outD_nonempty hconn hCne hCc
  have h3 := outD_nonempty hconn hXC hXCc
  have := Finset.card_pos.2 h2
  have := Finset.card_pos.2 h3
  omega

/-- The complement of a side with one dart leaving it is inside connected. -/
theorem insideConn_compl_of_card_outD_eq_one (hconn : G.Connected) {X : Finset V}
    (h1 : (outD G X).card = 1) (hX : X.Nonempty) : InsideConn G Xᶜ := by
  apply insideConn_of_card_outD_eq_one hconn (X := Xᶜ)
  · rw [card_outD_compl]
    exact h1
  · rw [compl_compl]
    exact hX

/-- A side with exactly one dart leaving it contains a split, if the graph is connected and cubic.
The proof removes the tail `k₀` of the dart: `K \ {k₀}` has two darts leaving it, all of them
going to `k₀`. -/
theorem exists_split_of_bridge (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3) :
    ∀ (n : ℕ) (K : Finset V), K.card = n → (outD G K).card = 1 → K.Nonempty → Kᶜ.Nonempty →
      ∃ C ⊆ K, IsSplit G C := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K hKn h1 hKne hKc
  obtain ⟨d₀, hd₀⟩ := Finset.card_eq_one.1 h1
  have hd₀mem : d₀ ∈ outD G K := by
    rw [hd₀]
    exact Finset.mem_singleton_self d₀
  rw [mem_outD] at hd₀mem
  obtain ⟨k₀, b, hadj, hk₀K, hbK, hleave⟩ : ∃ k₀ b : V, G.Adj k₀ b ∧ k₀ ∈ K ∧ b ∉ K ∧
      ∀ e : G.Dart, e.fst ∈ K → e.snd ∉ K → e.fst = k₀ ∧ e.snd = b := by
    refine ⟨d₀.fst, d₀.snd, d₀.adj, hd₀mem.1, hd₀mem.2, fun e h₁ h₂ => ?_⟩
    have he : e ∈ outD G K := mem_outD.2 ⟨h₁, h₂⟩
    rw [hd₀, Finset.mem_singleton] at he
    subst he
    exact ⟨rfl, rfl⟩
  -- the neighbours of `k₀` outside `K \ {k₀}` are just `b`
  have hk₀nK' : k₀ ∉ K.erase k₀ := fun h => (Finset.mem_erase.1 h).1 rfl
  have hbnK' : b ∉ K.erase k₀ := fun h => hbK (Finset.mem_of_mem_erase h)
  have hnb : ∀ w, G.Adj k₀ w → w ∈ K.erase k₀ ∨ w = b := by
    intro w hw
    by_cases hwK : w ∈ K
    · exact Or.inl (Finset.mem_erase.2 ⟨(G.ne_of_adj hw).symm, hwK⟩)
    · right
      exact (hleave ⟨(k₀, w), hw⟩ hk₀K hwK).2
  -- every dart leaving `K \ {k₀}` ends at `k₀`
  have hout : ∀ e ∈ outD G (K.erase k₀), e.snd = k₀ := by
    intro e he
    rw [mem_outD] at he
    by_contra hne
    by_cases hsK : e.snd ∈ K
    · exact he.2 (Finset.mem_erase.2 ⟨hne, hsK⟩)
    · exact (Finset.mem_erase.1 he.1).1 (hleave e (Finset.mem_erase.1 he.1).2 hsK).1
  -- the cut of `K \ {k₀}` has two darts
  have hdeg : (G.neighborFinset k₀).card = 3 := by
    rw [card_neighborFinset_eq_degree, hreg k₀]
  have hcardK' : (outD G (K.erase k₀)).card = 2 := by
    have hbij : (outD G (K.erase k₀)).card =
        ((G.neighborFinset k₀).filter fun x => x ∈ K.erase k₀).card := by
      apply Finset.card_bij (fun e _ => e.fst)
      · intro e he
        rw [mem_outD] at he
        rw [Finset.mem_filter, mem_neighborFinset]
        refine ⟨?_, he.1⟩
        have hs := hout e (mem_outD.2 he)
        have := e.adj
        rw [hs] at this
        exact this.symm
      · intro e₁ he₁ e₂ he₂ h
        apply Dart.ext
        apply Prod.ext h
        rw [hout e₁ he₁, hout e₂ he₂]
      · intro x hx
        rw [Finset.mem_filter, mem_neighborFinset] at hx
        refine ⟨⟨(x, k₀), hx.1.symm⟩, ?_, rfl⟩
        rw [mem_outD]
        exact ⟨hx.2, hk₀nK'⟩
    rw [hbij]
    have hsplit := Finset.card_filter_add_card_filter_not (s := G.neighborFinset k₀)
      (p := fun x => x ∈ K.erase k₀)
    have hnot : (G.neighborFinset k₀).filter (fun x => ¬ (x ∈ K.erase k₀)) = {b} := by
      ext x
      rw [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hnK'⟩
        rcases hnb x hx with h | h
        · exact absurd h hnK'
        · exact h
      · rintro rfl
        exact ⟨hadj, hbnK'⟩
    rw [hnot, Finset.card_singleton, hdeg] at hsplit
    omega
  -- the complement of `K \ {k₀}` is inside connected: every vertex reaches `b`
  have hKc_in : InsideConn G Kᶜ := insideConn_compl_of_card_outD_eq_one hconn h1 hKne
  have hK'c_in : InsideConn G (K.erase k₀)ᶜ := by
    refine insideConn_of_hub (b := b) (fun z hz => ?_)
    rw [Finset.mem_compl] at hz
    by_cases hzK : z ∈ K
    · have hzk : z = k₀ := by
        by_contra hne
        exact hz (Finset.mem_erase.2 ⟨hne, hzK⟩)
      rw [hzk]
      refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, fun w hw => ?_⟩
      rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_compl.2 hk₀nK'
      · exact Finset.mem_compl.2 hbnK'
    · obtain ⟨p, hp⟩ := hKc_in z (Finset.mem_compl.2 hzK) b (Finset.mem_compl.2 hbK)
      refine ⟨p, fun w hw => ?_⟩
      have hwK : w ∉ K := Finset.mem_compl.1 (hp w hw)
      exact Finset.mem_compl.2 fun h => hwK (Finset.mem_of_mem_erase h)
  by_cases hK'in : InsideConn G (K.erase k₀)
  · exact ⟨K.erase k₀, Finset.erase_subset _ _, ⟨hcardK', hK'in, hK'c_in⟩⟩
  · obtain ⟨C, hCK', hCne, hCne', hcl⟩ := exists_closed_of_not_insideConn hK'in
    have hsum := card_outD_eq_add hCK' hcl
    rw [hcardK'] at hsum
    have hCc : Cᶜ.Nonempty :=
      ⟨b, Finset.mem_compl.2 fun h => hbK (Finset.mem_of_mem_erase (hCK' h))⟩
    have hXC : (K.erase k₀ \ C).Nonempty :=
      Finset.sdiff_nonempty.2 fun hsub => hCne' (Finset.Subset.antisymm hCK' hsub)
    have hXCc : (K.erase k₀ \ C)ᶜ.Nonempty :=
      ⟨k₀, Finset.mem_compl.2 fun h => hk₀nK' (Finset.sdiff_subset h)⟩
    have c1 := Finset.card_pos.2 (outD_nonempty hconn hCne hCc)
    have c2 := Finset.card_pos.2 (outD_nonempty hconn hXC hXCc)
    have hC1 : (outD G C).card = 1 := by omega
    have hss : C ⊂ K.erase k₀ := Finset.ssubset_iff_subset_ne.2 ⟨hCK', hCne'⟩
    have hlt := Finset.card_lt_card hss
    rw [Finset.card_erase_of_mem hk₀K] at hlt
    have hKpos := Finset.card_pos.2 hKne
    obtain ⟨C₁, hC₁C, hC₁⟩ := ih C.card (by omega) C rfl hC1 hCne hCc
    exact ⟨C₁, hC₁C.trans (hCK'.trans (Finset.erase_subset _ _)), hC₁⟩

/-- A nonempty proper set `X` with at most two darts leaving it, as in a non-`3`-edge-connected
graph. -/
theorem exists_closed_cut_of_not_isEdgeConnected (h3 : ¬ G.IsEdgeConnected 3) :
    ∃ X : Finset V, X.Nonempty ∧ Xᶜ.Nonempty ∧ (outD G X).card ≤ 2 := by
  classical
  unfold IsEdgeConnected IsEdgeReachable at h3
  push Not at h3
  obtain ⟨u, v, s, hs, hnr⟩ := h3
  let X : Finset V := univ.filter fun x => (G.deleteEdges s).Reachable u x
  have huX : u ∈ X := by simp [X]
  have hvX : v ∉ X := by simp [X, hnr]
  refine ⟨X, ⟨u, huX⟩, ⟨v, Finset.mem_compl.2 hvX⟩, ?_⟩
  -- every dart leaving `X` has its edge in `s`
  have hmaps : ∀ d ∈ outD G X, d.edge ∈ s := by
    intro d hd
    rw [mem_outD] at hd
    by_contra hds
    have hreach : (G.deleteEdges s).Reachable u d.fst := by simpa [X] using hd.1
    have hadj : (G.deleteEdges s).Adj d.fst d.snd := by
      rw [deleteEdges_adj]
      exact ⟨d.adj, hds⟩
    have hr : (G.deleteEdges s).Reachable u d.snd := hreach.trans hadj.reachable
    exact hd.2 (by simpa [X] using hr)
  have hinj : Set.InjOn Dart.edge (outD G X : Set G.Dart) := by
    intro d hd e he hde
    have hd' := mem_outD.1 (Finset.mem_coe.1 hd)
    have he' := mem_outD.1 (Finset.mem_coe.1 he)
    rcases (dart_edge_eq_iff d e).1 hde with h | h
    · exact h
    · exfalso
      apply he'.2
      rw [h] at hd'
      exact hd'.1
  have hS : (Dart.edge '' (outD G X : Set G.Dart)).encard = ((outD G X).card : ℕ∞) := by
    rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard]
  have hsub : Dart.edge '' (outD G X : Set G.Dart) ⊆ s := by
    rintro _ ⟨d, hd, rfl⟩
    exact hmaps d (Finset.mem_coe.1 hd)
  have hle : ((outD G X).card : ℕ∞) ≤ s.encard := by
    rw [← hS]
    exact Set.encard_le_encard hsub
  have hlt : ((outD G X).card : ℕ∞) < 3 := lt_of_le_of_lt hle hs
  have : (outD G X).card < 3 := by exact_mod_cast hlt
  omega

/-- If `C` is a nonempty proper subset of `X` (or of `Xᶜ`) closed in it, and the cut of `X` has two
darts, then one of the two pieces is a side with one dart leaving it, so `X` has a split. -/
theorem exists_split_of_closed_piece (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    {X C : Finset V} (h2 : (outD G X).card = 2) (hCX : C ⊆ X) (hCne : C.Nonempty)
    (hCne' : C ≠ X) (hcl : ∀ x ∈ C, ∀ y ∈ X, G.Adj x y → y ∈ C) (hXc : Xᶜ.Nonempty) :
    ∃ A : Finset V, IsSplit G A := by
  have hsum := card_outD_eq_add hCX hcl
  rw [h2] at hsum
  have hCc : Cᶜ.Nonempty := hXc.mono (Finset.compl_subset_compl.2 hCX)
  have hXC : (X \ C).Nonempty :=
    Finset.sdiff_nonempty.2 fun hsub => hCne' (Finset.Subset.antisymm hCX hsub)
  have hXCc : (X \ C)ᶜ.Nonempty := hXc.mono (Finset.compl_subset_compl.2 Finset.sdiff_subset)
  have c1 := Finset.card_pos.2 (outD_nonempty hconn hCne hCc)
  have c2 := Finset.card_pos.2 (outD_nonempty hconn hXC hXCc)
  have hC1 : (outD G C).card = 1 := by omega
  obtain ⟨C₁, -, hC₁⟩ := exists_split_of_bridge hconn hreg C.card C rfl hC1 hCne hCc
  exact ⟨C₁, hC₁⟩

/-- A connected cubic graph that is not `3`-edge-connected has a split. -/
theorem exists_isSplit_of_not_isEdgeConnected (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 3) (h3 : ¬ G.IsEdgeConnected 3) : ∃ A : Finset V, IsSplit G A := by
  obtain ⟨X, hX, hXc, hcard⟩ := exists_closed_cut_of_not_isEdgeConnected h3
  have hpos := Finset.card_pos.2 (outD_nonempty hconn hX hXc)
  rcases (show (outD G X).card = 1 ∨ (outD G X).card = 2 by omega) with h1 | h2
  · obtain ⟨C, -, hC⟩ := exists_split_of_bridge hconn hreg X.card X rfl h1 hX hXc
    exact ⟨C, hC⟩
  · by_cases hin : InsideConn G X
    · by_cases hinc : InsideConn G Xᶜ
      · exact ⟨X, h2, hin, hinc⟩
      · obtain ⟨C, hCXc, hCne, hCne', hcl⟩ := exists_closed_of_not_insideConn hinc
        refine exists_split_of_closed_piece hconn hreg (X := Xᶜ) ?_ hCXc hCne hCne' hcl ?_
        · rw [card_outD_compl]
          exact h2
        · rw [compl_compl]
          exact hX
    · obtain ⟨C, hCX, hCne, hCne', hcl⟩ := exists_closed_of_not_insideConn hin
      exact exists_split_of_closed_piece hconn hreg h2 hCX hCne hCne' hcl hXc

end Cut

end Erdos64.Planar.Decomp
