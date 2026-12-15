/-
Erdős Problem 64 for cubic planar graphs. Track D: a split of minimum size.
-/
module

public import Erdos64.Planar.Decomp.Cut

/-!
# A split of minimum size

Let `G` be a connected cubic graph that is not `3`-edge-connected. A *split* is a set `A` of
vertices with exactly two darts leaving it, such that both `G[A]` and `G[Aᶜ]` are connected
(`Erdos64.Planar.Decomp.IsSplit`). Among all splits, choose `A` of minimum size.

* `Erdos64.Planar.Decomp.exists_smaller_split`: inside a split, a nonempty proper subset with at
  most two darts leaving it contains a smaller split (the reduction lemma).
* `Erdos64.Planar.Decomp.MinSplit`: the data of a minimum split: the set `A` and its two cut
  darts `d₁`, `d₂`, with the properties used by the decomposition.
* `Erdos64.Planar.Decomp.nonempty_minSplit`: such data exist.
-/

@[expose] public section

namespace Erdos64.Planar.Decomp

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

section Minimal

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Reduction lemma.** Inside a split `A`, a nonempty proper subset `X` with at most two darts
leaving it gives a split of size smaller than `A`. -/
theorem exists_smaller_split (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3) {A X : Finset V}
    (hA : IsSplit G A) (hXA : X ⊂ A) (hXne : X.Nonempty) (hc : (outD G X).card ≤ 2) :
    ∃ C : Finset V, IsSplit G C ∧ C.card < A.card := by
  obtain ⟨hcardA, hinA, hinAc⟩ := hA
  have hBne : Aᶜ.Nonempty := by
    have hpos : 0 < (outD G A).card := by omega
    obtain ⟨d, hd⟩ := Finset.card_pos.1 hpos
    rw [mem_outD] at hd
    exact ⟨d.snd, Finset.mem_compl.2 hd.2⟩
  have hXc : Xᶜ.Nonempty := hBne.mono (Finset.compl_subset_compl.2 hXA.1)
  have hpos := Finset.card_pos.2 (outD_nonempty hconn hXne hXc)
  have hltA : X.card < A.card := Finset.card_lt_card hXA
  rcases (show (outD G X).card = 1 ∨ (outD G X).card = 2 by omega) with h1 | h2
  · obtain ⟨C, hCX, hC⟩ := exists_split_of_bridge hconn hreg X.card X rfl h1 hXne hXc
    exact ⟨C, hC, lt_of_le_of_lt (Finset.card_le_card hCX) hltA⟩
  · by_cases hin : InsideConn G X
    · by_cases hinc : InsideConn G Xᶜ
      · exact ⟨X, ⟨h2, hin, hinc⟩, hltA⟩
      · obtain ⟨C', hC'Xc, hC'ne, hC'ne', hcl⟩ := exists_closed_of_not_insideConn hinc
        have hsum := card_outD_eq_add hC'Xc hcl
        rw [card_outD_compl, h2] at hsum
        have hsub1 : X ⊆ C'ᶜ := fun x hx =>
          Finset.mem_compl.2 fun h => (Finset.mem_compl.1 (hC'Xc h)) hx
        have hC'c : C'ᶜ.Nonempty := hXne.mono hsub1
        have hXC' : (Xᶜ \ C').Nonempty :=
          Finset.sdiff_nonempty.2 fun hsub => hC'ne' (Finset.Subset.antisymm hC'Xc hsub)
        have hXC'c : (Xᶜ \ C')ᶜ.Nonempty := by
          refine hXne.mono fun x hx => Finset.mem_compl.2 fun h => ?_
          exact (Finset.mem_compl.1 (Finset.mem_sdiff.1 h).1) hx
        have c1 := Finset.card_pos.2 (outD_nonempty hconn hC'ne hC'c)
        have c2 := Finset.card_pos.2 (outD_nonempty hconn hXC' hXC'c)
        have hC'1 : (outD G C').card = 1 := by omega
        have hP1 : (outD G (Xᶜ \ C')).card = 1 := by omega
        -- a piece of `Xᶜ` with one dart leaving it, lying inside `A \ X`
        obtain ⟨P, hP1', hPne, hPc, hPA, hPcard⟩ : ∃ P : Finset V, (outD G P).card = 1 ∧
            P.Nonempty ∧ Pᶜ.Nonempty ∧ P ⊆ A ∧ P.card < A.card := by
          by_cases hx : ∃ x ∈ Aᶜ, x ∈ C'
          · obtain ⟨x₀, hx₀A, hx₀C⟩ := hx
            have hall : Aᶜ ⊆ C' := by
              intro y hy
              by_contra hyC
              obtain ⟨p, hp⟩ := hinAc x₀ hx₀A y hy
              obtain ⟨d, hd, hd1, hd2⟩ := p.exists_boundary_dart (C' : Set V)
                (Finset.mem_coe.2 hx₀C) (fun h => hyC (Finset.mem_coe.1 h))
              have hsnd : d.snd ∈ Aᶜ :=
                hp _ (SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts p hd)
              have hsnd' : d.snd ∈ Xᶜ := Finset.compl_subset_compl.2 hXA.1 hsnd
              exact hd2 (Finset.mem_coe.2 (hcl d.fst (Finset.mem_coe.1 hd1) d.snd hsnd' d.adj))
            have hXP : ∀ x ∈ X, x ∉ Xᶜ \ C' := fun x hx h =>
              (Finset.mem_compl.1 (Finset.mem_sdiff.1 h).1) hx
            have hPA' : Xᶜ \ C' ⊆ A := fun x hx => by
              by_contra hxA
              exact (Finset.mem_sdiff.1 hx).2 (hall (Finset.mem_compl.2 hxA))
            refine ⟨Xᶜ \ C', hP1, ?_, ?_, hPA', ?_⟩
            · obtain ⟨d, hd⟩ := Finset.card_pos.1 (by omega : 0 < (outD G (Xᶜ \ C')).card)
              exact ⟨d.fst, (mem_outD.1 hd).1⟩
            · exact hBne.mono (Finset.compl_subset_compl.2 hPA')
            · refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hPA', fun h => ?_⟩)
              obtain ⟨x, hx⟩ := hXne
              exact hXP x hx (h ▸ hXA.1 hx)
          · push Not at hx
            have hC'A : C' ⊆ A := fun x hxC' => by
              by_contra hxA
              exact hx x (Finset.mem_compl.2 hxA) hxC'
            refine ⟨C', hC'1, hC'ne, hC'c, hC'A, ?_⟩
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hC'A, fun h => ?_⟩)
            obtain ⟨x, hx⟩ := hXne
            have hxC : x ∈ C' := h ▸ hXA.1 hx
            exact (Finset.mem_compl.1 (hC'Xc hxC)) hx
        obtain ⟨C, hCP, hC⟩ := exists_split_of_bridge hconn hreg P.card P rfl hP1' hPne hPc
        exact ⟨C, hC, lt_of_le_of_lt (Finset.card_le_card hCP) hPcard⟩
    · obtain ⟨C, hCX, hCne, hCne', hcl⟩ := exists_closed_of_not_insideConn hin
      have hsum := card_outD_eq_add hCX hcl
      rw [h2] at hsum
      have hCc : Cᶜ.Nonempty := hXc.mono (Finset.compl_subset_compl.2 hCX)
      have hXC : (X \ C).Nonempty :=
        Finset.sdiff_nonempty.2 fun hsub => hCne' (Finset.Subset.antisymm hCX hsub)
      have hXCc : (X \ C)ᶜ.Nonempty := hXc.mono (Finset.compl_subset_compl.2 Finset.sdiff_subset)
      have c1 := Finset.card_pos.2 (outD_nonempty hconn hCne hCc)
      have c2 := Finset.card_pos.2 (outD_nonempty hconn hXC hXCc)
      have hC1 : (outD G C).card = 1 := by omega
      obtain ⟨C₁, hC₁C, hC₁⟩ := exists_split_of_bridge hconn hreg C.card C rfl hC1 hCne hCc
      refine ⟨C₁, hC₁, lt_of_le_of_lt (Finset.card_le_card hC₁C) ?_⟩
      exact lt_trans (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hCX, hCne'⟩)) hltA

/-- The data of a split of minimum size: the set `A` and the two darts `d₁`, `d₂` that leave it.
The darts leaving `A` are exactly `d₁` and `d₂`; their tails in `A` are distinct and not
adjacent; both sides are inside connected; and each nonempty proper subset of `A` has at least
three darts leaving it. -/
structure MinSplit (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- The set `A`. -/
  A : Finset V
  /-- The first cut dart, from `A` to outside. -/
  d₁ : G.Dart
  /-- The second cut dart, from `A` to outside. -/
  d₂ : G.Dart
  /-- The darts leaving `A` are exactly `d₁` and `d₂`. -/
  out_iff : ∀ e : G.Dart, (e.fst ∈ A ∧ e.snd ∉ A) ↔ (e = d₁ ∨ e = d₂)
  /-- The tails of the two cut darts are distinct. -/
  fst_ne : d₁.fst ≠ d₂.fst
  /-- The tails of the two cut darts are not adjacent. -/
  not_adj : ¬ G.Adj d₁.fst d₂.fst
  /-- `G[A]` is connected. -/
  conn_in : InsideConn G A
  /-- `G[Aᶜ]` is connected. -/
  conn_out : InsideConn G Aᶜ
  /-- Each nonempty proper subset of `A` has at least three darts leaving it. -/
  three_le : ∀ X : Finset V, X ⊂ A → X.Nonempty → 3 ≤ (outD G X).card

/-- The size of the neighbourhood of a vertex, minus two given neighbours, is one in a cubic
graph. -/
theorem card_sdiff_pair_eq_one (hreg : G.IsRegularOfDegree 3) (v a b : V) (hva : G.Adj v a)
    (hvb : G.Adj v b) (hab : a ≠ b) : ((G.neighborFinset v) \ {a, b}).card = 1 := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (mem_neighborFinset _ _ _).2 hva
    · exact (mem_neighborFinset _ _ _).2 hvb
  rw [Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hreg v, Finset.card_pair hab]

/-- A split of minimum size gives the data of `MinSplit`. -/
theorem nonempty_minSplit (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (h3 : ¬ G.IsEdgeConnected 3) : Nonempty (MinSplit G) := by
  classical
  obtain ⟨A₀, hA₀⟩ := exists_isSplit_of_not_isEdgeConnected hconn hreg h3
  obtain ⟨A, hAmem, hmin⟩ := Finset.exists_min_image (univ.filter fun C => IsSplit G C)
    Finset.card ⟨A₀, by simp [hA₀]⟩
  have hA : IsSplit G A := (Finset.mem_filter.1 hAmem).2
  obtain ⟨hcard, hin, hout⟩ := hA
  -- three darts leave every nonempty proper subset of `A`
  have hthree : ∀ X : Finset V, X ⊂ A → X.Nonempty → 3 ≤ (outD G X).card := by
    intro X hXA hXne
    by_contra hlt
    push Not at hlt
    obtain ⟨C, hC, hClt⟩ := exists_smaller_split hconn hreg ⟨hcard, hin, hout⟩ hXA hXne
      (by omega)
    have := hmin C (Finset.mem_filter.2 ⟨Finset.mem_univ _, hC⟩)
    omega
  obtain ⟨d₁, d₂, hd12, hdout⟩ := Finset.card_eq_two.1 hcard
  have out_iff : ∀ e : G.Dart, (e.fst ∈ A ∧ e.snd ∉ A) ↔ (e = d₁ ∨ e = d₂) := by
    intro e
    rw [← mem_outD, hdout, Finset.mem_insert, Finset.mem_singleton]
  have hsA : d₁.fst ∈ A := ((out_iff d₁).2 (Or.inl rfl)).1
  have hd₁B : d₁.snd ∉ A := ((out_iff d₁).2 (Or.inl rfl)).2
  have hd₂B : d₂.snd ∉ A := ((out_iff d₂).2 (Or.inr rfl)).2
  have hd₂A : d₂.fst ∈ A := ((out_iff d₂).2 (Or.inr rfl)).1
  -- the tails of the cut darts are distinct
  have hfst : d₁.fst ≠ d₂.fst := by
    intro hfs
    have hne12 : d₁.snd ≠ d₂.snd := fun h => hd12 (Dart.ext _ _ (Prod.ext hfs h))
    have hadj₂ : G.Adj d₁.fst d₂.snd := hfs ▸ d₂.adj
    have hrest := card_sdiff_pair_eq_one hreg d₁.fst d₁.snd d₂.snd d₁.adj hadj₂ hne12
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hrest
    have humem : u ∈ G.neighborFinset d₁.fst \ {d₁.snd, d₂.snd} := by
      rw [hu]
      exact Finset.mem_singleton_self u
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      not_or] at humem
    have huA : u ∈ A := by
      by_contra huA
      rcases (out_iff ⟨(d₁.fst, u), humem.1⟩).1 ⟨hsA, huA⟩ with h | h
      · exact humem.2.1 (congrArg (fun e : G.Dart => e.snd) h)
      · exact humem.2.2 (congrArg (fun e : G.Dart => e.snd) h)
    have hXA : A.erase d₁.fst ⊂ A := Finset.erase_ssubset hsA
    have hXne : (A.erase d₁.fst).Nonempty :=
      ⟨u, Finset.mem_erase.2 ⟨(G.ne_of_adj humem.1).symm, huA⟩⟩
    have hle : (outD G (A.erase d₁.fst)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e he f hf
      rw [mem_outD] at he hf
      have hes : e.snd = d₁.fst := by
        by_contra hne
        have hsnA : e.snd ∈ A := by
          by_contra hsnA
          rcases (out_iff e).1 ⟨(Finset.mem_erase.1 he.1).2, hsnA⟩ with h | h
          · exact (Finset.mem_erase.1 he.1).1 (congrArg (fun e : G.Dart => e.fst) h)
          · exact (Finset.mem_erase.1 he.1).1 (by rw [h]; exact hfs.symm)
        exact he.2 (Finset.mem_erase.2 ⟨hne, hsnA⟩)
      have hfs' : f.snd = d₁.fst := by
        by_contra hne
        have hsnA : f.snd ∈ A := by
          by_contra hsnA
          rcases (out_iff f).1 ⟨(Finset.mem_erase.1 hf.1).2, hsnA⟩ with h | h
          · exact (Finset.mem_erase.1 hf.1).1 (congrArg (fun e : G.Dart => e.fst) h)
          · exact (Finset.mem_erase.1 hf.1).1 (by rw [h]; exact hfs.symm)
        exact hf.2 (Finset.mem_erase.2 ⟨hne, hsnA⟩)
      have hemem : e.fst ∈ G.neighborFinset d₁.fst \ {d₁.snd, d₂.snd} := by
        rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
          not_or]
        have hadj : G.Adj e.fst e.snd := e.adj
        rw [hes] at hadj
        exact ⟨hadj.symm, fun h => hd₁B (h ▸ (Finset.mem_erase.1 he.1).2),
          fun h => hd₂B (h ▸ (Finset.mem_erase.1 he.1).2)⟩
      have hfmem : f.fst ∈ G.neighborFinset d₁.fst \ {d₁.snd, d₂.snd} := by
        rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
          not_or]
        have hadj : G.Adj f.fst f.snd := f.adj
        rw [hfs'] at hadj
        exact ⟨hadj.symm, fun h => hd₁B (h ▸ (Finset.mem_erase.1 hf.1).2),
          fun h => hd₂B (h ▸ (Finset.mem_erase.1 hf.1).2)⟩
      rw [hu, Finset.mem_singleton] at hemem hfmem
      apply Dart.ext
      exact Prod.ext (hemem.trans hfmem.symm) (hes.trans hfs'.symm)
    have := hthree (A.erase d₁.fst) hXA hXne
    omega
  -- the tails of the cut darts are not adjacent
  have hnadj : ¬ G.Adj d₁.fst d₂.fst := by
    intro hadj
    have hne₁ : d₂.fst ≠ d₁.snd := fun h => hd₁B (h ▸ hd₂A)
    have hrs := card_sdiff_pair_eq_one hreg d₁.fst d₂.fst d₁.snd hadj d₁.adj hne₁
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hrs
    have hwmem : w ∈ G.neighborFinset d₁.fst \ {d₂.fst, d₁.snd} := by
      rw [hw]
      exact Finset.mem_singleton_self w
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hwmem
    have hwadj : G.Adj d₁.fst w := hwmem.1
    have hwA : w ∈ A := by
      by_contra hwA
      rcases (out_iff ⟨(d₁.fst, w), hwadj⟩).1 ⟨hsA, hwA⟩ with h | h
      · exact hwmem.2.2 (congrArg (fun e : G.Dart => e.snd) h)
      · have h' := congrArg (fun e : G.Dart => e.fst) h
        exact hfst h'
    -- the set `X = A \ {s, t}` is nonempty and has at most two darts leaving it
    have hXA : (A.erase d₁.fst).erase d₂.fst ⊂ A :=
      ((Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hsA))
    have hXne : ((A.erase d₁.fst).erase d₂.fst).Nonempty :=
      ⟨w, Finset.mem_erase.2 ⟨hwmem.2.1, Finset.mem_erase.2 ⟨(G.ne_of_adj hwadj).symm, hwA⟩⟩⟩
    have hrt := card_sdiff_pair_eq_one hreg d₂.fst d₁.fst d₂.snd hadj.symm d₂.adj
      (fun h => hd₂B (h ▸ hsA))
    have hle : (outD G ((A.erase d₁.fst).erase d₂.fst)).card ≤ 2 := by
      have hmaps : ∀ e ∈ outD G ((A.erase d₁.fst).erase d₂.fst),
          e.toProd ∈ ((G.neighborFinset d₁.fst \ {d₂.fst, d₁.snd}) ×ˢ {d₁.fst}) ∪
            ((G.neighborFinset d₂.fst \ {d₁.fst, d₂.snd}) ×ˢ {d₂.fst}) := by
        intro e he
        rw [mem_outD] at he
        obtain ⟨hfX, hsX⟩ := he
        have hfA : e.fst ∈ A := (Finset.mem_erase.1 (Finset.mem_erase.1 hfX).2).2
        have hfs : e.fst ≠ d₁.fst := (Finset.mem_erase.1 (Finset.mem_erase.1 hfX).2).1
        have hft : e.fst ≠ d₂.fst := (Finset.mem_erase.1 hfX).1
        have hsA' : e.snd ∈ A := by
          by_contra hsA'
          rcases (out_iff e).1 ⟨hfA, hsA'⟩ with h | h
          · exact hfs (congrArg (fun e : G.Dart => e.fst) h)
          · exact hft (congrArg (fun e : G.Dart => e.fst) h)
        have hsc : e.snd = d₁.fst ∨ e.snd = d₂.fst := by
          by_contra hcon
          push Not at hcon
          exact hsX (Finset.mem_erase.2 ⟨hcon.2, Finset.mem_erase.2 ⟨hcon.1, hsA'⟩⟩)
        have hadje : G.Adj e.fst e.snd := e.adj
        rcases hsc with hs | ht
        · have hadj' : G.Adj d₁.fst e.fst := by
            rw [hs] at hadje
            exact hadje.symm
          refine Finset.mem_union_left _ (Finset.mem_product.2 ⟨?_, Finset.mem_singleton.2 hs⟩)
          rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
            not_or]
          exact ⟨hadj', hft, fun h => hd₁B (h ▸ hfA)⟩
        · have hadj' : G.Adj d₂.fst e.fst := by
            rw [ht] at hadje
            exact hadje.symm
          refine Finset.mem_union_right _ (Finset.mem_product.2 ⟨?_, Finset.mem_singleton.2 ht⟩)
          rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
            not_or]
          exact ⟨hadj', hfs, fun h => hd₂B (h ▸ hfA)⟩
      have hT : (((G.neighborFinset d₁.fst \ {d₂.fst, d₁.snd}) ×ˢ {d₁.fst}) ∪
          ((G.neighborFinset d₂.fst \ {d₁.fst, d₂.snd}) ×ˢ {d₂.fst})).card ≤ 2 := by
        refine (Finset.card_union_le _ _).trans ?_
        rw [Finset.card_product, Finset.card_product, hrs, hrt, Finset.card_singleton,
          Finset.card_singleton]
      exact (Finset.card_le_card_of_injOn (fun e : G.Dart => e.toProd) hmaps
        (fun e _ f _ h => Dart.ext _ _ h)).trans hT
    have := hthree ((A.erase d₁.fst).erase d₂.fst) hXA hXne
    omega
  exact ⟨⟨A, d₁, d₂, out_iff, hfst, hnadj, hin, hout, hthree⟩⟩

end Minimal

end Erdos64.Planar.Decomp
