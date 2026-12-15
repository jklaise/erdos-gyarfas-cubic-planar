/-
Erdős Problem 64 for cubic planar graphs: the SUB1 and h22 leaf transfers under shortening (Track TDX, pilot).
-/
module

public import Erdos64.Planar.HK.S3.TdxShortSub

/-!
# The SUB1 and h22 transfers

* `tdx_subChk1_transfer`: the SUB leaf for the smaller side 1 (`subChk1`) on the shortened pair gives the same
  check on the real pair, with the same witness (the copy of `tdx_subChk_transfer` with the sides exchanged).
* `tdx_sharesEdge_short`: on two cluster faces, `sharesEdge` has the same value on the shortened pair.
* `tdx_h22Chk_transfer`: the HK 2.2 (1) leaf (`h22Chk`) transfers when no face index of the witness is `0`. Face `0`
  changes its length under shortening, so a witness with face `0` does not transfer.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree.Shorten

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3.Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {used : ℕ → Bool}

/-- **Transfer of `subChk1`.** -/
theorem tdx_subChk1_transfer (P : Pair) (st : State) (h0 : used 0 = true) (hL : 0 < P.L)
    (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true) {cov : List (ℕ × ℕ × ℕ × ℕ)} {i0 : ℕ}
    (h : subChk1 (shortPair used P) (shortState used P.L st) cov i0 = true) :
    subChk1 P st cov i0 = true := by
  unfold subChk1 at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨⟨⟨hcov, hall⟩, hi0⟩, hrest⟩ := h
  rw [tdx_faceEntry_fst_short] at hi0
  have hi0ne : i0 ≠ 0 := tdx_ne_zero_of_side hi0 (by decide)
  refine ⟨⟨⟨hcov, ?_⟩, hi0⟩, ?_⟩
  · intro t ht
    obtain ⟨⟨hs1, hs2⟩, hm⟩ := hall t ht
    rw [tdx_faceEntry_fst_short] at hs1 hs2
    have ht1 : t.1 ≠ 0 := tdx_ne_zero_of_side hs1 (by decide)
    have ht21 : t.2.1 ≠ 0 := tdx_ne_zero_of_side hs2 (by decide)
    exact ⟨⟨hs1, hs2⟩, tdx_fMatch_transfer P st h0 hL hD ht21 ht1 hm⟩
  · intro k hk
    obtain ⟨hdone, hns⟩ := hrest k hk
    have hne : k + 1 ≠ 0 := by omega
    exact ⟨tdx_faceDone_transfer P st hne hdone, tdx_notSub_transfer P st hi0ne hne hns⟩

/-- **`sharesEdge` under shortening**, for two cluster faces. -/
theorem tdx_sharesEdge_short (P : Pair) (st : State) (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true)
    {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) :
    sharesEdge (shortPair used P) (shortState used P.L st) i j = sharesEdge P st i j := by
  apply Bool.eq_iff_iff.2
  unfold sharesEdge
  rw [List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨e', he', hq'⟩
    rw [List.any_eq_true] at hq'
    obtain ⟨q, hq, hEq'⟩ := hq'
    unfold labEdges at he'
    rw [List.mem_filterMap] at he'
    obtain ⟨p, hp, hpe⟩ := he'
    obtain ⟨x', y'⟩ := e'
    have hEq2 : edgeHas (shortPair used P) (shortState used P.L st) x' y' j q = true := hEq'
    obtain ⟨x, y, hE, hx, hy⟩ := edgeAt_cluster_some P st hi hpe
    obtain ⟨hxD, hyD⟩ := cluster_label_D hD hi hE
    refine ⟨(x, y), ?_, ?_⟩
    · unfold labEdges
      rw [List.mem_filterMap]
      refine ⟨p, ?_, hE⟩
      rw [tdx_faceLenP_short P hi] at hp
      exact hp
    · rw [List.any_eq_true]
      refine ⟨q, ?_, ?_⟩
      · rw [tdx_faceLenP_short P hj] at hq
        exact hq
      · obtain ⟨a', b', hE2', hU'⟩ := (edgeHas_iff _ _ _ _ _ _).1 hEq2
        obtain ⟨a, b, hE2, ha', hb'⟩ := edgeAt_cluster_some P st hj hE2'
        obtain ⟨haD, hbD⟩ := cluster_label_D hD hj hE2
        apply (edgeHas_iff _ _ _ _ _ _).2
        refine ⟨a, b, hE2, ?_⟩
        rw [← ha', ← hb', ← hx, ← hy] at hU'
        exact UEq_inj_D haD hbD hxD hyD hU'
  · rintro ⟨e, he, hq⟩
    rw [List.any_eq_true] at hq
    obtain ⟨q, hq, hEq⟩ := hq
    unfold labEdges at he
    rw [List.mem_filterMap] at he
    obtain ⟨p, hp, hpe⟩ := he
    obtain ⟨x, y⟩ := e
    have hEq2 : edgeHas P st x y j q = true := hEq
    refine ⟨(shortLab used P.L x, shortLab used P.L y), ?_, ?_⟩
    · unfold labEdges
      rw [List.mem_filterMap]
      refine ⟨p, ?_, ?_⟩
      · rw [tdx_faceLenP_short P hi]
        exact hp
      · have hc := edgeAt_cluster_short (used := used) P st hi (p := p)
        rw [hpe] at hc
        exact hc
    · rw [List.any_eq_true]
      refine ⟨q, ?_, ?_⟩
      · rw [tdx_faceLenP_short P hj]
        exact hq
      · obtain ⟨a, b, hab, hU⟩ := (edgeHas_iff _ _ _ _ _ _).1 hEq2
        apply (edgeHas_iff _ _ _ _ _ _).2
        refine ⟨shortLab used P.L a, shortLab used P.L b, ?_, ?_⟩
        · have hc := edgeAt_cluster_short (used := used) P st hj (p := q)
          rw [hab] at hc
          exact hc
        · unfold UEq at hU ⊢
          rcases hU with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
          · exact Or.inr ⟨by rw [h1], by rw [h2]⟩

/-- **Transfer of `h22Chk`**, when no face index of the witness is `0`. -/
theorem tdx_h22Chk_transfer (P : Pair) (st : State) (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true)
    {m : ℕ} {idx : List ℕ} (hidx : ∀ i ∈ idx, i ≠ 0)
    (h : h22Chk (shortPair used P) (shortState used P.L st) m idx = true) :
    h22Chk P st m idx = true := by
  have hlen : idx.map (faceLenP (shortPair used P)) = idx.map (faceLenP P) :=
    List.map_congr_left (fun i hi => tdx_faceLenP_short P (hidx i hi))
  have hget : ∀ a, a < idx.length → idx.getD a 0 ≠ 0 := by
    intro a ha
    apply hidx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
    exact List.getElem_mem ha
  unfold h22Chk at h ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hmr, hne⟩, hsum⟩, hdone⟩, hdist⟩, htr⟩ := h
  rw [hlen] at hsum
  have hdone' : (idx.all fun i => faceDone P st i) = true := by
    rw [List.all_eq_true] at hdone ⊢
    intro i hi
    exact tdx_faceDone_transfer P st (hidx i hi) (hdone i hi)
  have hdist' : ((List.range idx.length).all fun a => (List.range idx.length).all fun b =>
      decide (¬ a < b) || notSub P st (idx.getD a 0) (idx.getD b 0)) = true := by
    rw [List.all_eq_true] at hdist ⊢
    intro a ha
    have h1 := hdist a ha
    rw [List.all_eq_true] at h1 ⊢
    intro b hb
    have h2 := h1 b hb
    rw [Bool.or_eq_true] at h2 ⊢
    rcases h2 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (tdx_notSub_transfer P st (hget a (List.mem_range.1 ha))
        (hget b (List.mem_range.1 hb)) h2)
  have htr' : ((List.range idx.length).all fun t => decide (¬ 1 ≤ t) ||
      (((List.range t).filter (fun s => sharesEdge P st (idx.getD t 0) (idx.getD s 0))).length ==
        1)) = true := by
    rw [List.all_eq_true] at htr ⊢
    intro t ht
    have hf : (List.range t).filter (fun s => sharesEdge (shortPair used P) (shortState used P.L st)
        (idx.getD t 0) (idx.getD s 0)) =
        (List.range t).filter (fun s => sharesEdge P st (idx.getD t 0) (idx.getD s 0)) := by
      apply List.filter_congr
      intro s hs
      have hs' := List.mem_range.1 hs
      have ht' := List.mem_range.1 ht
      exact tdx_sharesEdge_short P st hD (hget t ht') (hget s (by omega))
    have h1 := htr t ht
    rw [hf] at h1
    exact h1
  rw [hmr, hne, hsum, hdone', hdist', htr'] <;> rfl

#print axioms tdx_subChk1_transfer
#print axioms tdx_sharesEdge_short
#print axioms tdx_h22Chk_transfer

end Erdos64.Planar.HK.S3.Tree.Shorten
