/-
Erdős Problem 64 for cubic planar graphs: the SUB leaf under shortening (Track TDX, fifth experiment).
-/
module

public import Erdos64.Planar.HK.S3.TdxShortH23
public import Erdos64.Planar.HK.S3.TreeShortenLeaves

/-!
# The SUB leaf under shortening

`tdx_subChk_transfer`: the SUB check `subChk` (`LeafSub.lean`) on the shortened pair and the shortened state
implies the same check, with the same witness, on the real pair and the real state.

The check reads cluster faces only, but it reads f-adjacency through `fEdgeAt` (`TreeCore.lean`): a label edge
`{x, y}` of a cluster face is an f-edge when `x < L` and `y = (x + 1) mod L`. For decided labels this is
preserved by the shortening (`cyc_adj_iff`, `cyc_succ`), so `tdx_fEdgeAt_short_some` gives the real f-edge.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree.Shorten

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3.Tree

variable {used : ℕ → Bool}

/-- The side of a face entry does not change under shortening. -/
theorem tdx_faceEntry_fst_short (P : Pair) (i : ℕ) :
    (faceEntry (shortPair used P) i).map Prod.fst = (faceEntry P i).map Prod.fst := by
  rcases i with _ | n
  · simp [faceEntry, faceList_zero]
  · unfold faceEntry
    rw [faceList_short_succ]

/-- A face entry of a side other than `0` is not face `0`. -/
theorem tdx_ne_zero_of_side {P : Pair} {i s : ℕ} (h : (faceEntry P i).map Prod.fst = some s)
    (hs : s ≠ 0) : i ≠ 0 := by
  intro hi
  subst hi
  simp [faceEntry, faceList_zero] at h
  omega

/-- **`fEdgeAt` under shortening.** A shortened f-edge of a cluster face comes from a real f-edge of the same
face, at a decided used label. -/
theorem tdx_fEdgeAt_short_some (P : Pair) (st : State) (h0 : used 0 = true) (hL : 0 < P.L)
    (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true) {i p k' : ℕ} (hi : i ≠ 0)
    (h : fEdgeAt (shortPair used P) (shortState used P.L st) i p = some k') :
    ∃ k, k < P.L ∧ used k = true ∧ shortLab used P.L k = k' ∧ fEdgeAt P st i p = some k := by
  have hK : 0 < sig used P.L := sig_pos_of_len hL h0
  unfold fEdgeAt at h
  rw [edgeAt_cluster_short P st hi] at h
  rcases hE : edgeAt P st i p with _ | ⟨x, y⟩
  · rw [hE] at h
    simp at h
  · rw [hE] at h
    obtain ⟨hx, hy⟩ := cluster_label_D hD hi hE
    change (if shortLab used P.L x < sig used P.L ∧
          shortLab used P.L y = (shortLab used P.L x + 1) % sig used P.L then some (shortLab used P.L x)
        else if shortLab used P.L y < sig used P.L ∧
          shortLab used P.L x = (shortLab used P.L y + 1) % sig used P.L then some (shortLab used P.L y)
        else none) = some k' at h
    have hreal : fEdgeAt P st i p = (if x < P.L ∧ y = (x + 1) % P.L then some x
        else if y < P.L ∧ x = (y + 1) % P.L then some y else none) := by
      simp only [fEdgeAt, hE]
    -- forward direction for one orientation: a real f-edge is a shortened f-edge
    have fwd : ∀ u v, (u < P.L → used u = true) → (v < P.L → used v = true) →
        u < P.L → v = (u + 1) % P.L →
        shortLab used P.L u < sig used P.L ∧
          shortLab used P.L v = (shortLab used P.L u + 1) % sig used P.L := by
      intro u v hu hv huL hvu
      have hvL : v < P.L := by rw [hvu]; exact Nat.mod_lt _ hL
      refine ⟨(lab_lt_iff hu).2 huL, ?_⟩
      rw [shortLab_of_lt huL, shortLab_of_lt hvL, hvu]
      rw [hvu] at hv
      exact (cyc_succ h0 (hu huL) huL (hv (Nat.mod_lt _ hL)) hL).symm
    -- backward direction for one orientation: a shortened f-edge is a real f-edge
    have bwd : ∀ u v, (u < P.L → used u = true) → (v < P.L → used v = true) →
        shortLab used P.L u < sig used P.L →
        shortLab used P.L v = (shortLab used P.L u + 1) % sig used P.L →
        u < P.L ∧ v = (u + 1) % P.L := by
      intro u v hu hv hus hvs
      have huL : u < P.L := (lab_lt_iff hu).1 hus
      have hvs' : shortLab used P.L v < sig used P.L := by rw [hvs]; exact Nat.mod_lt _ hK
      have hvL : v < P.L := (lab_lt_iff hv).1 hvs'
      refine ⟨huL, ?_⟩
      rw [shortLab_of_lt huL, shortLab_of_lt hvL] at hvs
      exact mod_succ_eq huL hvL ((cyc_adj_iff h0 (hu huL) huL (hv hvL) hvL).1 hvs.symm)
    by_cases hA : shortLab used P.L x < sig used P.L ∧
        shortLab used P.L y = (shortLab used P.L x + 1) % sig used P.L
    · rw [if_pos hA] at h
      obtain ⟨hxL, hyx⟩ := bwd x y hx hy hA.1 hA.2
      refine ⟨x, hxL, hx hxL, Option.some.inj h, ?_⟩
      rw [hreal, if_pos ⟨hxL, hyx⟩]
    · rw [if_neg hA] at h
      by_cases hB : shortLab used P.L y < sig used P.L ∧
          shortLab used P.L x = (shortLab used P.L y + 1) % sig used P.L
      · rw [if_pos hB] at h
        obtain ⟨hyL, hxy⟩ := bwd y x hy hx hB.1 hB.2
        have hnA : ¬ (x < P.L ∧ y = (x + 1) % P.L) := by
          rintro ⟨hxL, hyx⟩
          exact hA (fwd x y hx hy hxL hyx)
        refine ⟨y, hyL, hy hyL, Option.some.inj h, ?_⟩
        rw [hreal, if_neg hnA, if_pos ⟨hyL, hxy⟩]
      · rw [if_neg hB] at h
        exact absurd h (by simp)

/-- **Transfer of `fMatch`.** Two cluster faces that share an f-edge on the shortened pair share it on the real
pair. -/
theorem tdx_fMatch_transfer (P : Pair) (st : State) (h0 : used 0 = true) (hL : 0 < P.L)
    (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true) {i p j q : ℕ} (hi : i ≠ 0) (hj : j ≠ 0)
    (h : fMatch (shortPair used P) (shortState used P.L st) i p j q = true) :
    fMatch P st i p j q = true := by
  unfold fMatch at h ⊢
  rcases h1 : fEdgeAt (shortPair used P) (shortState used P.L st) i p with _ | k1'
  · rw [h1] at h
    simp at h
  rcases h2 : fEdgeAt (shortPair used P) (shortState used P.L st) j q with _ | k2'
  · rw [h1, h2] at h
    simp at h
  rw [h1, h2] at h
  have hk : k1' = k2' := by simpa using h
  obtain ⟨k1, hk1L, hk1u, hk1s, hr1⟩ := tdx_fEdgeAt_short_some P st h0 hL hD hi h1
  obtain ⟨k2, hk2L, hk2u, hk2s, hr2⟩ := tdx_fEdgeAt_short_some P st h0 hL hD hj h2
  have hk12 : k1 = k2 :=
    shortLab_inj_D (L := P.L) (fun _ => hk1u) (fun _ => hk2u) (by rw [hk1s, hk2s, hk])
  rw [hr1, hr2, hk12]
  simp

/-- **Transfer of `faceDone`** for a cluster face. -/
theorem tdx_faceDone_transfer (P : Pair) (st : State) {j : ℕ} (hj : j ≠ 0)
    (h : faceDone (shortPair used P) (shortState used P.L st) j = true) :
    faceDone P st j = true := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  unfold faceDone faceEntry at h ⊢
  rw [faceList_short_succ] at h
  cases hfc : (faceList P)[n + 1]? with
  | none =>
    rw [hfc] at h
    simp at h
  | some fc =>
    obtain ⟨s, F⟩ := fc
    have hs : s ≠ 0 := faceList_side_ne0 hfc
    rw [hfc] at h
    change ((labFace (shortState used P.L st) (s, F)).all (fun o => o.isSome)) = true at h
    change ((labFace st (s, F)).all (fun o => o.isSome)) = true
    rw [labFace_shortState P.L st hs F] at h
    rw [List.all_eq_true] at h ⊢
    intro o ho
    have h2 := h (o.map (shortLab used P.L)) (List.mem_map.2 ⟨o, ho, rfl⟩)
    cases o with
    | none => simp at h2
    | some a => rfl

/-- **Transfer of `notSub`** for two cluster faces. -/
theorem tdx_notSub_transfer (P : Pair) (st : State) {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0)
    (h : notSub (shortPair used P) (shortState used P.L st) i j = true) :
    notSub P st i j = true := by
  unfold notSub at h ⊢
  rw [List.any_eq_true] at h ⊢
  obtain ⟨e', he', hno⟩ := h
  unfold labEdges at he'
  rw [List.mem_filterMap] at he'
  obtain ⟨p, hp, hpe⟩ := he'
  obtain ⟨x', y'⟩ := e'
  obtain ⟨x, y, hE, hx, hy⟩ := edgeAt_cluster_some P st hi hpe
  refine ⟨(x, y), ?_, ?_⟩
  · unfold labEdges
    rw [List.mem_filterMap]
    refine ⟨p, ?_, hE⟩
    rw [tdx_faceLenP_short P hi] at hp
    exact hp
  · show (!(List.range (faceLenP P j)).any (fun q => edgeHas P st x y j q)) = true
    cases hany : (List.range (faceLenP P j)).any (fun q => edgeHas P st x y j q) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨q, hq, hEq⟩ := List.any_eq_true.1 hany
      have hq' : q ∈ List.range (faceLenP (shortPair used P) j) := by
        rw [tdx_faceLenP_short P hj]
        exact hq
      have hEq' : edgeHas (shortPair used P) (shortState used P.L st) x' y' j q = true := by
        obtain ⟨a, b, hab, hU⟩ := (edgeHas_iff _ _ _ _ _ _).1 hEq
        apply (edgeHas_iff _ _ _ _ _ _).2
        refine ⟨shortLab used P.L a, shortLab used P.L b, ?_, ?_⟩
        · have hc := edgeAt_cluster_short (used := used) P st hj (p := q)
          rw [hab] at hc
          exact hc
        · rw [← hx, ← hy]
          unfold UEq at hU ⊢
          rcases hU with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
          · exact Or.inr ⟨by rw [h1], by rw [h2]⟩
      have hall : (List.range (faceLenP (shortPair used P) j)).any
          (fun q => edgeHas (shortPair used P) (shortState used P.L st) (x', y').1 (x', y').2 j q) =
          true := List.any_eq_true.2 ⟨q, hq', hEq'⟩
      rw [hall] at hno
      exact absurd hno (by decide)

/-- **Transfer of `subChk`.** The SUB check on the shortened pair gives the SUB check, with the same witness,
on the real pair. -/
theorem tdx_subChk_transfer (P : Pair) (st : State) (h0 : used 0 = true) (hL : 0 < P.L)
    (hD : ∀ e ∈ st, e.2 < P.L → used e.2 = true) {cov : List (ℕ × ℕ × ℕ × ℕ)} {i0 : ℕ}
    (h : subChk (shortPair used P) (shortState used P.L st) cov i0 = true) :
    subChk P st cov i0 = true := by
  unfold subChk at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨⟨⟨hcov, hall⟩, hi0⟩, hrest⟩ := h
  rw [tdx_faceEntry_fst_short] at hi0
  have hi0ne : i0 ≠ 0 := tdx_ne_zero_of_side hi0 (by decide)
  refine ⟨⟨⟨hcov, ?_⟩, hi0⟩, ?_⟩
  · intro t ht
    obtain ⟨⟨hs2, hs1⟩, hm⟩ := hall t ht
    rw [tdx_faceEntry_fst_short] at hs2 hs1
    have ht1 : t.1 ≠ 0 := tdx_ne_zero_of_side hs2 (by decide)
    have ht21 : t.2.1 ≠ 0 := tdx_ne_zero_of_side hs1 (by decide)
    exact ⟨⟨hs2, hs1⟩, tdx_fMatch_transfer P st h0 hL hD ht21 ht1 hm⟩
  · intro k hk
    obtain ⟨hdone, hns⟩ := hrest k hk
    have hne : k + (shortPair used P).faces1.length + 1 ≠ 0 := by omega
    exact ⟨tdx_faceDone_transfer P st hne hdone, tdx_notSub_transfer P st hi0ne hne hns⟩

#print axioms tdx_subChk_transfer

end Erdos64.Planar.HK.S3.Tree.Shorten
