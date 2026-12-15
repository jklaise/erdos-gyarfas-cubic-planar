/-
Erdős Problem 64 for cubic planar graphs: pairs at a face length for keys other than 27, link attribution with
the pairs of one key, and the end windows at a general face length (agent L72, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.S14Key1112
public import Erdos64.Planar.Top.S14Tab
public import Erdos64.Planar.HK.S3.CtcContactAll
public import Erdos64.Planar.Top.L72Exc

/-!
# Pairs, attribution and end windows at a general face length

* `pairsB`: every pair of `cnsSetB` (all sorted key pairs except `(27, 27)`) holds at every face length
  (`ctc_unprovedOK27_all`, `cns_setB_ok`). `hcovB`: for a key `kc ≠ 27` every pair `(kc, k')` is in `cnsSetB`.
* `link_attr_k`: S1315's `link_attr` with the pair condition only for the pairs `(kc, k')` of the key `kc` of `c`
  (the proof of `link_attr` uses no other pair).
* Local facts at a general length `n = |f|` (copies of S14's facts at 14): the dart before the path
  (`fdart_pre`, `nbr_pre`, `face_pre`, `phi0_pre`) and the own amounts (`own_zero`, `own_succ`).
* End windows at a general length (copies of S14's windows at 14, with `n` in place of 14): `endX3_start`,
  `endX3_end` (no 3-face), `endX5_start`, `endX5_end` (no 5-face), `w1_startN`, `w1_endN` (W1: no 6-face next to
  an end 3-row), `w2_startN`, `w2_endN` (W2: no 9-face next to an end 3-row followed by a 6-row).
The end faces are `X0 = nbr c.d₀ (|f| - 1)` (before the path) and `Xk = nbr c.d₀ (|P| - 1)` (after the path).
-/

@[expose] public section

namespace Erdos64.Planar.Top.L72

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Pairs for keys other than 27 -/

/-- Every pair of `cnsSetB` holds at every face length (PROVED: CTC production and the proved families). -/
theorem pairsB (H : HK.HKData G) (n : ℕ) : ∀ p ∈ Tree.cnsSetB, TdxPairAt H n p.1 p.2 :=
  fun p hp => tdxPairAt_of_ok H (Tree.cns_setB_ok H n (Tree.ctc_unprovedOK27_all H n) p hp) le_rfl

theorem sortB (kc k' : ℕ) (h1 : 1 ≤ kc) (h36 : kc ≤ 36) (h27 : kc ≠ 27) (h1' : 1 ≤ k') (h36' : k' ≤ 36) :
    Tree.cnsSort kc k' ∈ Tree.cnsSetB := by
  unfold Tree.cnsSort Tree.cnsSetB
  split_ifs with h
  · simp only [Set.mem_setOf_eq, ne_eq, Prod.mk.injEq, not_and]
    exact ⟨h1, h, h36', fun e => absurd e h27⟩
  · simp only [Set.mem_setOf_eq, ne_eq, Prod.mk.injEq, not_and]
    exact ⟨h1', by omega, h36, fun _ e => absurd e h27⟩

/-- For a key other than `27`, every pair `(kc, k')` is in `cnsSetB`. -/
theorem hcovB {H : HK.HKData G} {f : H.ρ.Face} (kc : ℕ) (h1 : 1 ≤ kc) (h36 : kc ≤ 36) (h27 : kc ≠ 27) :
    ∀ (c' : Cluster H f) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' → 1 ≤ k' → k' ≤ 36 →
      Tree.cnsSort kc k' ∈ Tree.cnsSetB :=
  fun _ k' _ _ h1' h36' => sortB kc k' h1 h36 h27 h1' h36'

/-! ### Link attribution with the pairs of one key -/

/-- **Link attribution** (`S1315.link_attr` with the pair condition for the key of `c` only). -/
theorem link_attr_k (H : HK.HKData G) (n : ℕ) (h4 : 4 ≤ n) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairAt H n p.1 p.2) {f : H.ρ.Face} (hL : H.ρ.faceLen f = n)
    (c : Cluster H f) (hc : c ∈ PiF H f) (kc : ℕ) (mc : Bool) (hT : c.T = Tree.tdxKeyT kc mc)
    (hcov : ∀ (c' : Cluster H f) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' → 1 ≤ k' → k' ≤ 36 →
      Tree.cnsSort kc k' ∈ S)
    (i : ℕ) (hi : i < c.T.path.length) (hx : lnk H (H.ρ.spoke c.d₀ i).symm ≠ 0) :
    H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke c.d₀ i).symm)) ∈ c.faceSet := by
  have hdf : H.ρ.face (H.ρ.fdart c.d₀ i) = f := (H.ρ.face_fdart c.d₀ i).trans c.face_d₀
  obtain ⟨c', hc', hs, hu⟩ := S1315.link_sender H (H.ρ.fdart c.d₀ i) hdf (by omega) hx
  have hx0 : (H.ρ.fdart c.d₀ i).fst ∈ c.pathVerts := S12.fvert_mem_pathVerts c i hi
  obtain ⟨k', hk1', hk36', m', hT'⟩ := Tree.tdx_type_cases c'.T c'.mem
  have hfs := brg_bridge_S H n S hS hL c c' hc hc' _ hx0 hu kc k' mc m' hT hT'
    (hcov c' k' m' hT' hk1' hk36')
  rw [hfs]
  exact hs

/-! ### Local facts at a general face length -/

/-- The darts of `f` read from the dart before the path. -/
theorem fdart_pre {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (hn : 1 ≤ H.ρ.faceLen F) (k : ℕ) :
    H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)) (k + 1) = H.ρ.fdart c.d₀ k := by
  rw [S12.fdart_fdart', show k + 1 + (H.ρ.faceLen F - 1) = k + H.ρ.faceLen (H.ρ.face c.d₀) by
    rw [c.face_d₀]; omega, H.ρ.fdart_add_faceLen]

theorem nbr_pre {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (hn : 1 ≤ H.ρ.faceLen F) (k : ℕ) :
    H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)) (k + 1) = H.ρ.nbr c.d₀ k := by
  show H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)) (k + 1)).symm =
    H.ρ.face (H.ρ.fdart c.d₀ k).symm
  rw [fdart_pre c hn k]

theorem face_pre {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) :
    H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)) = F :=
  (H.ρ.face_fdart c.d₀ _).trans c.face_d₀

/-- The first path vertex of `c` is the head of the dart of `f` before the path. -/
theorem phi0_pre {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (hn : 1 ≤ H.ρ.faceLen F)
    (hp : 0 < c.T.path.length) : c.φ (c.T.path.get ⟨0, hp⟩) = (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)).snd := by
  rw [c.path_eq ⟨0, hp⟩, H.ρ.snd_fdart]
  apply (fvert_eq_iff_mod H c.d₀ _ (H.ρ.faceLen F - 1 + 1)).2
  rw [c.face_d₀, Nat.sub_add_cancel hn, Nat.mod_self]
  simp

/-- The own amount at the path vertex `j + 1`. -/
theorem own_succ {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (j : ℕ) :
    ∃ r : Prop, ownAmt H (H.ρ.fdart c.d₀ (j + 1)) =
      ownVal (H.ρ.faceLen F) (H.ρ.faceLen (H.ρ.nbr c.d₀ (j + 1))) (H.ρ.faceLen (H.ρ.nbr c.d₀ j)) r :=
  ⟨R14b H (H.ρ.fvert c.d₀ (j + 1)), by rw [S12.ownAmt_succ, c.face_d₀]⟩

/-- The own amount at the first path vertex. -/
theorem own_zero {H : HK.HKData G} {F : H.ρ.Face} (c : Cluster H F) (hn : 1 ≤ H.ρ.faceLen F) :
    ∃ r : Prop, ownAmt H (H.ρ.fdart c.d₀ 0) =
      ownVal (H.ρ.faceLen F) (H.ρ.faceLen (H.ρ.nbr c.d₀ 0))
        (H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen F - 1))) r :=
  ⟨R14b H (H.ρ.fvert (H.ρ.fdart c.d₀ (H.ρ.faceLen F - 1)) (0 + 1)), by
    rw [← fdart_pre c hn 0, S12.ownAmt_succ, face_pre c, nbr_pre c hn 0]
    rfl⟩

/-! ### End windows at a general face length -/

/-- **No 3-face before the path** (`endX_ne3` at the dart before the path). -/
theorem endX3_start (H : HK.HKData G) (n : ℕ) (h4 : 4 ≤ n) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairAt H n p.1 p.2) {f : H.ρ.Face} (hL : H.ρ.faceLen f = n)
    (c : Cluster H f) (hc : c ∈ PiF H f) (kc : ℕ) (mc : Bool) (hT : c.T = Tree.tdxKeyT kc mc)
    (hcov : ∀ (c' : Cluster H f) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' → 1 ≤ k' → k' ≤ 36 →
      Tree.cnsSort kc k' ∈ S)
    (hp : 1 ≤ c.T.path.length) (hno : S14.no3B c.T (c.T.path.get ⟨0, by omega⟩) = true) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) ≠ 3 := by
  have hdf : H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) = f := face_pre c
  have hj : c.φ (c.T.path.get ⟨0, by omega⟩) = (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).fst ∨
      c.φ (c.T.path.get ⟨0, by omega⟩) = (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).snd :=
    Or.inr (phi0_pre c (by omega) (by omega))
  exact S14.endX_ne3 H n h4 S hS hL c hc kc mc hT hcov _ hdf ⟨0, by omega⟩ hj hno

/-- **No 3-face after the path.** -/
theorem endX3_end (H : HK.HKData G) (n : ℕ) (h4 : 4 ≤ n) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairAt H n p.1 p.2) {f : H.ρ.Face} (hL : H.ρ.faceLen f = n)
    (c : Cluster H f) (hc : c ∈ PiF H f) (kc : ℕ) (mc : Bool) (hT : c.T = Tree.tdxKeyT kc mc)
    (hcov : ∀ (c' : Cluster H f) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' → 1 ≤ k' → k' ≤ 36 →
      Tree.cnsSort kc k' ∈ S)
    (hp : 1 ≤ c.T.path.length)
    (hno : S14.no3B c.T (c.T.path.get ⟨c.T.path.length - 1, by omega⟩) = true) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 3 := by
  have hdf : H.ρ.face (H.ρ.fdart c.d₀ (c.T.path.length - 1)) = f := (H.ρ.face_fdart c.d₀ _).trans c.face_d₀
  have hj : c.φ (c.T.path.get ⟨c.T.path.length - 1, by omega⟩) =
      (H.ρ.fdart c.d₀ (c.T.path.length - 1)).fst ∨
      c.φ (c.T.path.get ⟨c.T.path.length - 1, by omega⟩) = (H.ρ.fdart c.d₀ (c.T.path.length - 1)).snd :=
    Or.inl (c.path_eq _)
  exact S14.endX_ne3 H n h4 S hS hL c hc kc mc hT hcov _ hdf ⟨c.T.path.length - 1, by omega⟩ hj hno

/-- **No 5-face before the path** when no type 5-face passes through the first path vertex. -/
theorem endX5_start (H : HK.HKData G) (n : ℕ) (h4 : 4 ≤ n) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairAt H n p.1 p.2) {f : H.ρ.Face} (hL : H.ρ.faceLen f = n)
    (c : Cluster H f) (hc : c ∈ PiF H f) (kc : ℕ) (mc : Bool) (hT : c.T = Tree.tdxKeyT kc mc)
    (hcov : ∀ (c' : Cluster H f) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' → 1 ≤ k' → k' ≤ 36 →
      Tree.cnsSort kc k' ∈ S)
    (hp : 1 ≤ c.T.path.length) (hno : S14.noLenB c.T 5 (c.T.path.get ⟨0, by omega⟩) = true) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) ≠ 5 := by
  intro h5
  have hdf : H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) = f := face_pre c
  have h0 := phi0_pre c (by omega) (show 0 < c.T.path.length by omega)
  have hv : (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).fst ∈ c.pathVerts ∨
      (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).snd ∈ c.pathVerts := by
    right
    rw [← h0]
    exact List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩
  have hX := S14.face35_attr H n h4 S hS hL c hc kc mc hT hcov _ hdf (Or.inr h5) hv
  have hin : c.φ (c.T.path.get ⟨0, by omega⟩) ∈ H.ρ.faceVerts (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) := by
    rw [h0]
    exact H.ρ.fst_mem_faceVerts (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm
  exact S14.in_faceSet_absurd c (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) hX _ hin (by rw [h5]; exact hno)

/-- **No 5-face after the path** when no type 5-face passes through the last path vertex. -/
theorem endX5_end (H : HK.HKData G) (n : ℕ) (h4 : 4 ≤ n) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairAt H n p.1 p.2) {f : H.ρ.Face} (hL : H.ρ.faceLen f = n)
    (c : Cluster H f) (hc : c ∈ PiF H f) (kc : ℕ) (mc : Bool) (hT : c.T = Tree.tdxKeyT kc mc)
    (hcov : ∀ (c' : Cluster H f) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' → 1 ≤ k' → k' ≤ 36 →
      Tree.cnsSort kc k' ∈ S)
    (hp : 1 ≤ c.T.path.length)
    (hno : S14.noLenB c.T 5 (c.T.path.get ⟨c.T.path.length - 1, by omega⟩) = true) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 5 := by
  intro h5
  have hdf : H.ρ.face (H.ρ.fdart c.d₀ (c.T.path.length - 1)) = f := (H.ρ.face_fdart c.d₀ _).trans c.face_d₀
  have hv : (H.ρ.fdart c.d₀ (c.T.path.length - 1)).fst ∈ c.pathVerts ∨
      (H.ρ.fdart c.d₀ (c.T.path.length - 1)).snd ∈ c.pathVerts :=
    Or.inl (S12.fvert_mem_pathVerts c _ (by omega))
  have hX := S14.face35_attr H n h4 S hS hL c hc kc mc hT hcov _ hdf (Or.inr h5) hv
  have hin : c.φ (c.T.path.get ⟨c.T.path.length - 1, by omega⟩) ∈
      H.ρ.faceVerts (H.ρ.nbr c.d₀ (c.T.path.length - 1)) := by
    rw [c.path_eq ⟨c.T.path.length - 1, by omega⟩]
    exact H.ρ.snd_mem_faceVerts (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm
  exact S14.in_faceSet_absurd c (H.ρ.nbr c.d₀ (c.T.path.length - 1)) hX _ hin (by rw [h5]; exact hno)

/-- **W1 at the start of the path** (a general length). -/
theorem w1_startN (H : HK.HKData G) (n : ℕ) (h4 : 4 ≤ n) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairAt H n p.1 p.2) {f : H.ρ.Face} (hL : H.ρ.faceLen f = n)
    (c : Cluster H f) (hc : c ∈ PiF H f) (kc : ℕ) (mc : Bool) (hT : c.T = Tree.tdxKeyT kc mc)
    (hcov : ∀ (c' : Cluster H f) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' → 1 ≤ k' → k' ≤ 36 →
      Tree.cnsSort kc k' ∈ S)
    (hp : 2 ≤ c.T.path.length) (h3 : H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 3)
    (hno6 : S14.noLenB c.T 6 (c.T.path.get ⟨0, by omega⟩) = true) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) ≠ 6 := by
  intro h6
  have hn1 : 1 ≤ H.ρ.faceLen f := by omega
  have e0 : H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) = f := face_pre c
  have hn0 : H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) 0 = H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) := rfl
  have hnx : H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) 1 = H.ρ.nbr c.d₀ 0 := nbr_pre c hn1 0
  obtain ⟨c1, hX1, hT1⟩ := S14.exists_cluster_six_three H (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1))
    (by rw [hn0]; exact h6) (by rw [hnx]; exact h3)
  obtain ⟨c2, hfs⟩ := S14.cluster_transport e0 c1
  rw [hn0] at hX1
  rw [hnx] at hT1
  have hsub := S14.attr_via H n h4 S hS hL c hc kc mc hT hcov c2 (H.ρ.fdart c.d₀ 0)
    ((H.ρ.face_fdart c.d₀ 0).trans c.face_d₀) (by rw [hfs]; exact hT1) (Or.inl h3)
    (Or.inl (S12.fvert_mem_pathVerts c 0 (by omega)))
  have hX : H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) ∈ c.faceSet := hsub (by rw [hfs]; exact hX1)
  have hin : c.φ (c.T.path.get ⟨0, by omega⟩) ∈ H.ρ.faceVerts (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) := by
    rw [phi0_pre c hn1 (by omega)]
    exact H.ρ.fst_mem_faceVerts (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm
  exact S14.in_faceSet_absurd c _ hX _ hin (by rw [h6]; exact hno6)

/-- **W1 at the end of the path** (a general length). -/
theorem w1_endN (H : HK.HKData G) (n : ℕ) (h4 : 4 ≤ n) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairAt H n p.1 p.2) {f : H.ρ.Face} (hL : H.ρ.faceLen f = n)
    (c : Cluster H f) (hc : c ∈ PiF H f) (kc : ℕ) (mc : Bool) (hT : c.T = Tree.tdxKeyT kc mc)
    (hcov : ∀ (c' : Cluster H f) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' → 1 ≤ k' → k' ≤ 36 →
      Tree.cnsSort kc k' ∈ S)
    (hp : 2 ≤ c.T.path.length) (h3 : H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 2)) = 3)
    (hno6 : S14.noLenB c.T 6 (c.T.path.get ⟨c.T.path.length - 1, by omega⟩) = true) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 6 := by
  intro h6
  set D := H.ρ.fdart c.d₀ (c.T.path.length - 2) with hD
  have e0 : H.ρ.face D = f := (H.ρ.face_fdart c.d₀ _).trans c.face_d₀
  have hn0 : H.ρ.nbr D 0 = H.ρ.nbr c.d₀ (c.T.path.length - 2) := rfl
  have hn1 : H.ρ.nbr D 1 = H.ρ.nbr c.d₀ (c.T.path.length - 1) := by
    show H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ (c.T.path.length - 2)) 1).symm =
      H.ρ.face (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm
    rw [S12.fdart_fdart', show 1 + (c.T.path.length - 2) = c.T.path.length - 1 by omega]
  obtain ⟨c1, hT1, hX1⟩ := S14.exists_cluster_three_six H D (by rw [hn0]; exact h3) (by rw [hn1]; exact h6)
  obtain ⟨c2, hfs⟩ := S14.cluster_transport e0 c1
  rw [hn0] at hT1
  rw [hn1] at hX1
  have hsub := S14.attr_via H n h4 S hS hL c hc kc mc hT hcov c2 D e0 (by rw [hfs]; exact hT1)
    (Or.inl h3) (Or.inl (S12.fvert_mem_pathVerts c _ (by omega)))
  have hX : H.ρ.nbr c.d₀ (c.T.path.length - 1) ∈ c.faceSet := hsub (by rw [hfs]; exact hX1)
  have hin : c.φ (c.T.path.get ⟨c.T.path.length - 1, by omega⟩) ∈
      H.ρ.faceVerts (H.ρ.nbr c.d₀ (c.T.path.length - 1)) := by
    rw [c.path_eq ⟨c.T.path.length - 1, by omega⟩]
    exact H.ρ.snd_mem_faceVerts (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm
  exact S14.in_faceSet_absurd c _ hX _ hin (by rw [h6]; exact hno6)

/-- **W2 at the start of the path** (a general length). -/
theorem w2_startN (H : HK.HKData G) (n : ℕ) (h4 : 4 ≤ n) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairAt H n p.1 p.2) {f : H.ρ.Face} (hL : H.ρ.faceLen f = n)
    (c : Cluster H f) (hc : c ∈ PiF H f) (kc : ℕ) (mc : Bool) (hT : c.T = Tree.tdxKeyT kc mc)
    (hcov : ∀ (c' : Cluster H f) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' → 1 ≤ k' → k' ≤ 36 →
      Tree.cnsSort kc k' ∈ S)
    (hp : 3 ≤ c.T.path.length) (h3 : H.ρ.faceLen (H.ρ.nbr c.d₀ 0) = 3) (h6 : H.ρ.faceLen (H.ρ.nbr c.d₀ 1) = 6)
    (hno9 : S14.noLenB c.T 9 (c.T.path.get ⟨0, by omega⟩) = true) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) ≠ 9 := by
  intro h9
  have hn1 : 1 ≤ H.ρ.faceLen f := by omega
  have e0 : H.ρ.face (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) = f := face_pre c
  have hn0 : H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) 0 = H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) := rfl
  have hnx : H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) 1 = H.ρ.nbr c.d₀ 0 := nbr_pre c hn1 0
  have hn2 : H.ρ.nbr (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)) 2 = H.ρ.nbr c.d₀ 1 := nbr_pre c hn1 1
  obtain ⟨c1, hX1, hT1, -⟩ := S14.exists_cluster_nine_three_six H (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1))
    (by rw [e0]; omega) (by rw [hn0]; exact h9) (by rw [hnx]; exact h3) (by rw [hn2]; exact h6)
  obtain ⟨c2, hfs⟩ := S14.cluster_transport e0 c1
  rw [hn0] at hX1
  rw [hnx] at hT1
  have hsub := S14.attr_via H n h4 S hS hL c hc kc mc hT hcov c2 (H.ρ.fdart c.d₀ 0)
    ((H.ρ.face_fdart c.d₀ 0).trans c.face_d₀) (by rw [hfs]; exact hT1) (Or.inl h3)
    (Or.inl (S12.fvert_mem_pathVerts c 0 (by omega)))
  have hX : H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1) ∈ c.faceSet := hsub (by rw [hfs]; exact hX1)
  have hin : c.φ (c.T.path.get ⟨0, by omega⟩) ∈ H.ρ.faceVerts (H.ρ.nbr c.d₀ (H.ρ.faceLen f - 1)) := by
    rw [phi0_pre c hn1 (by omega)]
    exact H.ρ.fst_mem_faceVerts (H.ρ.fdart c.d₀ (H.ρ.faceLen f - 1)).symm
  exact S14.in_faceSet_absurd c _ hX _ hin (by rw [h9]; exact hno9)

/-- **W2 at the end of the path** (a general length). -/
theorem w2_endN (H : HK.HKData G) (n : ℕ) (h4 : 4 ≤ n) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairAt H n p.1 p.2) {f : H.ρ.Face} (hL : H.ρ.faceLen f = n)
    (c : Cluster H f) (hc : c ∈ PiF H f) (kc : ℕ) (mc : Bool) (hT : c.T = Tree.tdxKeyT kc mc)
    (hcov : ∀ (c' : Cluster H f) (k' : ℕ) (m' : Bool), c'.T = Tree.tdxKeyT k' m' → 1 ≤ k' → k' ≤ 36 →
      Tree.cnsSort kc k' ∈ S)
    (hp : 3 ≤ c.T.path.length) (h6 : H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 3)) = 6)
    (h3 : H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 2)) = 3)
    (hno9 : S14.noLenB c.T 9 (c.T.path.get ⟨c.T.path.length - 1, by omega⟩) = true) :
    H.ρ.faceLen (H.ρ.nbr c.d₀ (c.T.path.length - 1)) ≠ 9 := by
  intro h9
  have e0 : H.ρ.face (H.ρ.fdart c.d₀ (c.T.path.length - 3)) = f := (H.ρ.face_fdart c.d₀ _).trans c.face_d₀
  have hn0 : H.ρ.nbr (H.ρ.fdart c.d₀ (c.T.path.length - 3)) 0 = H.ρ.nbr c.d₀ (c.T.path.length - 3) := rfl
  have hn1 : H.ρ.nbr (H.ρ.fdart c.d₀ (c.T.path.length - 3)) 1 = H.ρ.nbr c.d₀ (c.T.path.length - 2) := by
    show H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ (c.T.path.length - 3)) 1).symm =
      H.ρ.face (H.ρ.fdart c.d₀ (c.T.path.length - 2)).symm
    rw [S12.fdart_fdart', show 1 + (c.T.path.length - 3) = c.T.path.length - 2 by omega]
  have hn2 : H.ρ.nbr (H.ρ.fdart c.d₀ (c.T.path.length - 3)) 2 = H.ρ.nbr c.d₀ (c.T.path.length - 1) := by
    show H.ρ.face (H.ρ.fdart (H.ρ.fdart c.d₀ (c.T.path.length - 3)) 2).symm =
      H.ρ.face (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm
    rw [S12.fdart_fdart', show 2 + (c.T.path.length - 3) = c.T.path.length - 1 by omega]
  have hf4 : 4 ≤ H.ρ.faceLen (H.ρ.face (H.ρ.fdart c.d₀ (c.T.path.length - 3))) := by rw [e0, hL]; omega
  obtain ⟨c1, -, hT1, hX1⟩ := S14.exists_cluster_six_three_nine H (H.ρ.fdart c.d₀ (c.T.path.length - 3)) hf4
    (by rw [hn0]; exact h6) (by rw [hn1]; exact h3) (by rw [hn2]; exact h9)
  obtain ⟨c2, hfs⟩ := S14.cluster_transport e0 c1
  rw [hn1] at hT1
  rw [hn2] at hX1
  have hsub := S14.attr_via H n h4 S hS hL c hc kc mc hT hcov c2 (H.ρ.fdart c.d₀ (c.T.path.length - 2))
    ((H.ρ.face_fdart c.d₀ _).trans c.face_d₀) (by rw [hfs]; exact hT1) (Or.inl h3)
    (Or.inl (S12.fvert_mem_pathVerts c _ (by omega)))
  have hX : H.ρ.nbr c.d₀ (c.T.path.length - 1) ∈ c.faceSet := hsub (by rw [hfs]; exact hX1)
  have hin : c.φ (c.T.path.get ⟨c.T.path.length - 1, by omega⟩) ∈
      H.ρ.faceVerts (H.ρ.nbr c.d₀ (c.T.path.length - 1)) := by
    rw [c.path_eq ⟨c.T.path.length - 1, by omega⟩]
    exact H.ρ.snd_mem_faceVerts (H.ρ.fdart c.d₀ (c.T.path.length - 1)).symm
  exact S14.in_faceSet_absurd c _ hX _ hin (by rw [h9]; exact hno9)

end Erdos64.Planar.Top.L72

end

#print axioms Erdos64.Planar.Top.L72.pairsB
#print axioms Erdos64.Planar.Top.L72.hcovB
#print axioms Erdos64.Planar.Top.L72.link_attr_k
#print axioms Erdos64.Planar.Top.L72.phi0_pre
#print axioms Erdos64.Planar.Top.L72.own_zero
#print axioms Erdos64.Planar.Top.L72.endX3_start
#print axioms Erdos64.Planar.Top.L72.endX5_end
#print axioms Erdos64.Planar.Top.L72.w1_startN
#print axioms Erdos64.Planar.Top.L72.w2_endN
