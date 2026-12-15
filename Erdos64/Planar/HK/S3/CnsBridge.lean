/-
Erdős Problem 64 for cubic planar graphs: the bridge from the pair table of [HK] 3.4(1) to the
disjointness input, for a set `S` of key pairs (agent CNS).
-/
module

public import Erdos64.Planar.HK.S3.TdxBridge
public import Erdos64.Planar.HK.S3.TdxZFamily
public import Mathlib.Data.List.Sort

/-!
# The S-bridge

`tdx_bridge` (`TdxBridge.lean`) needs `TdxPairOK` for every sorted key pair `k1 ≤ k2 ≤ 36`. The
family `tdx_family_proved` (`TdxZFamily.lean`) gives it for the 402 pairs of `tdxFamPairs` only. This
file proves the bridge for any set `S` of sorted key pairs, and isolates the other pairs as a named
hypothesis.

* `cnsSort k k'`: the sorted pair of two keys.
* `cns_bridge_pair`: one pair `TdxPairOK H Lmin k k'` gives equal face sets for two clusters of `Π_f`
  with keys `k`, `k'` and a common path vertex.
* `cns_bridge_S`: the S-bridge. If `TdxPairOK` holds for every pair of `S`, two clusters of `Π_f`
  with a common path vertex and with sorted keys in `S` have equal face sets.
* `CnsUncovAbsent S R`: the named hypothesis for the uncovered pairs: two distinct clusters of `R`
  with a common path vertex never have a sorted key pair outside `S`.
* `cns_disjoint_S`: the consumer form. For `R ⊆ Π_f` with one cluster for each face set, and under
  `CnsUncovAbsent S R`, distinct clusters of `R` have no common path vertex.
* `cns_bridge_reps_S`, `cns_bridge_reps_fam`: such an `R` exists and meets every face set of `Π_f`.
* `cns_disjoint_fam`: the instance `S = tdxFamPairs` with `tdx_family_proved`.
* `cns_famPairs_nodup`, `cns_famPairs_range`, `cns_famPairs_rows`, `cns_famPairs_open`: facts on
  `tdxFamPairs` (`decide +kernel`).
* Route A: `CnsUnprovedOK` (the pairs outside `tdxFamPairs` as one named `Prop`),
  `cns_hFam_of_unproved` (the full family of `tdx_bridge`), `cns_disjoint_A`, `cns_bridge_reps_A`.
* Route B: `CnsUnprovedOK27` (the same without `(27, 27)`), `CnsNo2727`, `cns_disjoint_B`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The sorted pair of two keys. -/
def cnsSort (k k' : ℕ) : ℕ × ℕ := if k ≤ k' then (k, k') else (k', k)

theorem cnsSort_of_le {k k' : ℕ} (h : k ≤ k') : cnsSort k k' = (k, k') := by
  unfold cnsSort
  exact if_pos h

theorem cnsSort_of_not_le {k k' : ℕ} (h : ¬ k ≤ k') : cnsSort k k' = (k', k) := by
  unfold cnsSort
  exact if_neg h

/-! ### The bridge for one pair and for a set of pairs -/

/-- **One pair.** `TdxPairOK H Lmin k k'` gives equal face sets for two clusters of `Π_f` with keys `k`
and `k'` (any mirror flags) and a common path vertex, on faces of length at least `Lmin`. -/
theorem cns_bridge_pair (H : HK.HKData G) (Lmin : ℕ) {k k' : ℕ} (hP : TdxPairOK H Lmin k k')
    {f : H.ρ.Face} (hL : Lmin ≤ H.ρ.faceLen f) (c c' : Cluster H f) (m m' : Bool)
    (hT : c.T = tdxKeyT k m) (hT' : c'.T = tdxKeyT k' m') (hc : c ∈ PiF H f)
    (hc' : c' ∈ PiF H f) (hov : ∃ v, v ∈ c.pathVerts ∧ v ∈ c'.pathVerts) :
    c.faceSet = c'.faceSet := by
  obtain ⟨a, ha, hda, hrange⟩ := tdx_overlap_range H c c' hov
  have hT1 : c.T = tdxT1 k (tdxOrient m m') := by rw [tdxT1_orient]; exact hT
  have hT2 : c'.T = tdxT2 k' (tdxOrient m m') := by rw [tdxT2_orient]; exact hT'
  rw [hT1, hT2] at hrange
  exact hP f c c' (tdxOrient m m') (H.ρ.faceLen f) a (tdxOrient_lt m m') hT1 hT2 rfl hL ha
    hrange hda hc hc'

/-- **The S-bridge.** If `TdxPairOK` holds for every pair of `S`, then two clusters of `Π_f` with a
common path vertex, whose keys `k`, `k'` have their sorted pair in `S`, have equal face sets. The
pairs with `k > k'` are reduced to `(k', k)` by exchanging the two clusters. -/
theorem cns_bridge_S (H : HK.HKData G) (Lmin : ℕ) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairOK H Lmin p.1 p.2) {f : H.ρ.Face} (hL : Lmin ≤ H.ρ.faceLen f)
    (c c' : Cluster H f) (hc : c ∈ PiF H f) (hc' : c' ∈ PiF H f) (x : V)
    (hx : x ∈ c.pathVerts) (hx' : x ∈ c'.pathVerts) (k k' : ℕ) (m m' : Bool)
    (hT : c.T = tdxKeyT k m) (hT' : c'.T = tdxKeyT k' m') (hk : cnsSort k k' ∈ S) :
    c.faceSet = c'.faceSet := by
  by_cases h : k ≤ k'
  · have hp : TdxPairOK H Lmin k k' := by
      have h1 := hS _ hk
      rw [cnsSort_of_le h] at h1
      exact h1
    exact cns_bridge_pair H Lmin hp hL c c' m m' hT hT' hc hc' ⟨x, hx, hx'⟩
  · have hp : TdxPairOK H Lmin k' k := by
      have h1 := hS _ hk
      rw [cnsSort_of_not_le h] at h1
      exact h1
    exact (cns_bridge_pair H Lmin hp hL c' c m' m hT' hT hc' hc ⟨x, hx', hx⟩).symm

/-! ### The consumer form with the uncovered pairs as a named hypothesis -/

/-- **The uncovered key pairs, isolated.** Two distinct clusters of `R` with a common path vertex
never have keys `1 ≤ k, k' ≤ 36` whose sorted pair is outside `S`. -/
def CnsUncovAbsent (S : Set (ℕ × ℕ)) {H : HK.HKData G} {f : H.ρ.Face}
    (R : Finset (Cluster H f)) : Prop :=
  ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → (∃ x, x ∈ c.pathVerts ∧ x ∈ c'.pathVerts) →
    ∀ (k k' : ℕ) (m m' : Bool), 1 ≤ k → k ≤ 36 → 1 ≤ k' → k' ≤ 36 →
      c.T = tdxKeyT k m → c'.T = tdxKeyT k' m' → cnsSort k k' ∉ S → False

/-- **The consumer form of the S-bridge.** Let `R ⊆ Π_f` have one cluster for each face set. Under
`CnsUncovAbsent S R`, distinct clusters of `R` have no common path vertex. -/
theorem cns_disjoint_S (H : HK.HKData G) (Lmin : ℕ) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairOK H Lmin p.1 p.2) {f : H.ρ.Face} (hL : Lmin ≤ H.ρ.faceLen f)
    (R : Finset (Cluster H f)) (hR : ∀ c ∈ R, c ∈ PiF H f)
    (hinj : ∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet → c = c')
    (hU : CnsUncovAbsent S R) :
    ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts := by
  classical
  intro c hc c' hc' hne x hx hx'
  obtain ⟨k, hk1, hk36, m, hT⟩ := tdx_type_cases c.T c.mem
  obtain ⟨k', hk1', hk36', m', hT'⟩ := tdx_type_cases c'.T c'.mem
  by_cases hk : cnsSort k k' ∈ S
  · exact hne (hinj c hc c' hc' (cns_bridge_S H Lmin S hS hL c c' (hR c hc) (hR c' hc') x hx hx'
      k k' m m' hT hT' hk))
  · exact hU c hc c' hc' hne ⟨x, hx, hx'⟩ k k' m m' hk1 hk36 hk1' hk36' hT hT' hk

/-- **The consumer form with representatives.** On every face of length at least `Lmin` there is a
family `R ⊆ Π_f` with one cluster for each face set of `Π_f`, meeting every face set of `Π_f`, whose
distinct clusters have no common path vertex as soon as `CnsUncovAbsent S R` holds. -/
theorem cns_bridge_reps_S (H : HK.HKData G) (Lmin : ℕ) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairOK H Lmin p.1 p.2) {f : H.ρ.Face} (hL : Lmin ≤ H.ρ.faceLen f) :
    ∃ R : Finset (Cluster H f), (∀ c ∈ R, c ∈ PiF H f) ∧
      (∀ c ∈ PiF H f, ∃ c' ∈ R, c'.faceSet = c.faceSet) ∧
      (∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet → c = c') ∧
      (CnsUncovAbsent S R → ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) := by
  obtain ⟨R, hR, hcov, hinj⟩ := tdx_exists_reps H f
  exact ⟨R, hR, hcov, hinj, fun hU => cns_disjoint_S H Lmin S hS hL R hR hinj hU⟩

/-! ### The instance of the 402 proved pairs -/

/-- The proved pairs as a set. -/
def cnsFamSet : Set (ℕ × ℕ) := {p | p ∈ tdxFamPairs}

theorem cns_famSet_ok (H : HK.HKData G) (Lmin : ℕ) : ∀ p ∈ cnsFamSet, TdxPairOK H Lmin p.1 p.2 :=
  fun p hp => tdx_family_proved H Lmin p (show p ∈ tdxFamPairs from hp)

/-- **The S-bridge instantiated with `tdx_family_proved`** (the 402 proved pairs, every `Lmin`). -/
theorem cns_disjoint_fam (H : HK.HKData G) (Lmin : ℕ) {f : H.ρ.Face}
    (hL : Lmin ≤ H.ρ.faceLen f) (R : Finset (Cluster H f)) (hR : ∀ c ∈ R, c ∈ PiF H f)
    (hinj : ∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet → c = c')
    (hU : CnsUncovAbsent cnsFamSet R) :
    ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts :=
  cns_disjoint_S H Lmin cnsFamSet (cns_famSet_ok H Lmin) hL R hR hinj hU

/-- **Representatives with the 402 proved pairs.** -/
theorem cns_bridge_reps_fam (H : HK.HKData G) (Lmin : ℕ) {f : H.ρ.Face}
    (hL : Lmin ≤ H.ρ.faceLen f) :
    ∃ R : Finset (Cluster H f), (∀ c ∈ R, c ∈ PiF H f) ∧
      (∀ c ∈ PiF H f, ∃ c' ∈ R, c'.faceSet = c.faceSet) ∧
      (∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet → c = c') ∧
      (CnsUncovAbsent cnsFamSet R →
        ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) :=
  cns_bridge_reps_S H Lmin cnsFamSet (cns_famSet_ok H Lmin) hL

/-- The code of a key pair. It is injective on the pairs whose second key is below `64`. -/
def cnsCode (p : ℕ × ℕ) : ℕ := p.1 * 64 + p.2

/-- The codes of `tdxFamPairs` increase strictly (a linear check). -/
theorem cns_famCodes_chain : (tdxFamPairs.map cnsCode).IsChain (· < ·) := by decide +kernel

/-- `tdxFamPairs` has no repeated pair. -/
theorem cns_famPairs_nodup : tdxFamPairs.Nodup :=
  List.Nodup.of_map cnsCode (List.sortedLT_iff_isChain.2 cns_famCodes_chain).nodup

/-- Every pair of `tdxFamPairs` is sorted, with keys from `1` to `36`. -/
theorem cns_famPairs_range : ∀ p ∈ tdxFamPairs, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 36 := by
  decide +kernel

/-- No pair of `tdxFamPairs` has a contact key (`21` to `27`, `36`). -/
theorem cns_famPairs_rows : ∀ p ∈ tdxFamPairs,
    (p.1 < 21 ∨ (27 < p.1 ∧ p.1 < 36)) ∧ (p.2 < 21 ∨ (27 < p.2 ∧ p.2 < 36)) := by
  decide +kernel

/-- The four open row pairs and `(27, 27)` are not in `tdxFamPairs`. -/
theorem cns_famPairs_open : (11, 11) ∉ tdxFamPairs ∧ (17, 18) ∉ tdxFamPairs ∧
    (17, 19) ∉ tdxFamPairs ∧ (17, 20) ∉ tdxFamPairs ∧ (27, 27) ∉ tdxFamPairs := by
  decide +kernel

/-! ### Route A: the unproved pairs as one named input -/

/-- **Named input (route A).** The per-pair statement for every sorted key pair `1 ≤ k1 ≤ k2 ≤ 36`
outside `tdxFamPairs` (the 264 pairs that are not proved: 260 with a contact key, and `(11, 11)`,
`(17, 18)`, `(17, 19)`, `(17, 20)`; explicit list in `CnsPairList.lean`). -/
def CnsUnprovedOK (H : HK.HKData G) (Lmin : ℕ) : Prop :=
  ∀ k1 k2, 1 ≤ k1 → k1 ≤ k2 → k2 ≤ 36 → (k1, k2) ∉ tdxFamPairs → TdxPairOK H Lmin k1 k2

/-- Route A gives the full family of `tdx_bridge`. -/
theorem cns_hFam_of_unproved (H : HK.HKData G) (Lmin : ℕ) (hU : CnsUnprovedOK H Lmin) :
    ∀ k1 k2, 1 ≤ k1 → k1 ≤ k2 → k2 ≤ 36 → TdxPairOK H Lmin k1 k2 := by
  classical
  intro k1 k2 h1 h12 h2
  by_cases hm : (k1, k2) ∈ tdxFamPairs
  · exact tdx_family_proved H Lmin (k1, k2) hm
  · exact hU k1 k2 h1 h12 h2 hm

/-- The sorted pairs with keys from `1` to `36`. -/
def cnsSetA : Set (ℕ × ℕ) := {p | 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 36}

theorem cns_sort_mem_A {k k' : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 36) (h1' : 1 ≤ k') (h2' : k' ≤ 36) :
    cnsSort k k' ∈ cnsSetA := by
  by_cases h : k ≤ k'
  · rw [cnsSort_of_le h]
    show 1 ≤ k ∧ k ≤ k' ∧ k' ≤ 36
    exact ⟨h1, h, h2'⟩
  · rw [cnsSort_of_not_le h]
    show 1 ≤ k' ∧ k' ≤ k ∧ k ≤ 36
    exact ⟨h1', by omega, h2⟩

theorem cns_setA_ok (H : HK.HKData G) (Lmin : ℕ) (hU : CnsUnprovedOK H Lmin) :
    ∀ p ∈ cnsSetA, TdxPairOK H Lmin p.1 p.2 := by
  intro p hp
  obtain ⟨h1, h12, h2⟩ := hp
  exact cns_hFam_of_unproved H Lmin hU p.1 p.2 h1 h12 h2

/-- With all sorted pairs covered, the uncovered-pair hypothesis holds for every family. -/
theorem cns_uncov_A {H : HK.HKData G} {f : H.ρ.Face} (R : Finset (Cluster H f)) :
    CnsUncovAbsent cnsSetA R :=
  fun _ _ _ _ _ _ _ _ _ _ h1 h2 h1' h2' _ _ hk => hk (cns_sort_mem_A h1 h2 h1' h2')

/-- **Route A, consumer form.** -/
theorem cns_disjoint_A (H : HK.HKData G) (Lmin : ℕ) (hU : CnsUnprovedOK H Lmin) {f : H.ρ.Face}
    (hL : Lmin ≤ H.ρ.faceLen f) (R : Finset (Cluster H f)) (hR : ∀ c ∈ R, c ∈ PiF H f)
    (hinj : ∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet → c = c') :
    ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts :=
  cns_disjoint_S H Lmin cnsSetA (cns_setA_ok H Lmin hU) hL R hR hinj (cns_uncov_A R)

/-- **Route A with representatives** (the form of `tdx_bridge_reps`). -/
theorem cns_bridge_reps_A (H : HK.HKData G) (Lmin : ℕ) (hU : CnsUnprovedOK H Lmin) {f : H.ρ.Face}
    (hL : Lmin ≤ H.ρ.faceLen f) :
    ∃ R : Finset (Cluster H f), (∀ c ∈ R, c ∈ PiF H f) ∧
      (∀ c ∈ PiF H f, ∃ c' ∈ R, c'.faceSet = c.faceSet) ∧
      (∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) :=
  tdx_bridge_reps H Lmin (cns_hFam_of_unproved H Lmin hU) hL

/-! ### Route B: all unproved pairs except `(27, 27)` -/

/-- **Named input (route B).** As `CnsUnprovedOK`, without the pair `(27, 27)` ([HK] 3.4(1) is open
for it in P341; the face bound replaces the second cluster, M27 report sections 4 and 10). -/
def CnsUnprovedOK27 (H : HK.HKData G) (Lmin : ℕ) : Prop :=
  ∀ k1 k2, 1 ≤ k1 → k1 ≤ k2 → k2 ≤ 36 → (k1, k2) ∉ tdxFamPairs → (k1, k2) ≠ (27, 27) →
    TdxPairOK H Lmin k1 k2

/-- The sorted pairs with keys from `1` to `36`, except `(27, 27)`. -/
def cnsSetB : Set (ℕ × ℕ) := {p | 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 36 ∧ p ≠ (27, 27)}

theorem cns_setB_ok (H : HK.HKData G) (Lmin : ℕ) (hU : CnsUnprovedOK27 H Lmin) :
    ∀ p ∈ cnsSetB, TdxPairOK H Lmin p.1 p.2 := by
  classical
  intro p hp
  obtain ⟨h1, h12, h2, hne⟩ := hp
  by_cases hm : (p.1, p.2) ∈ tdxFamPairs
  · exact tdx_family_proved H Lmin (p.1, p.2) hm
  · exact hU p.1 p.2 h1 h12 h2 hm hne

/-- No two distinct clusters of `R` of key `27` (any mirror flags) have a common path vertex. -/
def CnsNo2727 {H : HK.HKData G} {f : H.ρ.Face} (R : Finset (Cluster H f)) : Prop :=
  ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → (∃ x, x ∈ c.pathVerts ∧ x ∈ c'.pathVerts) → ∀ m m' : Bool,
    c.T = tdxKeyT 27 m → c'.T = tdxKeyT 27 m' → False

/-- In route B the only uncovered sorted pair is `(27, 27)`. -/
theorem cns_uncov_of_no2727 {H : HK.HKData G} {f : H.ρ.Face} (R : Finset (Cluster H f))
    (h : CnsNo2727 R) : CnsUncovAbsent cnsSetB R := by
  intro c hc c' hc' hne hov k k' m m' hk1 hk36 hk1' hk36' hT hT' hk
  have h27 : k = 27 ∧ k' = 27 := by
    by_cases hle : k ≤ k'
    · rw [cnsSort_of_le hle] at hk
      by_contra hne'
      apply hk
      show 1 ≤ k ∧ k ≤ k' ∧ k' ≤ 36 ∧ (k, k') ≠ (27, 27)
      exact ⟨hk1, hle, hk36', fun heq => hne' (Prod.mk.inj heq)⟩
    · rw [cnsSort_of_not_le hle] at hk
      by_contra hne'
      apply hk
      show 1 ≤ k' ∧ k' ≤ k ∧ k ≤ 36 ∧ (k', k) ≠ (27, 27)
      exact ⟨hk1', by omega, hk36, fun heq => hne' ⟨(Prod.mk.inj heq).2, (Prod.mk.inj heq).1⟩⟩
  obtain ⟨rfl, rfl⟩ := h27
  exact h c hc c' hc' hne hov m m' hT hT'

/-- **Route B, consumer form.** For `R ⊆ Π_f` with one cluster for each face set and no two
overlapping key-27 clusters, distinct clusters of `R` have no common path vertex. -/
theorem cns_disjoint_B (H : HK.HKData G) (Lmin : ℕ) (hU : CnsUnprovedOK27 H Lmin) {f : H.ρ.Face}
    (hL : Lmin ≤ H.ρ.faceLen f) (R : Finset (Cluster H f)) (hR : ∀ c ∈ R, c ∈ PiF H f)
    (hinj : ∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet → c = c') (h27 : CnsNo2727 R) :
    ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts :=
  cns_disjoint_S H Lmin cnsSetB (cns_setB_ok H Lmin hU) hL R hR hinj (cns_uncov_of_no2727 R h27)

#print axioms cns_bridge_pair
#print axioms cns_bridge_S
#print axioms cns_disjoint_S
#print axioms cns_bridge_reps_S
#print axioms cns_disjoint_fam
#print axioms cns_bridge_reps_fam
#print axioms cns_famCodes_chain
#print axioms cns_famPairs_nodup
#print axioms cns_famPairs_range
#print axioms cns_famPairs_rows
#print axioms cns_famPairs_open
#print axioms cns_hFam_of_unproved
#print axioms cns_disjoint_A
#print axioms cns_bridge_reps_A
#print axioms cns_disjoint_B

end Erdos64.Planar.HK.S3.Tree
