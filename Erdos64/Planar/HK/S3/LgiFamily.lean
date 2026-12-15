/-
Erdős Problem 64 for cubic planar graphs: the family of proved pairs of [HK] 3.4(1) with the four last row-only pairs,
and the S-bridge for it (Track LGI).
-/
module

public import Erdos64.Planar.HK.S3.CnsReps2
public import Erdos64.Planar.HK.S3.CnsPairList
public import Erdos64.Planar.HK.S3.LgiZ_17_18
public import Erdos64.Planar.HK.S3.LgiZ_17_19
public import Erdos64.Planar.HK.S3.LgiZ_17_20
public import Erdos64.Planar.HK.S3.LgiY_11_11

/-!
# The extended family

* `lgiNewPairs`: the pairs `(11, 11)`, `(17, 18)`, `(17, 19)`, `(17, 20)`, proved by `lgi_pairY_11_11` (YCert runs with
  the DL leaf) and `lgi_pairZ_17_18`, `lgi_pairZ_17_19`, `lgi_pairZ_17_20` (core v5 runs with a larger T1 budget).
* `lgiFamPairs = tdxFamPairs ++ lgiNewPairs` (406 pairs, no repeat) and `lgi_family_proved`: `TdxPairOK` for each of them,
  for every `Lmin`.
* `lgi_not_mem_contact`: a sorted key pair `1 ≤ k1 ≤ k2 ≤ 36` outside `lgiFamPairs` has a contact key (`21` to `27`,
  or `36`). So every row-only pair is proved.
* The S-bridge with the extended set: `lgi_disjoint_fam2`, `lgi_bridge_reps2_fam` (the forms of `cns_disjoint_fam2`,
  `cns_bridge_reps2_fam` for one cluster per face set and path), and `lgi_disjoint_fam`, `lgi_bridge_reps_fam` (one
  cluster per face set).
* The named inputs of the routes A and B of `CnsLarge.lean` now follow from the contact pairs alone:
  `lgi_unprovedOK_of_contact` (`LgiContactOK → CnsUnprovedOK`) and `lgi_unprovedOK27_of_contact`
  (`LgiContactOK27 → CnsUnprovedOK27`).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The four row-only pairs proved by Track LGI. -/
def lgiNewPairs : List (ℕ × ℕ) := [(11, 11), (17, 18), (17, 19), (17, 20)]

/-- The extended family of proved pairs (`k1 ≤ k2`). -/
def lgiFamPairs : List (ℕ × ℕ) := tdxFamPairs ++ lgiNewPairs

/-- The four new pairs, for every `Lmin`. -/
theorem lgi_newPairs_proved (H : HK.HKData G) (Lmin : ℕ) :
    ∀ p ∈ lgiNewPairs, TdxPairOK H Lmin p.1 p.2 := by
  intro p hp
  simp only [lgiNewPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact lgi_pairY_11_11 H Lmin
  · exact lgi_pairZ_17_18 H Lmin
  · exact lgi_pairZ_17_19 H Lmin
  · exact lgi_pairZ_17_20 H Lmin

/-- **The extended family**: `TdxPairOK` for every pair of `lgiFamPairs`, for every `Lmin`. -/
theorem lgi_family_proved (H : HK.HKData G) (Lmin : ℕ) :
    ∀ p ∈ lgiFamPairs, TdxPairOK H Lmin p.1 p.2 := by
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · exact tdx_family_proved H Lmin p h
  · exact lgi_newPairs_proved H Lmin p h

/-- The four new pairs are not in `tdxFamPairs`. -/
theorem lgi_newPairs_fresh : ∀ p ∈ lgiNewPairs, p ∉ tdxFamPairs := by decide +kernel

theorem lgi_famPairs_length : lgiFamPairs.length = 406 := by
  simp [lgiFamPairs, tdx_famPairs_length, lgiNewPairs]

/-- `lgiFamPairs` has no repeated pair. -/
theorem lgi_famPairs_nodup : lgiFamPairs.Nodup :=
  List.Nodup.append cns_famPairs_nodup (by decide) (fun _ ha hb => lgi_newPairs_fresh _ hb ha)

/-- The contact keys: `21` to `27`, and `36`. -/
def lgiContactKey (k : ℕ) : Bool := (decide (21 ≤ k) && decide (k ≤ 27)) || decide (k = 36)

/-- Every unproved pair of CNS is a new pair or has a contact key. -/
theorem lgi_unproved_split : ∀ p ∈ cnsUnprovedPairs,
    p ∈ lgiNewPairs ∨ (lgiContactKey p.1 = true ∨ lgiContactKey p.2 = true) := by
  decide +kernel

/-- **Every row-only pair is proved.** A sorted key pair outside `lgiFamPairs` has a contact key. -/
theorem lgi_not_mem_contact {k1 k2 : ℕ} (h1 : 1 ≤ k1) (h12 : k1 ≤ k2) (h2 : k2 ≤ 36)
    (hm : (k1, k2) ∉ lgiFamPairs) : lgiContactKey k1 = true ∨ lgiContactKey k2 = true := by
  rcases cns_pairs_complete h1 h12 h2 with hc | hc
  · exact absurd (List.mem_append_left _ hc) hm
  · rcases lgi_unproved_split _ hc with hn | hk
    · exact absurd (List.mem_append_right _ hn) hm
    · exact hk

/-! ### The S-bridge with the extended set -/

/-- The extended family as a set. -/
def lgiFamSet : Set (ℕ × ℕ) := {p | p ∈ lgiFamPairs}

theorem lgi_famSet_ok (H : HK.HKData G) (Lmin : ℕ) : ∀ p ∈ lgiFamSet, TdxPairOK H Lmin p.1 p.2 :=
  fun p hp => lgi_family_proved H Lmin p (show p ∈ lgiFamPairs from hp)

/-- The uncovered pairs of the extended set have a contact key: two distinct overlapping members of `R` whose sorted
key pair is outside `lgiFamSet` have a cluster of a contact key. So `CnsUncovAbsent lgiFamSet R` follows when no such
overlap with a contact key occurs. -/
theorem lgi_uncov_of_noContact {H : HK.HKData G} {f : H.ρ.Face} (R : Finset (Cluster H f))
    (h : ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → (∃ x, x ∈ c.pathVerts ∧ x ∈ c'.pathVerts) →
      ∀ (k k' : ℕ) (m m' : Bool), c.T = tdxKeyT k m → c'.T = tdxKeyT k' m' →
        lgiContactKey k = true ∨ lgiContactKey k' = true → False) :
    CnsUncovAbsent lgiFamSet R := by
  intro c hc c' hc' hne hov k k' m m' hk1 hk36 hk1' hk36' hT hT' hk
  apply h c hc c' hc' hne hov k k' m m' hT hT'
  by_cases hle : k ≤ k'
  · rw [cnsSort_of_le hle] at hk
    exact lgi_not_mem_contact hk1 hle hk36' hk
  · rw [cnsSort_of_not_le hle] at hk
    exact (lgi_not_mem_contact hk1' (by omega) hk36 hk).symm

/-- **The S-bridge for representatives of face sets and paths, with the 406 proved pairs.** -/
theorem lgi_disjoint_fam2 (H : HK.HKData G) (Lmin : ℕ) {f : H.ρ.Face}
    (hL : Lmin ≤ H.ρ.faceLen f) (R : Finset (Cluster H f)) (hR : ∀ c ∈ R, c ∈ PiF H f)
    (hinj : ∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet →
      c.pathVerts.toFinset = c'.pathVerts.toFinset → c = c')
    (hsep : ∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet →
      (∃ x, x ∈ c.pathVerts ∧ x ∈ c'.pathVerts) → ∀ x ∈ c.pathVerts, x ∈ c'.pathVerts)
    (hU : CnsUncovAbsent lgiFamSet R) :
    ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts :=
  cns_disjoint_S2 H Lmin lgiFamSet (lgi_famSet_ok H Lmin) hL R hR hinj hsep hU

/-- **The consumer form with the 406 proved pairs** (one cluster for each pair (face set, path vertex set)). -/
theorem lgi_bridge_reps2_fam (H : HK.HKData G) (Lmin : ℕ) {f : H.ρ.Face}
    (hL : Lmin ≤ H.ρ.faceLen f) :
    ∃ R : Finset (Cluster H f), (∀ c ∈ R, c ∈ PiF H f) ∧
      (∀ c ∈ PiF H f, ∃ c' ∈ R, c'.faceSet = c.faceSet ∧
        c'.pathVerts.toFinset = c.pathVerts.toFinset) ∧
      ((∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet →
          (∃ x, x ∈ c.pathVerts ∧ x ∈ c'.pathVerts) → ∀ x ∈ c.pathVerts, x ∈ c'.pathVerts) →
        CnsUncovAbsent lgiFamSet R →
        ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) := by
  obtain ⟨R, hR, hcov, hinj⟩ := cns_exists_reps2 H f
  exact ⟨R, hR, hcov, fun hsep hU => lgi_disjoint_fam2 H Lmin hL R hR hinj hsep hU⟩

/-- The S-bridge with the 406 proved pairs, for one cluster per face set. -/
theorem lgi_disjoint_fam (H : HK.HKData G) (Lmin : ℕ) {f : H.ρ.Face}
    (hL : Lmin ≤ H.ρ.faceLen f) (R : Finset (Cluster H f)) (hR : ∀ c ∈ R, c ∈ PiF H f)
    (hinj : ∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet → c = c')
    (hU : CnsUncovAbsent lgiFamSet R) :
    ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts :=
  cns_disjoint_S H Lmin lgiFamSet (lgi_famSet_ok H Lmin) hL R hR hinj hU

/-- Representatives for each face set, with the 406 proved pairs. -/
theorem lgi_bridge_reps_fam (H : HK.HKData G) (Lmin : ℕ) {f : H.ρ.Face}
    (hL : Lmin ≤ H.ρ.faceLen f) :
    ∃ R : Finset (Cluster H f), (∀ c ∈ R, c ∈ PiF H f) ∧
      (∀ c ∈ PiF H f, ∃ c' ∈ R, c'.faceSet = c.faceSet) ∧
      (∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet → c = c') ∧
      (CnsUncovAbsent lgiFamSet R →
        ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) :=
  cns_bridge_reps_S H Lmin lgiFamSet (lgi_famSet_ok H Lmin) hL

/-! ### The named inputs of routes A and B from the contact pairs -/

/-- **Named input (contact pairs).** The per-pair statement for every sorted key pair with a contact key. -/
def LgiContactOK (H : HK.HKData G) (Lmin : ℕ) : Prop :=
  ∀ k1 k2, 1 ≤ k1 → k1 ≤ k2 → k2 ≤ 36 → (lgiContactKey k1 = true ∨ lgiContactKey k2 = true) →
    TdxPairOK H Lmin k1 k2

/-- **Named input (contact pairs, route B).** As `LgiContactOK`, without `(27, 27)`. -/
def LgiContactOK27 (H : HK.HKData G) (Lmin : ℕ) : Prop :=
  ∀ k1 k2, 1 ≤ k1 → k1 ≤ k2 → k2 ≤ 36 → (lgiContactKey k1 = true ∨ lgiContactKey k2 = true) →
    (k1, k2) ≠ (27, 27) → TdxPairOK H Lmin k1 k2

/-- Route A from the contact pairs: the row-only pairs are all proved. -/
theorem lgi_unprovedOK_of_contact (H : HK.HKData G) (Lmin : ℕ) (hC : LgiContactOK H Lmin) :
    CnsUnprovedOK H Lmin := by
  classical
  intro k1 k2 h1 h12 h2 _
  by_cases hm : (k1, k2) ∈ lgiFamPairs
  · exact lgi_family_proved H Lmin (k1, k2) hm
  · exact hC k1 k2 h1 h12 h2 (lgi_not_mem_contact h1 h12 h2 hm)

/-- Route B from the contact pairs without `(27, 27)`. -/
theorem lgi_unprovedOK27_of_contact (H : HK.HKData G) (Lmin : ℕ) (hC : LgiContactOK27 H Lmin) :
    CnsUnprovedOK27 H Lmin := by
  classical
  intro k1 k2 h1 h12 h2 _ hne
  by_cases hm : (k1, k2) ∈ lgiFamPairs
  · exact lgi_family_proved H Lmin (k1, k2) hm
  · exact hC k1 k2 h1 h12 h2 (lgi_not_mem_contact h1 h12 h2 hm) hne

#print axioms lgi_newPairs_proved
#print axioms lgi_family_proved
#print axioms lgi_famPairs_nodup
#print axioms lgi_not_mem_contact
#print axioms lgi_uncov_of_noContact
#print axioms lgi_disjoint_fam2
#print axioms lgi_bridge_reps2_fam
#print axioms lgi_disjoint_fam
#print axioms lgi_bridge_reps_fam
#print axioms lgi_unprovedOK_of_contact
#print axioms lgi_unprovedOK27_of_contact

end Erdos64.Planar.HK.S3.Tree
