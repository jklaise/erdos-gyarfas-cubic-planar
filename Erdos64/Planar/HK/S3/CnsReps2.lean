/-
Erdős Problem 64 for cubic planar graphs: representatives of `Π_f` for each face set and path, and the
S-bridge for them (agent CNS).
-/
module

public import Erdos64.Planar.HK.S3.CnsBridge

/-!
# Representatives for each face set and path

Two clusters of `Π_f` with the same face set can have different paths: the 5-fold rotation of the
type `(6^6 5^6 6)` (key 25) moves its path to a disjoint path of the same subgraph, and P341 keeps
contact configurations where `f` runs along both (memo `CNS_DESIGN_2026-12-01.md`, section 4.3). So
the family of the face bound takes one cluster for each pair (face set, path vertex set).

* `cns_exists_reps2`: such a family `R ⊆ Π_f` exists. Every cluster of `Π_f` has a member of `R`
  with the same face set and the same path vertex set, and `R` has one member for each pair.
* `cns_disjoint_S2`: the S-bridge for such a family. Distinct members have disjoint paths, given the
  per-pair statements of `S`, the uncovered-pair hypothesis, and path separation (two members with
  the same face set and a common path vertex have the same path vertices).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A family `R ⊆ Π_f` with one cluster for each pair (face set, path vertex set) of `Π_f`. -/
theorem cns_exists_reps2 (H : HK.HKData G) (f : H.ρ.Face) :
    ∃ R : Finset (Cluster H f), (∀ c ∈ R, c ∈ PiF H f) ∧
      (∀ c ∈ PiF H f, ∃ c' ∈ R, c'.faceSet = c.faceSet ∧
        c'.pathVerts.toFinset = c.pathVerts.toFinset) ∧
      (∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet →
        c.pathVerts.toFinset = c'.pathVerts.toFinset → c = c') := by
  classical
  let S : Set (Finset H.ρ.Face × Finset V) :=
    {s | ∃ c ∈ PiF H f, (c.faceSet, c.pathVerts.toFinset) = s}
  have hS : S.Finite := Set.toFinite S
  have hex : ∀ s : {s // s ∈ hS.toFinset}, ∃ c ∈ PiF H f, (c.faceSet, c.pathVerts.toFinset) = s.1 :=
    fun s => hS.mem_toFinset.1 s.2
  let rep : {s // s ∈ hS.toFinset} → Cluster H f := fun s => Classical.choose (hex s)
  have hrep : ∀ s, rep s ∈ PiF H f ∧ ((rep s).faceSet, (rep s).pathVerts.toFinset) = s.1 :=
    fun s => Classical.choose_spec (hex s)
  refine ⟨hS.toFinset.attach.image rep, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hc
    exact (hrep s).1
  · intro c hc
    have hs : (c.faceSet, c.pathVerts.toFinset) ∈ hS.toFinset := hS.mem_toFinset.2 ⟨c, hc, rfl⟩
    have he := (hrep ⟨_, hs⟩).2
    exact ⟨rep ⟨_, hs⟩, Finset.mem_image.2 ⟨⟨_, hs⟩, Finset.mem_attach _ _, rfl⟩,
      congrArg Prod.fst he, congrArg Prod.snd he⟩
  · intro c hc c' hc' h1 h2
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨s', -, rfl⟩ := Finset.mem_image.1 hc'
    have hss : s = s' := Subtype.ext (by rw [← (hrep s).2, ← (hrep s').2, h1, h2])
    rw [hss]

/-- **The S-bridge for representatives of face sets and paths.** -/
theorem cns_disjoint_S2 (H : HK.HKData G) (Lmin : ℕ) (S : Set (ℕ × ℕ))
    (hS : ∀ p ∈ S, TdxPairOK H Lmin p.1 p.2) {f : H.ρ.Face} (hL : Lmin ≤ H.ρ.faceLen f)
    (R : Finset (Cluster H f)) (hR : ∀ c ∈ R, c ∈ PiF H f)
    (hinj : ∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet →
      c.pathVerts.toFinset = c'.pathVerts.toFinset → c = c')
    (hsep : ∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet →
      (∃ x, x ∈ c.pathVerts ∧ x ∈ c'.pathVerts) → ∀ x ∈ c.pathVerts, x ∈ c'.pathVerts)
    (hU : CnsUncovAbsent S R) :
    ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts := by
  classical
  intro c hc c' hc' hne x hx hx'
  obtain ⟨k, hk1, hk36, m, hT⟩ := tdx_type_cases c.T c.mem
  obtain ⟨k', hk1', hk36', m', hT'⟩ := tdx_type_cases c'.T c'.mem
  by_cases hk : cnsSort k k' ∈ S
  · have hfs := cns_bridge_S H Lmin S hS hL c c' (hR c hc) (hR c' hc') x hx hx' k k' m m' hT hT' hk
    apply hne
    apply hinj c hc c' hc' hfs
    ext y
    simp only [List.mem_toFinset]
    exact ⟨hsep c hc c' hc' hfs ⟨x, hx, hx'⟩ y, hsep c' hc' c hc hfs.symm ⟨x, hx', hx⟩ y⟩
  · exact hU c hc c' hc' hne ⟨x, hx, hx'⟩ k k' m m' hk1 hk36 hk1' hk36' hT hT' hk

/-- **The S-bridge for representatives of face sets and paths, with the 402 proved pairs**
(`tdx_family_proved`, every `Lmin`). -/
theorem cns_disjoint_fam2 (H : HK.HKData G) (Lmin : ℕ) {f : H.ρ.Face}
    (hL : Lmin ≤ H.ρ.faceLen f) (R : Finset (Cluster H f)) (hR : ∀ c ∈ R, c ∈ PiF H f)
    (hinj : ∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet →
      c.pathVerts.toFinset = c'.pathVerts.toFinset → c = c')
    (hsep : ∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet →
      (∃ x, x ∈ c.pathVerts ∧ x ∈ c'.pathVerts) → ∀ x ∈ c.pathVerts, x ∈ c'.pathVerts)
    (hU : CnsUncovAbsent cnsFamSet R) :
    ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts :=
  cns_disjoint_S2 H Lmin cnsFamSet (cns_famSet_ok H Lmin) hL R hR hinj hsep hU

/-- **The consumer form with the 402 proved pairs.** On every face of length at least `Lmin` there is
a family `R ⊆ Π_f` with one cluster for each pair (face set, path vertex set) of `Π_f`, whose distinct
members have disjoint paths as soon as path separation holds on `R` and no overlap of distinct members
has an unproved key pair. -/
theorem cns_bridge_reps2_fam (H : HK.HKData G) (Lmin : ℕ) {f : H.ρ.Face}
    (hL : Lmin ≤ H.ρ.faceLen f) :
    ∃ R : Finset (Cluster H f), (∀ c ∈ R, c ∈ PiF H f) ∧
      (∀ c ∈ PiF H f, ∃ c' ∈ R, c'.faceSet = c.faceSet ∧
        c'.pathVerts.toFinset = c.pathVerts.toFinset) ∧
      ((∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet →
          (∃ x, x ∈ c.pathVerts ∧ x ∈ c'.pathVerts) → ∀ x ∈ c.pathVerts, x ∈ c'.pathVerts) →
        CnsUncovAbsent cnsFamSet R →
        ∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) := by
  obtain ⟨R, hR, hcov, hinj⟩ := cns_exists_reps2 H f
  exact ⟨R, hR, hcov, fun hsep hU => cns_disjoint_fam2 H Lmin hL R hR hinj hsep hU⟩

#print axioms cns_exists_reps2
#print axioms cns_disjoint_S2
#print axioms cns_disjoint_fam2
#print axioms cns_bridge_reps2_fam

end Erdos64.Planar.HK.S3.Tree
