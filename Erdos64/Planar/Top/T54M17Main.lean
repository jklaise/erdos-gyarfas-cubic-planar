/-
Erdős Problem 64 for cubic planar graphs: the size-17 skeleton without the pair (27, 27) as an input (agent T54M,
2026-12-10).
-/
module

public import Erdos64.Planar.Top.T54M17Split
public import Erdos64.Planar.Top.T54M17TabB

/-!
# Faces of length 17 (skeleton, final form)

RP27 found (COMPUTED) that `TdxPairAt H 17 27 27` cannot be proved by local runs (one OPEN state in each survivor
class, the P341 map). The pair enters the skeleton at two steps only, and each is now its own named input:
* `Uncov27At17 H` (the family step, `brg_disjoint_S2` with `L72.pairsB`): in a family of representatives of `Π_f` at
  a 17-face, two distinct members with a common path vertex are not both of key 27;
* `Key27Tab17 H` (Table 5.4 at 17 for key 27 only; `table17B`).
`boundMidLowAt17_eng27`: `BoundMidLowAt H 17` from `N1F H 17`, `N2S H 17`, `Uncov27At17 H`, `Key27Tab17 H`,
`Pts17At H`, `Arr17Closed H`; `boundMidLowAt17_main`: the same with `N1RestAt H 17`, `IP17`, `Rows17At H`.
A Repl27-type replacement (as at 33+) would replace the family step: it makes another family, so the inputs that
take a family (`Pts17At`, `Rows17At`, `Arr17Closed`) would change with it.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.BR10

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Named input: the pair (27, 27) at 17, family part.** In a family of representatives of `Π_f` at a face of length
17 (members of `Π_f`, one for each face set and path set, every cluster of `Π_f` represented), two distinct members with a
common path vertex are not both of key 27. -/
def Uncov27At17 (H : HK.HKData G) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = 17 → ∀ R : Finset (Cluster H (H.ρ.face d₀)),
    (∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀)) →
    (∀ c ∈ PiF H (H.ρ.face d₀), ∃ c' ∈ R, c'.faceSet = c.faceSet ∧
      c'.pathVerts.toFinset = c.pathVerts.toFinset) →
    (∀ c ∈ R, ∀ c' ∈ R, c.faceSet = c'.faceSet → c.pathVerts.toFinset = c'.pathVerts.toFinset → c = c') →
    Tree.CnsUncovAbsent Tree.cnsSetB R

/-- **The family at 17 without the pair (27, 27)**: `brg_family` with the pairs of `cnsSetB` (`L72.pairsB`) and
`Uncov27At17`. -/
theorem fam17B (H : HK.HKData G) (hU : Uncov27At17 H) (d₀ : G.Dart) (hf : H.ρ.faceLen (H.ρ.face d₀) = 17) :
    ∃ R : Finset (Cluster H (H.ρ.face d₀)), (∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀)) ∧
      (∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) ∧
      (∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → dir H d.symm ≠ 0 →
        ∃ c ∈ R, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i) ∧
      (∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → (∀ c ∈ R, d.fst ∉ c.pathVerts) →
        ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3) := by
  obtain ⟨R, hR, hcov, hinj⟩ := Tree.cns_exists_reps2 H (H.ρ.face d₀)
  refine ⟨R, hR, ?_, brg_cover_reps H 17 (m2_chainPosAt H 17 (by norm_num)) d₀ hf R hR hcov,
    brg_vs_reps H 17 (m3_vsAt H 17 (by norm_num)) d₀ hf R hcov⟩
  exact brg_disjoint_S2 H 17 Tree.cnsSetB (L72.pairsB H 17) hf R hR hinj
    (cns_sep_of_pathSep H 17 (lgi_cnsPathSep H 17 (by norm_num)) d₀ (le_of_eq hf.symm) R hR)
    (hU d₀ hf R hR hcov hinj)

/-- **Faces of length 17 (skeleton)** from N1F, N2S, the two (27, 27) inputs, the point list and the engine. -/
theorem boundMidLowAt17_eng27 (H : HK.HKData G) (hN1 : N1F H 17) (hN2 : N2S H 17) (hU27 : Uncov27At17 H)
    (hK27 : Key27Tab17 H) (hP : Pts17At H) (hA : Arr17Closed H) : BoundMidLowAt H 17 := by
  intro d₀ hf
  obtain ⟨R, hR, hdisj, hcover, hvs⟩ := fam17B H hU27 d₀ hf
  have hbook := chStar_le_clusters H d₀ (by omega) R hdisj hcover hvs
  have hu : ∀ c ∈ R, chf H c ≤ u17 (v17 c) := fun c hc => table17B H hK27 d₀ hf c (hR c hc)
  have hfam : R10F.Arr17K.FamOK H d₀ R := ⟨hR, hdisj⟩
  have hrest : FamRest17 H d₀ R := ⟨hcover, hvs⟩
  have hM : 2 ≤ ∑ c ∈ R, keyFN (keyOf c) →
      ∑ c ∈ R, (keyMF (keyOf c) : ℚ) + 6 * min (∑ c ∈ R, (keySix (keyOf c) : ℚ)) 2 ≤ 14 := by
    intro h2
    have h := mrowFAt17 H hN1 hN2 d₀ hf R hR hdisj h2
    have ha := alpha17_rhs
    linarith
  by_cases hg : ∑ c ∈ R, (u17 (v17 c) - (c.T.path.length : ℚ) / 3) ≤ 22 / 3
  · have hchf : ∑ c ∈ R, chf H c ≤ ∑ c ∈ R, u17 (v17 c) := Finset.sum_le_sum hu
    have hsplit : ∑ c ∈ R, (u17 (v17 c) - (c.T.path.length : ℚ) / 3) =
        ∑ c ∈ R, u17 (v17 c) - (∑ c ∈ R, (c.T.path.length : ℚ)) / 3 := by
      rw [Finset.sum_sub_distrib, Finset.sum_div]
    rw [hf] at hbook
    push_cast at hbook
    linarith
  · obtain ⟨p, hp, hcv⟩ := hP d₀ hf R hfam hrest hM (lt_of_not_ge hg)
    exact (hA d₀ hf R hfam hrest p hp hcv).elim

/-- **Faces of length 17 (skeleton, final form).** -/
theorem boundMidLowAt17_main (H : HK.HKData G) (hRest : N1RestAt H 17) (hN2 : N2S H 17)
    (hU27 : Uncov27At17 H) (hK27 : Key27Tab17 H) (hIP : IP17) (hRows : Rows17At H) (hA : Arr17Closed H) :
    BoundMidLowAt H 17 :=
  boundMidLowAt17_eng27 H (n1F_of H 17 (r3_pairsNS_all H 17 (by norm_num) (by norm_num)) hRest) hN2 hU27 hK27
    (pts17_of H hIP hRows) hA

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.fam17B
#print axioms Erdos64.Planar.Top.T54M.boundMidLowAt17_eng27
#print axioms Erdos64.Planar.Top.T54M.boundMidLowAt17_main
