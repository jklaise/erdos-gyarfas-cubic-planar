/-
Erdős Problem 64 for cubic planar graphs: the size-17 glue with the narrowed engine input `Arr17ClosedR` (agent R10F,
2026-12-10). T54M's engine input `T54M.Arr17Closed` quantifies over every family with `FamOK` and `FamRest17`. The
input `Arr17ClosedR` adds two hypotheses on the family: REPS (every cluster of `Π_f` has a member with the same face
set and the same path vertices) and `GapCover` (L5, `R10FGapCover.lean`). The glue repeats T54M's glue
(`T54M17Main.lean`, `T54M17RowsAtAb.lean`) with the family of `cns_exists_reps2`, which has REPS.
-/
module

public import Erdos64.Planar.Top.T54M17RowsAtAb
public import Erdos64.Planar.Top.R10FGapCover

/-!
# Faces of length 17 with the narrowed engine input

* `Arr17ClosedR H`: no family at a face of length 17 with `FamOK`, `FamRest17`, REPS and `GapCover` has one of the 120
  points as its class vector.
* `arr17ClosedR_of`: `T54M.Arr17Closed H → Arr17ClosedR H` (the new input is weaker).
* `fam17BR`: T54M's `fam17B` with REPS in the conclusion.
* `boundMidLowAt17_eng27R`, `boundMidLowAt17_mainR`, `boundMidLowAt17_AR`: T54M's `boundMidLowAt17_eng27`,
  `boundMidLowAt17_main`, `boundMidLowAt17_A` with `Arr17ClosedR H` in place of `Arr17Closed H`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10FGlue

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.BR10 Erdos64.Planar.Top.T54M

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Named input: the engine at 17, narrowed** (R10F). No family at a face of length 17 with `FamOK`, `FamRest17`,
REPS and `GapCover` has one of the 120 points as its class vector. -/
def Arr17ClosedR (H : HK.HKData G) : Prop :=
  ∀ D : G.Dart, H.ρ.faceLen (H.ρ.face D) = 17 → ∀ R : Finset (Cluster H (H.ρ.face D)),
    R10F.Arr17K.FamOK H D R → T54M.FamRest17 H D R →
    (∀ c ∈ PiF H (H.ρ.face D), ∃ c' ∈ R, c'.faceSet = c.faceSet ∧
      c'.pathVerts.toFinset = c.pathVerts.toFinset) →
    R10F.Arr17K.GapCover H D R → ∀ p ∈ T54M.pts120, R10F.Arr17K.ClassVec R p → False

/-- The narrowed input is weaker than T54M's input. -/
theorem arr17ClosedR_of (H : HK.HKData G) (hA : T54M.Arr17Closed H) : Arr17ClosedR H :=
  fun D hD R hF hRst _ _ p hp hcv => hA D hD R hF hRst p hp hcv

/-- **The family at 17 without the pair (27, 27), with REPS**: T54M's `fam17B` with the REPS property in the
conclusion. -/
theorem fam17BR (H : HK.HKData G) (hU : T54M.Uncov27At17 H) (d₀ : G.Dart)
    (hf : H.ρ.faceLen (H.ρ.face d₀) = 17) :
    ∃ R : Finset (Cluster H (H.ρ.face d₀)), (∀ c ∈ R, c ∈ PiF H (H.ρ.face d₀)) ∧
      (∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) ∧
      (∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → dir H d.symm ≠ 0 →
        ∃ c ∈ R, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i) ∧
      (∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → (∀ c ∈ R, d.fst ∉ c.pathVerts) →
        ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3) ∧
      (∀ c ∈ PiF H (H.ρ.face d₀), ∃ c' ∈ R, c'.faceSet = c.faceSet ∧
        c'.pathVerts.toFinset = c.pathVerts.toFinset) := by
  obtain ⟨R, hR, hcov, hinj⟩ := Tree.cns_exists_reps2 H (H.ρ.face d₀)
  refine ⟨R, hR, ?_, brg_cover_reps H 17 (m2_chainPosAt H 17 (by norm_num)) d₀ hf R hR hcov,
    brg_vs_reps H 17 (m3_vsAt H 17 (by norm_num)) d₀ hf R hcov, hcov⟩
  exact brg_disjoint_S2 H 17 Tree.cnsSetB (L72.pairsB H 17) hf R hR hinj
    (cns_sep_of_pathSep H 17 (lgi_cnsPathSep H 17 (by norm_num)) d₀ (le_of_eq hf.symm) R hR)
    (hU d₀ hf R hR hcov hinj)

/-- **Faces of length 17 (skeleton)** from N1F, N2S, the two (27, 27) inputs, the point list and the narrowed
engine. -/
theorem boundMidLowAt17_eng27R (H : HK.HKData G) (hN1 : N1F H 17) (hN2 : N2S H 17) (hU27 : T54M.Uncov27At17 H)
    (hK27 : T54M.Key27Tab17 H) (hP : T54M.Pts17At H) (hA : Arr17ClosedR H) : BoundMidLowAt H 17 := by
  intro d₀ hf
  obtain ⟨R, hR, hdisj, hcover, hvs, hreps⟩ := fam17BR H hU27 d₀ hf
  have hbook := chStar_le_clusters H d₀ (by omega) R hdisj hcover hvs
  have hu : ∀ c ∈ R, chf H c ≤ u17 (v17 c) := fun c hc => table17B H hK27 d₀ hf c (hR c hc)
  have hfam : R10F.Arr17K.FamOK H d₀ R := ⟨hR, hdisj⟩
  have hrest : T54M.FamRest17 H d₀ R := ⟨hcover, hvs⟩
  have hgap : R10F.Arr17K.GapCover H d₀ R := R10F.Arr17K.gapCover_of_reps H d₀ (by omega) R hreps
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
    exact (hA d₀ hf R hfam hrest hreps hgap p hp hcv).elim

/-- **Faces of length 17 (skeleton, final form), narrowed engine.** -/
theorem boundMidLowAt17_mainR (H : HK.HKData G) (hRest : N1RestAt H 17) (hN2 : N2S H 17)
    (hU27 : T54M.Uncov27At17 H) (hK27 : T54M.Key27Tab17 H) (hIP : T54M.IP17) (hRows : T54M.Rows17At H)
    (hA : Arr17ClosedR H) : BoundMidLowAt H 17 :=
  boundMidLowAt17_eng27R H (n1F_of H 17 (r3_pairsNS_all H 17 (by norm_num) (by norm_num)) hRest) hN2 hU27 hK27
    (pts17_of H hIP hRows) hA

/-- **Faces of length 17, narrowed engine**: `IP17` and `Rows17At` are PROVED (T54M); the inputs are N1RestAt, N2S,
the (27, 27) pieces and the narrowed engine `Arr17ClosedR`. -/
theorem boundMidLowAt17_AR (H : HK.HKData G) (hRest : N1RestAt H 17) (hN2 : N2S H 17)
    (hU27 : T54M.Uncov27At17 H) (hK27 : T54M.Key27Tab17 H) (hA : Arr17ClosedR H) : BoundMidLowAt H 17 :=
  boundMidLowAt17_mainR H hRest hN2 hU27 hK27 T54M.ip17_proved (T54M.rows17At_proved H) hA

end Erdos64.Planar.Top.R10FGlue

end

#print axioms Erdos64.Planar.Top.R10FGlue.arr17ClosedR_of
#print axioms Erdos64.Planar.Top.R10FGlue.fam17BR
#print axioms Erdos64.Planar.Top.R10FGlue.boundMidLowAt17_eng27R
#print axioms Erdos64.Planar.Top.R10FGlue.boundMidLowAt17_mainR
#print axioms Erdos64.Planar.Top.R10FGlue.boundMidLowAt17_AR
