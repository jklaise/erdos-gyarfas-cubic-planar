/-
Erdős Problem 64 for cubic planar graphs: the size-17 skeleton, `BoundMidLowAt H 17` from named inputs (agent T54M,
2026-12-10).
-/
module

public import Erdos64.Planar.Top.T54M17FC
public import Erdos64.Planar.Top.T54M17Tab
public import Erdos64.Planar.Top.T54M17Pts
public import Erdos64.Planar.Top.T54M18Top

/-!
# Faces of length 17 (skeleton)

`boundMidLowAt17_eng`: `BoundMidLowAt H 17` from five named inputs:
* `N1F H 17` (3.4(2) at 17) and `N2S H 17` (3.4(4) at 17, with N3): Form C at 17, `mrowFAt17`;
* `TdxPairAt H 17 27 27` (3.4(1) for the pair `(27, 27)` at 17): the family of `brg_family` and the keys at `uW`;
* `Pts17At H` (the point list): a family whose total exceeds 13 has one of the 120 points as its class vector. Its
  content is the no-case IP at 17 (capacity, Form C, the values `u17`) and the rows R1, R5, R35, MX of S17R;
* `Arr17Closed H` (the engine): no family has one of the 120 points as its class vector (R10F's form; S17B's
  arrangement kills; it includes the condition "T653 has no contact at 17").
`boundMidLowAt17_rest` replaces `N1F H 17` by `N1RestAt H 17` (R3P's `r3_pairsNS_all` at 17 for the rest, as at 18).

The proof: `brg_family` (pairs at 17 by `pairsB` and the named pair), the BOOK bound `chStar_le_clusters`
(`chStar ≤ 4 - 17 + ∑ chf + (17 - ∑ |P|) / 3`), `table17` (`chf ≤ u17 (v17 c)`), and a case split: if
`∑ (u17 (v17 c) - |P(c)| / 3) ≤ 22/3` the bound is `chStar ≤ 0`; else `Pts17At` gives a point of the list and
`Arr17Closed` gives `False`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Erdos64.Planar.Top.Brg Erdos64.Planar.Top.BR10

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The other two properties of the family of `brg_family`: every dart of `f` with direct charge across it lies on
the path of a member, and a vertex of `f` on no path sends at most `1/3`. -/
def FamRest17 (H : HK.HKData G) (D : G.Dart) (R : Finset (Cluster H (H.ρ.face D))) : Prop :=
  (∀ d : G.Dart, H.ρ.face d = H.ρ.face D → dir H d.symm ≠ 0 →
      ∃ c ∈ R, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i) ∧
    (∀ d : G.Dart, H.ρ.face d = H.ρ.face D → (∀ c ∈ R, d.fst ∉ c.pathVerts) →
      ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3)

/-- **Named input: the point list at 17.** A family of `brg_family` at a face of length 17 that satisfies Form C
(`∑ MF + 6 min(σ, 2) ≤ α(17) - 17 - 1 = 14` if it has at least two `=F` members) and whose total
`17/3 + ∑ (u17 - |P| / 3)` exceeds 13 has one of the 120 points as its class vector. Content: the no-case IP at 17
(arithmetic: capacity, Form C, the values `u17`; R10F P1) and the rows R1, R5, R35, MX (S17R; R10F P2). -/
def Pts17At (H : HK.HKData G) : Prop :=
  ∀ D : G.Dart, H.ρ.faceLen (H.ρ.face D) = 17 → ∀ R : Finset (Cluster H (H.ρ.face D)),
    R10F.Arr17K.FamOK H D R → FamRest17 H D R →
    (2 ≤ ∑ c ∈ R, keyFN (keyOf c) →
      ∑ c ∈ R, (keyMF (keyOf c) : ℚ) + 6 * min (∑ c ∈ R, (keySix (keyOf c) : ℚ)) 2 ≤ 14) →
    22 / 3 < ∑ c ∈ R, (u17 (v17 c) - (c.T.path.length : ℚ) / 3) →
    ∃ p ∈ pts120, R10F.Arr17K.ClassVec R p

/-- **Named input: the engine at 17** (R10F's form). No family of `brg_family` at a face of length 17 has one of
the 120 points as its class vector. -/
def Arr17Closed (H : HK.HKData G) : Prop :=
  ∀ D : G.Dart, H.ρ.faceLen (H.ρ.face D) = 17 → ∀ R : Finset (Cluster H (H.ρ.face D)),
    R10F.Arr17K.FamOK H D R → FamRest17 H D R → ∀ p ∈ pts120, R10F.Arr17K.ClassVec R p → False

/-- **Faces of length 17 (skeleton)** from N1F, N2S, the pair `(27, 27)` at 17, the point list and the engine. -/
theorem boundMidLowAt17_eng (H : HK.HKData G) (hN1 : N1F H 17) (hN2 : N2S H 17)
    (h27 : TdxPairAt H 17 27 27) (hP : Pts17At H) (hA : Arr17Closed H) : BoundMidLowAt H 17 := by
  intro d₀ hf
  have hpairs : ∀ p ∈ Tree.cnsSetA, TdxPairAt H 17 p.1 p.2 := by
    intro p hp
    by_cases h : p = (27, 27)
    · subst h
      exact h27
    · exact L72.pairsB H 17 p ⟨hp.1, hp.2.1, hp.2.2, h⟩
  obtain ⟨R, hR, hdisj, hcover, hvs⟩ := brg_family H 17 (by norm_num) (m2_chainPosAt H 17 (by norm_num))
    (m3_vsAt H 17 (by norm_num)) Tree.cnsSetA hpairs d₀ hf (fun R _ => Tree.cns_uncov_A R)
  have hbook := chStar_le_clusters H d₀ (by omega) R hdisj hcover hvs
  have hu : ∀ c ∈ R, chf H c ≤ u17 (v17 c) := fun c hc => table17 H d₀ hf h27 c (hR c hc)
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

/-- **Faces of length 17 (skeleton), N1 by R3P's route**: `N1F H 17` from `r3_pairsNS_all` at 17 and the named input
`N1RestAt H 17` (the pairs with key 11 or 12 and the four survivor pairs, as at 18). -/
theorem boundMidLowAt17_rest (H : HK.HKData G) (hRest : N1RestAt H 17) (hN2 : N2S H 17)
    (h27 : TdxPairAt H 17 27 27) (hP : Pts17At H) (hA : Arr17Closed H) : BoundMidLowAt H 17 :=
  boundMidLowAt17_eng H (n1F_of H 17 (r3_pairsNS_all H 17 (by norm_num) (by norm_num)) hRest) hN2 h27 hP hA

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.boundMidLowAt17_eng
#print axioms Erdos64.Planar.Top.T54M.boundMidLowAt17_rest
