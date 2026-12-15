/-
Erdős Problem 64 for cubic planar graphs: `Exc10` from three named inputs at length 10 (agent R10F, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.R10FS3C5
public import Erdos64.Planar.Top.R10FIP10b

/-!
# `Exc10` from three named inputs

`exc10_of'`: `Exc10 H` from
* `ChfTable10 H` (Table 5.4 at length 10, with `S3_c` `4/3`, `S3_a` `6/5`, key 2 `7/3`, key 4 `8/3`, …),
* `MRowAt H 10` (the `=P` M-row at length 10; from the R3 pairs at 10, `mrowAt_of_r3`),
* `FPair10 H` (no `S636` with an `S36` or an `S365` on a `10`-face; R3 pairs `(5, 11)`, `(5, 12)` at 10).
Everything else is PROVED: the T-list at 10 (`tList10_proved`), `(27, 27)` at 10 (`pair2727_10`), the tree rows
(`treeRows10_proved`), the row S3C5 (`s3c5Row10_proved`, through `disc16`), and the program (`ip10_bound'`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **`Exc10` from Table 5.4 at 10, the M-row at 10 and the two `=F` pair kills.** -/
theorem exc10_of' (H : HK.HKData G) (hT : ChfTable10 H) (hM : MRowAt H 10) (hF : FPair10 H) :
    L72.Exc10 H := by
  have hTL := tList10_proved H
  have h27 := pair2727_10 H
  have hTR := treeRows10_proved H
  have hS := s3c5Row10_proved H
  intro f hf
  obtain ⟨d₀, rfl⟩ := Quotient.exists_rep f
  change H.ρ.faceLen (H.ρ.face d₀) = 10 at hf
  change r10Exc H (H.ρ.face d₀) ≤ 1 / 3
  have hpairs : ∀ p ∈ Tree.cnsSetA, TdxPairAt H 10 p.1 p.2 := by
    intro p hp
    by_cases h : p = (27, 27)
    · subst h
      exact h27
    · exact L72.pairsB H 10 p ⟨hp.1, hp.2.1, hp.2.2, h⟩
  obtain ⟨R, hR, hdisj, hcover, hvs⟩ := brg_family H 10 (by norm_num) (m2_chainPosAt H 10 (by norm_num))
    (m3_vsAt H 10 (by norm_num)) Tree.cnsSetA hpairs d₀ hf (fun R _ => Tree.cns_uncov_A R)
  have hbook := chStar_le_clusters H d₀ (by omega) R hdisj hcover hvs
  have hkey : ∀ c ∈ R, keyOf c ∈ allowed10 := fun c _ => hTL _ hf c
  have hv : ∀ c ∈ R, v10 c ∈ vars10 := fun c hc => (v10_facts c (hkey c hc)).1
  have hpv : ∀ c ∈ R, c.T.path.length = pv10 (v10 c) := fun c hc => (v10_facts c (hkey c hc)).2.1
  have hu : ∀ c ∈ R, chf H c ≤ u10 (v10 c) := fun c hc => hT d₀ hf c (hR c hc)
  have hcap : capR.Holds R v10 := by
    have h := capRow_holds H d₀ (by omega) R hdisj v10 pv10 hpv
    rw [hf] at h
    exact h
  obtain ⟨hitem, hK2, hK3⟩ := hTR d₀ hf R hR hdisj
  have hitem1 : item1R.Holds R v10 := holds_of_nat_le R v10 five10 1 hitem
  have hK5 : 5 ≤ ∑ c ∈ R, t310 (v10 c) → ∑ c ∈ R, s3c10 (v10 c) = 0 := hS d₀ hf R hR hdisj
  have hA : ∑ c ∈ R, pf10 (v10 c) ≤ 1 → p511R.Holds R v10 ∧ p512R.Holds R v10 := fun hP =>
    p511_holds R v10 keyOf (fun c _ j hj e => key_of_v10 c j hj e) hcap hP (hF d₀ hf R hR hdisj)
  have hB : 2 ≤ ∑ c ∈ R, pf10 (v10 c) → mrowR.Holds R v10 := by
    intro h2
    have hPZ : ∑ c ∈ R, pForm (keyOf c) = ((∑ c ∈ R, pf10 (v10 c) : ℕ) : ℤ) := by
      push_cast
      exact Finset.sum_congr rfl (fun c hc => (v10_facts c (hkey c hc)).2.2.1)
    have h2' : 2 ≤ ∑ c ∈ R, pForm (keyOf c) := by
      rw [hPZ]
      exact_mod_cast h2
    have hm := hM d₀ hf R hR hdisj h2'
    have hMQ : ∑ c ∈ R, (keyM (keyOf c) : ℚ) = ∑ c ∈ R, ((m10 (v10 c) : ℕ) : ℚ) :=
      Finset.sum_congr rfl (fun c hc => by rw [(v10_facts c (hkey c hc)).2.2.2])
    show ∑ c ∈ R, ((m10 (v10 c) : ℕ) : ℚ) ≤ ((5 : ℕ) : ℚ)
    have ha := alpha10_rhs
    rw [← hMQ]
    push_cast
    linarith
  have hip := ip10_bound' R v10 hv hcap hitem1 hA hB hK2 hK3 hK5
  -- the arithmetic
  have hchf : ∑ c ∈ R, chf H c ≤ ∑ c ∈ R, u10 (v10 c) := Finset.sum_le_sum hu
  have hP : ∑ c ∈ R, (c.T.path.length : ℚ) = ∑ c ∈ R, ((pv10 (v10 c) : ℕ) : ℚ) :=
    Finset.sum_congr rfl (fun c hc => by rw [hpv c hc])
  have hg : ∑ c ∈ R, g10 (v10 c) = ∑ c ∈ R, u10 (v10 c) - (∑ c ∈ R, ((pv10 (v10 c) : ℕ) : ℚ)) / 3 := by
    unfold g10
    rw [Finset.sum_sub_distrib, Finset.sum_div]
  rw [hf] at hbook
  have hstar : chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 1 / 3 := by
    rw [hP] at hbook
    push_cast at hbook
    linarith
  unfold r10Exc
  exact max_le (by norm_num) hstar

end Erdos64.Planar.Top.R10F

end

#print axioms Erdos64.Planar.Top.R10F.exc10_of'
