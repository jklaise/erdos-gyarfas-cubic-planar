/-
Erdős Problem 64 for cubic planar graphs: faces of length 11 (`BoundMidLowAt H 11`) from the M-row at 11 (agent
R10F, 2026-12-04). Replaces the failed first attempt `R10FBound11.lean` (text `M` of key 33).
-/
module

public import Erdos64.Planar.Top.R10FTrees11
public import Erdos64.Planar.Top.R10FIP11b
public import Erdos64.Planar.Top.T54MTab

/-!
# Faces of length 11

`boundMidLowAt11`: `BoundMidLowAt H 11` from the named input `MRowAt H 11` (the `=P` M-row at 11; R3 at 11), and
`boundMidLowAt11_r3` from the R3 pairs at 11. Everything else is PROVED:

* the T-list at 11 (`keyOf_mem11`, value-5 routes) and the pair `(27, 27)` at 11 (`pair2727_11`, vacuous);
* the other pairs at 11 (`L72.pairsB`), M-2 and M-3 (`m2_chainPosAt`, `m3_vsAt`) and the family (`brg_family`);
* Table 5.4 at 11 in the form `uW` (`T54M.t54m_table`, `11 ≤ n ≤ 128`);
* the star rows (`treeRows11`) and the program (`ip11_bound_b`: ten certificates, one split).
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem allowed11_nat : ∀ k ∈ allowed11,
    Tree.tdxM k = pv11 k ∧ pForm k = (pf11 k : ℤ) ∧ keyM k = m11b k ∧ k ∈ vars11 := by
  decide +kernel

theorem allowed11_uW : ∀ k ∈ allowed11, T54M.uW k = u11 k := by
  decide +kernel

theorem alpha11_rhs_b : (HK.S4.alpha 11 : ℚ) - ((11 : ℕ) : ℚ) - 1 ≤ 4 := by
  rw [HK.S4.alpha_eq_of_sandwich (x := 11) (k := 3) (by norm_num) (by norm_num)]
  norm_num

/-- **Faces of length 11** (the size-11 part of `BoundMidLow`) from the M-row at 11. -/
theorem boundMidLowAt11 (H : HK.HKData G) (hM : MRowAt H 11) : BoundMidLowAt H 11 := by
  intro d₀ hf
  have hpairs : ∀ p ∈ Tree.cnsSetA, TdxPairAt H 11 p.1 p.2 := by
    intro p hp
    by_cases h : p = (27, 27)
    · subst h
      exact pair2727_11 H
    · exact L72.pairsB H 11 p ⟨hp.1, hp.2.1, hp.2.2, h⟩
  obtain ⟨R, hR, hdisj, hcover, hvs⟩ := brg_family H 11 (by norm_num) (m2_chainPosAt H 11 (by norm_num))
    (m3_vsAt H 11 (by norm_num)) Tree.cnsSetA hpairs d₀ hf (fun R _ => Tree.cns_uncov_A R)
  have hbook := chStar_le_clusters H d₀ (by omega) R hdisj hcover hvs
  have hTab := T54M.t54m_table H 11 (by norm_num) (by norm_num) hpairs
  have hkey : ∀ c ∈ R, keyOf c ∈ allowed11 := fun c _ => keyOf_mem11 H hf c
  have hdat : ∀ c ∈ R, Tree.tdxM (keyOf c) = pv11 (keyOf c) ∧ pForm (keyOf c) = (pf11 (keyOf c) : ℤ) ∧
      keyM (keyOf c) = m11b (keyOf c) ∧ keyOf c ∈ vars11 :=
    fun c hc => allowed11_nat (keyOf c) (hkey c hc)
  have hv : ∀ c ∈ R, keyOf c ∈ vars11 := fun c hc => (hdat c hc).2.2.2
  have hpv : ∀ c ∈ R, c.T.path.length = pv11 (keyOf c) := fun c hc =>
    (pathLen_keyOf c).trans (hdat c hc).1
  have hu : ∀ c ∈ R, chf H c ≤ u11 (keyOf c) := by
    intro c hc
    obtain ⟨-, -, m, hm⟩ := keyOf_spec c
    have h := hTab d₀ hf c (hR c hc) (keyOf c) m (keyOf_mem_allKeys c) hm
    rw [allowed11_uW (keyOf c) (hkey c hc)] at h
    exact h
  have hcap : capR11.Holds R keyOf := by
    have h := capRow_holds H d₀ (by omega) R hdisj keyOf pv11 hpv
    rw [hf] at h
    exact h
  obtain ⟨hK5, hK1, hK2, hK3, hK4⟩ := treeRows11 H d₀ hf R hdisj
  have hB : 2 ≤ ∑ c ∈ R, pf11 (keyOf c) → mrowR11b.Holds R keyOf := by
    intro h2
    have hPZ : ∑ c ∈ R, pForm (keyOf c) = ((∑ c ∈ R, pf11 (keyOf c) : ℕ) : ℤ) := by
      push_cast
      exact Finset.sum_congr rfl (fun c hc => (hdat c hc).2.1)
    have h2' : 2 ≤ ∑ c ∈ R, pForm (keyOf c) := by
      rw [hPZ]
      exact_mod_cast h2
    have hm := hM d₀ hf R hR hdisj h2'
    have hMQ : ∑ c ∈ R, (keyM (keyOf c) : ℚ) = ∑ c ∈ R, ((m11b (keyOf c) : ℕ) : ℚ) :=
      Finset.sum_congr rfl (fun c hc => by rw [(hdat c hc).2.2.1])
    show ∑ c ∈ R, ((m11b (keyOf c) : ℕ) : ℚ) ≤ ((4 : ℕ) : ℚ)
    have ha := alpha11_rhs_b
    rw [← hMQ]
    push_cast
    linarith
  have hip := ip11_bound_b R keyOf hv hcap hB hK5 hK1 hK2 hK3 hK4
  -- the arithmetic
  have hchf : ∑ c ∈ R, chf H c ≤ ∑ c ∈ R, u11 (keyOf c) := Finset.sum_le_sum hu
  have hP : ∑ c ∈ R, (c.T.path.length : ℚ) = ∑ c ∈ R, ((pv11 (keyOf c) : ℕ) : ℚ) :=
    Finset.sum_congr rfl (fun c hc => by rw [hpv c hc])
  have hg : ∑ c ∈ R, g11 (keyOf c) =
      ∑ c ∈ R, u11 (keyOf c) - (∑ c ∈ R, ((pv11 (keyOf c) : ℕ) : ℚ)) / 3 := by
    unfold g11
    rw [Finset.sum_sub_distrib, Finset.sum_div]
  rw [hf] at hbook
  rw [hP] at hbook
  push_cast at hbook
  linarith

/-- **Faces of length 11 from the R3 pairs at 11** (`mrowAt_of_r3`). -/
theorem boundMidLowAt11_r3 (H : HK.HKData G)
    (hR3 : ∀ k1 k2, keyIsP k1 = true → keyIsP k2 = true → k1 ≤ k2 → R3PairAt H 11 k1 k2) :
    BoundMidLowAt H 11 :=
  boundMidLowAt11 H (mrowAt_of_r3 H 11 (by norm_num) (by norm_num) hR3)

end Erdos64.Planar.Top.R10F

end

#print axioms Erdos64.Planar.Top.R10F.allowed11_nat
#print axioms Erdos64.Planar.Top.R10F.allowed11_uW
#print axioms Erdos64.Planar.Top.R10F.boundMidLowAt11
#print axioms Erdos64.Planar.Top.R10F.boundMidLowAt11_r3
