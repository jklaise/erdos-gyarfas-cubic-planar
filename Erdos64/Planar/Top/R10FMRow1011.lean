/-
Erdős Problem 64 for cubic planar graphs: the M-row at faces of length 10 and 11 from the R3 pairs (agent R10F,
2026-12-04).
-/
module

public import Erdos64.Planar.Top.R10FR3Runs10
public import Erdos64.Planar.Top.R10FR3Runs11
public import Erdos64.Planar.Top.R10FFPair10
public import Erdos64.Planar.Top.R10FBound11b
public import Erdos64.Planar.Top.BR10FormB

/-!
# `MRowAt H 10` and `MRowAt H 11`

`mrowAt_of_r3` needs `R3PairAt H n k1 k2` for every sorted `=P` pair. The pairs split as:

* the four survivor pairs `BR10.survS` (`(2,5)`, `(2,8)`, `(5,5)`, `(28,30)`): `(2,5)`, `(2,8)`, `(5,5)` at 10 and
  `(2,5)`, `(5,5)` at 11 from exact runs (`R10FR3Runs10.lean`, `R10FR3Runs11.lean`, `r3_pairAt_of_runs`);
  `(28,30)` at 10 and 11 and `(2,8)` at 11 hold vacuously, because a key is outside the T-list at that length
  (`r3PairAt_excl10`, `r3PairAt_excl11`);
* all other pairs: the named input `BR10.R3PairsNSAt H n` (R3P's production `r3S_k1_k2_pair` gives it for every
  `n ≤ 128`).

Results: `mrowAt10_of`, `mrowAt11_of`; `exc10_of_ns : ChfTable10 H → R3PairsNSAt H 10 → Exc10 H`;
`boundMidLowAt11_ns : R3PairsNSAt H 11 → BoundMidLowAt H 11`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.R10F

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Pairs with a key outside the T-list -/

/-- A pair with a key outside the T-list at 10 holds vacuously. -/
theorem r3PairAt_excl10 (H : HK.HKData G) (k1 k2 : ℕ) (h : k1 ∈ excl10 ∨ k2 ∈ excl10) :
    R3PairAt H 10 k1 k2 := by
  intro f c1 c2 o a ho h1 h2 hfn ha1 ha2 hd hc1 hc2 v w hvw
  rcases h with hk | hk
  · exact (excl10_absurd H hfn c1 k1 (decide (2 ≤ o)) hk h1).elim
  · exact (excl10_absurd H hfn c2 k2 (decide (o % 2 = 1)) hk h2).elim

/-- A pair with a key outside the T-list at 11 holds vacuously. -/
theorem r3PairAt_excl11 (H : HK.HKData G) (k1 k2 : ℕ) (h : k1 ∈ excl11 ∨ k2 ∈ excl11) :
    R3PairAt H 11 k1 k2 := by
  intro f c1 c2 o a ho h1 h2 hfn ha1 ha2 hd hc1 hc2 v w hvw
  rcases h with hk | hk
  · exact (excl11_absurd H hfn c1 k1 (decide (2 ≤ o)) hk h1).elim
  · exact (excl11_absurd H hfn c2 k2 (decide (o % 2 = 1)) hk h2).elim

/-! ### The survivor pairs by exact runs -/

theorem r3pair_2_5_n10 (H : HK.HKData G) : R3PairAt H 10 2 5 :=
  Tree.r3_pairAt_of_runs H 10 2 5 r10fR3_2_5_n10 r10fR3_2_5_n10_ok r10fR3_2_5_n10_cov (by decide) (by decide)

theorem r3pair_2_8_n10 (H : HK.HKData G) : R3PairAt H 10 2 8 :=
  Tree.r3_pairAt_of_runs H 10 2 8 r10fR3_2_8_n10 r10fR3_2_8_n10_ok r10fR3_2_8_n10_cov (by decide) (by decide)

theorem r3pair_5_5_n10 (H : HK.HKData G) : R3PairAt H 10 5 5 :=
  Tree.r3_pairAt_of_runs H 10 5 5 r10fR3_5_5_n10 r10fR3_5_5_n10_ok r10fR3_5_5_n10_cov (by decide) (by decide)

theorem r3pair_2_5_n11 (H : HK.HKData G) : R3PairAt H 11 2 5 :=
  Tree.r3_pairAt_of_runs H 11 2 5 r10fR3_2_5_n11 r10fR3_2_5_n11_ok r10fR3_2_5_n11_cov (by decide) (by decide)

theorem r3pair_5_5_n11 (H : HK.HKData G) : R3PairAt H 11 5 5 :=
  Tree.r3_pairAt_of_runs H 11 5 5 r10fR3_5_5_n11 r10fR3_5_5_n11_ok r10fR3_5_5_n11_cov (by decide) (by decide)

/-! ### The M-row -/

/-- The survivor pairs, as equations. -/
theorem survS_cases (k1 k2 : ℕ) (hs : BR10.survS k1 k2 = true) :
    (k1 = 2 ∧ k2 = 5) ∨ (k1 = 2 ∧ k2 = 8) ∨ (k1 = 5 ∧ k2 = 5) ∨ (k1 = 28 ∧ k2 = 30) := by
  unfold BR10.survS at hs
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
  tauto

/-- **The M-row at 10** from the R3 pairs of the non-survivor pairs at 10. -/
theorem mrowAt10_of (H : HK.HKData G) (hNS : BR10.R3PairsNSAt H 10) : MRowAt H 10 := by
  refine mrowAt_of_r3 H 10 (by norm_num) (by norm_num) (fun k1 k2 hP1 hP2 hle => ?_)
  cases hs : BR10.survS k1 k2
  · exact hNS k1 k2 hP1 hP2 hle hs
  · rcases survS_cases k1 k2 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact r3pair_2_5_n10 H
    · exact r3pair_2_8_n10 H
    · exact r3pair_5_5_n10 H
    · exact r3PairAt_excl10 H 28 30 (Or.inl (by decide))

/-- **The M-row at 11** from the R3 pairs of the non-survivor pairs at 11. -/
theorem mrowAt11_of (H : HK.HKData G) (hNS : BR10.R3PairsNSAt H 11) : MRowAt H 11 := by
  refine mrowAt_of_r3 H 11 (by norm_num) (by norm_num) (fun k1 k2 hP1 hP2 hle => ?_)
  cases hs : BR10.survS k1 k2
  · exact hNS k1 k2 hP1 hP2 hle hs
  · rcases survS_cases k1 k2 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact r3pair_2_5_n11 H
    · exact r3PairAt_excl11 H 2 8 (Or.inr (by decide))
    · exact r3pair_5_5_n11 H
    · exact r3PairAt_excl11 H 28 30 (Or.inl (by decide))

/-- **`Exc10` from Table 5.4 at 10 and the non-survivor R3 pairs at 10.** -/
theorem exc10_of_ns (H : HK.HKData G) (hT : ChfTable10 H) (hNS : BR10.R3PairsNSAt H 10) : L72.Exc10 H :=
  exc10_of'' H hT (mrowAt10_of H hNS)

/-- **Faces of length 11 from the non-survivor R3 pairs at 11.** -/
theorem boundMidLowAt11_ns (H : HK.HKData G) (hNS : BR10.R3PairsNSAt H 11) : BoundMidLowAt H 11 :=
  boundMidLowAt11 H (mrowAt11_of H hNS)

end Erdos64.Planar.Top.R10F

end

#print axioms Erdos64.Planar.Top.R10F.r3PairAt_excl10
#print axioms Erdos64.Planar.Top.R10F.r3pair_5_5_n10
#print axioms Erdos64.Planar.Top.R10F.mrowAt10_of
#print axioms Erdos64.Planar.Top.R10F.mrowAt11_of
#print axioms Erdos64.Planar.Top.R10F.exc10_of_ns
#print axioms Erdos64.Planar.Top.R10F.boundMidLowAt11_ns
