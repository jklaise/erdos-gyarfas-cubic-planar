/-
Erdős Problem 64 for cubic planar graphs: a class route table of Form B from an R3 pair (agent BR10, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.BR10FormB
public import Erdos64.Planar.Top.BR10Key

/-!
# `ClsRouteAt` from `R3PairAt`

At a size where a survivor pair has no open placement, its two clusters never share a vertex off `f`
(`R3PairAt`). Then the text routes give the class route table: `keyMW ≤ keyM`, Lemma 4.2' for the two text sets
(`HK.S4.pair_extSet`) splits `t`, and `tabRoute` gives the routes (`clsRouteAt_of_r3`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.BR10

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg
open scoped Pointwise

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **A class route table from the R3 pair** (two `=P` keys). -/
theorem clsRouteAt_of_r3 (H : HK.HKData G) (n k1 k2 : ℕ) (h1 : 1 ≤ k1) (h1' : k1 ≤ 36) (h2 : 1 ≤ k2)
    (h2' : k2 ≤ 36) (hP1 : keyIsP k1 = true) (hP2 : keyIsP k2 = true) (h : R3PairAt H n k1 k2) :
    ClsRouteAt H n k1 k2 := by
  intro f c1 c2 o a ho hT1 hT2 hn ha1 ha2 hd hc1 hc2 t ht
  have hk1 : keyOf c1 = k1 := keyOf_eq_of_T c1 h1 h1' hT1
  have hk2 : keyOf c2 = k2 := keyOf_eq_of_T c2 h2 h2' hT2
  have hM : t ≤ HK.S4.extM (HK.S4.fIdx k1) + HK.S4.extM (HK.S4.fIdx k2) := by
    rw [← mrow_keyM_fIdx k1 (by omega) hP1, ← mrow_keyM_fIdx k2 (by omega) hP2]
    have e1 := keyMW_le k1
    have e2 := keyMW_le k2
    omega
  have hmem : t ∈ HK.S4.extSet (HK.S4.fIdx k1) + HK.S4.extSet (HK.S4.fIdx k2) := by
    rw [HK.S4.pair_extSet]
    exact Set.mem_Icc.2 ⟨Nat.zero_le _, hM⟩
  obtain ⟨ω1, hω1, ω2, hω2, hsum⟩ := Set.mem_add.1 hmem
  refine ⟨ω1, ω2, tabRoute c1 ω1, tabRoute c2 ω2, hsum, fun hp => ?_, fun hp => ?_,
    fun _ _ v _ w _ hvw => h f c1 c2 o a ho hT1 hT2 hn ha1 ha2 hd hc1 hc2 v w hvw⟩
  · exact tabRoute_spec c1 ω1 (by rw [hk1]; exact hP1) (by rw [hk1]; exact hω1) hp
  · exact tabRoute_spec c2 ω2 (by rw [hk2]; exact hP2) (by rw [hk2]; exact hω2) hp

/-- The four survivor pairs: `ClsRoutesAt` from their R3 pairs (at a size where none has an open placement). -/
theorem clsRoutesAt_of_r3 (H : HK.HKData G) (n : ℕ) (h25 : R3PairAt H n 2 5) (h28 : R3PairAt H n 2 8)
    (h55 : R3PairAt H n 5 5) (h2830 : R3PairAt H n 28 30) : ClsRoutesAt H n :=
  ⟨clsRouteAt_of_r3 H n 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) h25,
    clsRouteAt_of_r3 H n 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) h28,
    clsRouteAt_of_r3 H n 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) h55,
    clsRouteAt_of_r3 H n 28 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
      h2830⟩

end Erdos64.Planar.Top.BR10

end

#print axioms Erdos64.Planar.Top.BR10.clsRouteAt_of_r3
#print axioms Erdos64.Planar.Top.BR10.clsRoutesAt_of_r3
