/-
Erdős Problem 64 for cubic planar graphs: faces of length 20 to 24 from the R3 pairs and the named input for key 2
at length 20 (agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MCert
public import Erdos64.Planar.Top.MRowCompat
public import Erdos64.Planar.Top.M3Use
public import Erdos64.Planar.Top.S14Pair27At20
public import Erdos64.Planar.Top.K21Pair27At21
public import Erdos64.Planar.Top.S2024Pair27At22
public import Erdos64.Planar.Top.S2024Pair27At23
public import Erdos64.Planar.Top.S2024Pair27At24

/-!
# Faces of length 20 to 24 (the sizes 20..24 of `BoundMidLow`)

`brg_face_splitP` at each length `n = 20..24` with
* the pairs of `cnsSetA` at `n`: `pairsB` (PROVED at every length) and `(27, 27)` at `n` (PROVED:
  `s14_pair27_20`, `k21_pair27_21`, `s2024_pair27_22`, `s2024_pair27_23`, `s2024_pair27_24`);
* M-2 and M-3 (PROVED: `m2_chainPosAt`, `m3_vsAt`);
* the M-row from the R3 pairs at `n` (`mrowAt_of_r3`; the R3 pairs are a hypothesis);
* the table: `uW` (PROVED, `t54m_table`) at `21..24`, and `u20` at `20` (`t54m_table20`, from the named input
  `T54MKey2At20`);
* the certificates of `T54MCert.lean`.

`t54m_face20to24`: the five sizes from the R3 pairs at `20..24` and `T54MKey2At20`.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- All sorted pairs at one length, given `(27, 27)` at that length. -/
theorem t54m_pairsA (H : HK.HKData G) (n : ℕ) (h27 : TdxPairAt H n 27 27) :
    ∀ p ∈ Tree.cnsSetA, TdxPairAt H n p.1 p.2 := by
  intro p hp
  by_cases h : p = (27, 27)
  · subst h
    exact h27
  · exact pairsB H n p ⟨hp.1, hp.2.1, hp.2.2, h⟩

/-- **Faces of length 20** from the R3 pairs at `20` and the named input for key `2`. -/
theorem t54m_face20 (H : HK.HKData G)
    (hR3 : ∀ k1 k2, keyIsP k1 = true → keyIsP k2 = true → k1 ≤ k2 → R3PairAt H 20 k1 k2)
    (hK2 : T54MKey2At20 H) : BoundMidLowAt H 20 :=
  brg_face_splitP H 20 (by norm_num) Tree.cnsSetA (t54m_pairsA H 20 (S14.s14_pair27_20 H))
    (fun _ _ R => Tree.cns_uncov_A R) allKeys (fun _ _ c => keyOf_mem_allKeys c)
    (m2_chainPosAt H 20 (by norm_num)) (m3_vsAt H 20 (by norm_num))
    (mrowAt_of_r3 H 20 (by norm_num) (by norm_num) hR3) u20
    (t54m_table20 H (t54m_pairsA H 20 (S14.s14_pair27_20 H)) hK2)
    11 alpha20_rhs t54mCert20A t54mCert20B t54mCert20A_ok t54mCert20B_ok

/-- **Faces of length 21** from the R3 pairs at `21`. -/
theorem t54m_face21 (H : HK.HKData G)
    (hR3 : ∀ k1 k2, keyIsP k1 = true → keyIsP k2 = true → k1 ≤ k2 → R3PairAt H 21 k1 k2) :
    BoundMidLowAt H 21 :=
  brg_face_splitP H 21 (by norm_num) Tree.cnsSetA (t54m_pairsA H 21 (K21.k21_pair27_21 H))
    (fun _ _ R => Tree.cns_uncov_A R) allKeys (fun _ _ c => keyOf_mem_allKeys c)
    (m2_chainPosAt H 21 (by norm_num)) (m3_vsAt H 21 (by norm_num))
    (mrowAt_of_r3 H 21 (by norm_num) (by norm_num) hR3) uW
    (t54m_table H 21 (by norm_num) (by norm_num) (t54m_pairsA H 21 (K21.k21_pair27_21 H)))
    10 alpha21_rhs t54mCert21A t54mCert21B t54mCert21A_ok t54mCert21B_ok

/-- **Faces of length 22** from the R3 pairs at `22`. -/
theorem t54m_face22 (H : HK.HKData G)
    (hR3 : ∀ k1 k2, keyIsP k1 = true → keyIsP k2 = true → k1 ≤ k2 → R3PairAt H 22 k1 k2) :
    BoundMidLowAt H 22 :=
  brg_face_splitP H 22 (by norm_num) Tree.cnsSetA (t54m_pairsA H 22 (S2024.s2024_pair27_22 H))
    (fun _ _ R => Tree.cns_uncov_A R) allKeys (fun _ _ c => keyOf_mem_allKeys c)
    (m2_chainPosAt H 22 (by norm_num)) (m3_vsAt H 22 (by norm_num))
    (mrowAt_of_r3 H 22 (by norm_num) (by norm_num) hR3) uW
    (t54m_table H 22 (by norm_num) (by norm_num) (t54m_pairsA H 22 (S2024.s2024_pair27_22 H)))
    9 alpha22_rhs t54mCert22A t54mCert22B t54mCert22A_ok t54mCert22B_ok

/-- **Faces of length 23** from the R3 pairs at `23`. -/
theorem t54m_face23 (H : HK.HKData G)
    (hR3 : ∀ k1 k2, keyIsP k1 = true → keyIsP k2 = true → k1 ≤ k2 → R3PairAt H 23 k1 k2) :
    BoundMidLowAt H 23 :=
  brg_face_splitP H 23 (by norm_num) Tree.cnsSetA (t54m_pairsA H 23 (S2024.s2024_pair27_23 H))
    (fun _ _ R => Tree.cns_uncov_A R) allKeys (fun _ _ c => keyOf_mem_allKeys c)
    (m2_chainPosAt H 23 (by norm_num)) (m3_vsAt H 23 (by norm_num))
    (mrowAt_of_r3 H 23 (by norm_num) (by norm_num) hR3) uW
    (t54m_table H 23 (by norm_num) (by norm_num) (t54m_pairsA H 23 (S2024.s2024_pair27_23 H)))
    8 alpha23_rhs t54mCert23A t54mCert23B t54mCert23A_ok t54mCert23B_ok

/-- **Faces of length 24** from the R3 pairs at `24`. -/
theorem t54m_face24 (H : HK.HKData G)
    (hR3 : ∀ k1 k2, keyIsP k1 = true → keyIsP k2 = true → k1 ≤ k2 → R3PairAt H 24 k1 k2) :
    BoundMidLowAt H 24 :=
  brg_face_splitP H 24 (by norm_num) Tree.cnsSetA (t54m_pairsA H 24 (S2024.s2024_pair27_24 H))
    (fun _ _ R => Tree.cns_uncov_A R) allKeys (fun _ _ c => keyOf_mem_allKeys c)
    (m2_chainPosAt H 24 (by norm_num)) (m3_vsAt H 24 (by norm_num))
    (mrowAt_of_r3 H 24 (by norm_num) (by norm_num) hR3) uW
    (t54m_table H 24 (by norm_num) (by norm_num) (t54m_pairsA H 24 (S2024.s2024_pair27_24 H)))
    7 alpha24_rhs t54mCert24A t54mCert24B t54mCert24A_ok t54mCert24B_ok

/-- **Faces of length 20 to 24 from the R3 pairs** at `20..24` and the named input `T54MKey2At20` (Table 5.4 for
key 2 at length 20). All other inputs are PROVED. -/
theorem t54m_face20to24 (H : HK.HKData G)
    (hR3 : ∀ n, 20 ≤ n → n ≤ 24 → ∀ k1 k2, keyIsP k1 = true → keyIsP k2 = true → k1 ≤ k2 →
      R3PairAt H n k1 k2)
    (hK2 : T54MKey2At20 H) : ∀ n, 20 ≤ n → n ≤ 24 → BoundMidLowAt H n := by
  intro n h20 h24
  obtain rfl | rfl | rfl | rfl | rfl : n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 := by omega
  · exact t54m_face20 H (hR3 20 le_rfl (by norm_num)) hK2
  · exact t54m_face21 H (hR3 21 (by norm_num) (by norm_num))
  · exact t54m_face22 H (hR3 22 (by norm_num) (by norm_num))
  · exact t54m_face23 H (hR3 23 (by norm_num) (by norm_num))
  · exact t54m_face24 H (hR3 24 (by norm_num) le_rfl)

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.t54m_pairsA
#print axioms Erdos64.Planar.Top.T54M.t54m_face20
#print axioms Erdos64.Planar.Top.T54M.t54m_face21
#print axioms Erdos64.Planar.Top.T54M.t54m_face22
#print axioms Erdos64.Planar.Top.T54M.t54m_face23
#print axioms Erdos64.Planar.Top.T54M.t54m_face24
#print axioms Erdos64.Planar.Top.T54M.t54m_face20to24
