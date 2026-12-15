/-
Erdős Problem 64 for cubic planar graphs: the family member of the pair (6,12) in the bridge (Track TDX).
-/
module

public import Erdos64.Planar.HK.S3.TdxBridge
public import Erdos64.Planar.HK.S3.TdxWPair612

/-!
# The member (6,12) of the per-pair family

`tdx_pairOK_612`: the per-pair statement `TdxPairOK H Lmin 6 12` holds for every `Lmin ≥ 5`, from
`tdx_pair612_all`. The oriented types `tdxT1 6 o`, `tdxT2 12 o` are `T1o o`, `T2o o`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem tdx_T1_612 (o : ℕ) : tdxT1 6 o = T1o o := by
  unfold tdxT1 tdxKeyT T1o
  by_cases h : 2 ≤ o
  · rw [if_pos (by simpa using h), if_pos h]
    rfl
  · rw [if_neg (by simpa using h), if_neg h]
    rfl

theorem tdx_T2_612 (o : ℕ) : tdxT2 12 o = T2o o := by
  unfold tdxT2 tdxKeyT T2o
  by_cases h : o % 2 = 1
  · rw [if_pos (by simpa using h), if_pos h]
    rfl
  · rw [if_neg (by simpa using h), if_neg h]
    rfl

/-- **The family member (6,12)**, for every face length `L ≥ Lmin ≥ 5`. -/
theorem tdx_pairOK_612 (H : HK.HKData G) (Lmin : ℕ) (h5 : 5 ≤ Lmin) : TdxPairOK H Lmin 6 12 := by
  intro f c1 c2 o L a ho hc1 hc2 hL hLmin haL hov hd hPi1 hPi2
  exfalso
  rw [tdx_T1_612, tdx_T2_612, tdx_T1o_len, tdx_T2o_len] at hov
  rw [tdx_T1_612] at hc1
  rw [tdx_T2_612] at hc2
  exact tdx_pair612_all c1 c2 o L a ho hc1 hc2 hL (by omega) haL (by omega) hd hPi1 hPi2

#print axioms tdx_pairOK_612

end Erdos64.Planar.HK.S3.Tree
