/-
Erdős Problem 64 for cubic planar graphs: the pair (6,12) through the generic core (Track TDX, test of the core).
-/
module

public import Erdos64.Planar.HK.S3.TdxPairCore
public import Erdos64.Planar.HK.S3.TdxBridge612

/-!
# (6,12) through the generic core

The (6,12) runs of `TdxRun612S.lean` as the data of a pair file for `tdx_pairOK_of_runs`. The run checks come from
`tdxRuns612_ok` (no new kernel check of the trees). The cover and the type facts are one `decide +kernel` each.
The result holds for every `Lmin`.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3 Erdos64.Planar.HK.S3.Tree.Shorten

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem tdx_runs612_chk : tdxRuns612.all (tdxRunChk 6 12) = true := by
  rw [List.all_eq_true]
  intro r hr
  have h := tdxRuns612_ok r hr
  unfold chkRun612 at h
  unfold tdxRunChk
  rw [tdx_T1_612, tdx_T2_612]
  simp [h.1, h.2]

theorem tdx_cover612G : tdxCoverG 6 12 tdxRuns612 = true := by decide +kernel

theorem tdx_data612 : tdxPairData 6 12 = true := by decide +kernel

/-- (6,12) through the generic core, for every `Lmin`. -/
theorem tdx_pairOK_612G (H : HK.HKData G) (Lmin : ℕ) : TdxPairOK H Lmin 6 12 :=
  tdx_pairOK_of_runs H Lmin 6 12 tdxRuns612 tdx_runs612_chk tdx_cover612G tdx_data612

#print axioms tdx_pairOK_612G

end Erdos64.Planar.HK.S3.Tree
