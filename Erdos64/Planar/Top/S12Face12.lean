/-
Erdős Problem 64 for cubic planar graphs: faces of length 12 with no conditions (agent S12, 2026-12-02).
-/
module

public import Erdos64.Planar.Top.S12MRow
public import Erdos64.Planar.Top.S12T54

/-!
# Faces of length 12 (`BoundMidLowAt H 12`), with no conditions

`brg_face_splitP` (`BrgSplit.lean`) at length 12 with:
* the pairs and the T-list of `Brg12.lean` (`pairs12_ok`, `uncov12`, `keyOf_mem12`);
* M-2 (`m2_chainPosAt`) and M-3 (`m3_vsAt`);
* the M-row at 12 (`s12_mrow`, `S12MRow.lean`);
* the charge table `u12 = (3/2, 7/2, 1, 4)` for the keys 1-4 (`s12_chfTable`, `S12T54.lean`);
* two new LP certificates for `u12`: leaf A (`=P` count at most 1) dual `(cap, count) = (1/6, 2)`, leaf B
  (`=P` count at least 2, with the M-row `∑ M x ≤ 3`) dual `(cap, count, M) = (1/6, 0, 2/3)`. Both are tight
  (combination `4` against the target `12 - 4 - 12/3 = 4`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.S12

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Leaf A (`=P` count at most `1`): rows `[cap, count]`. -/
def cert12A' : Cert := .dual [1 / 6, 2]

/-- Leaf B (`=P` count at least `2`): rows `[cap, count, M]`. -/
def cert12B' : Cert := .dual [1 / 6, 0, 2 / 3]

theorem cert12A'_ok : cert12A'.ok allowed12 (fun j => u12 j - 1 / 3 * (Tree.tdxM j : ℚ))
    (((12 : ℕ) : ℚ) - 4 - 1 / 3 * ((12 : ℕ) : ℚ)) [capRow Tree.tdxM 12, loRow pForm 1] = true := by
  decide +kernel

theorem cert12B'_ok : cert12B'.ok allowed12 (fun j => u12 j - 1 / 3 * (Tree.tdxM j : ℚ))
    (((12 : ℕ) : ℚ) - 4 - 1 / 3 * ((12 : ℕ) : ℚ)) [capRow Tree.tdxM 12, hiRow pForm 1, mRowB 3] = true := by
  decide +kernel

/-- **Faces of length 12** (the size-12 part of `BoundMidLow`), with no conditions. -/
theorem s12_face12 (H : HK.HKData G) : BoundMidLowAt H 12 :=
  brg_face_splitP H 12 (by norm_num) {p | p ∈ pairs12} (pairs12_ok H) (fun _ hf R => uncov12 H hf R)
    allowed12 (fun _ hf c => keyOf_mem12 H hf c) (m2_chainPosAt H 12 (by norm_num))
    (m3_vsAt H 12 (by norm_num)) (s12_mrow H) u12 (s12_chfTable H) 3 alpha12_rhs cert12A' cert12B'
    cert12A'_ok cert12B'_ok

end Erdos64.Planar.Top.S12

end

#print axioms Erdos64.Planar.Top.S12.cert12A'_ok
#print axioms Erdos64.Planar.Top.S12.cert12B'_ok
#print axioms Erdos64.Planar.Top.S12.s12_face12
