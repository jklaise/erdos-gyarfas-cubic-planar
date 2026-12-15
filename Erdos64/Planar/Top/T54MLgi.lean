/-
Erdős Problem 64 for cubic planar graphs: `LgiLargeB` from `Exc10` only (agent T54M, 2026-12-04).
-/
module

public import Erdos64.Planar.Top.T54MGlue
public import Erdos64.Planar.Top.T54MKeyU

/-!
# `LgiLargeB H` from `Exc10 H`

`t54m_lgiLargeB` (`T54MGlue.lean`) with the I-72 inputs of the keys 4, 13 and 14 from `T54MKeyU.lean`
(`l72_i72_k4U`, `l72_i72_k13U`, `l72_i72_k14U`, at every face length, given `Exc10 H`).
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **`LgiLargeB H` from `Exc10 H` only.** -/
theorem t54m_lgiLargeB_exc10 (H : HK.HKData G) (hE : Exc10 H) : LgiLargeB H :=
  t54m_lgiLargeB H hE (l72_i72_k4U H hE) (l72_i72_k13U H hE) (l72_i72_k14U H hE)

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.t54m_lgiLargeB_exc10
