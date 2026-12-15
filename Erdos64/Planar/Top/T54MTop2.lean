/-
Erdős Problem 64 for cubic planar graphs: faces of length 20 to 24 from the R3 pairs alone (agent T54M,
2026-12-03).
-/
module

public import Erdos64.Planar.Top.T54MTop
public import Erdos64.Planar.Top.T54MKey2B

/-!
# Faces of length 20 to 24 from the R3 pairs

`t54m_key2At20 : T54MKey2At20 H` (PROVED: `t54m_key2` at length 20). Hence `t54m_face20to24_r3`: the sizes 20..24
of `BoundMidLow` from the R3 pairs at 20..24 alone.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The named input for key 2 at length 20 is PROVED.** -/
theorem t54m_key2At20 (H : HK.HKData G) : T54MKey2At20 H := by
  intro d₀ hd c hc k m hk hT
  rw [List.mem_singleton] at hk
  subst hk
  exact t54m_key2 H 20 hd (by norm_num) (by norm_num) c hc m hT

/-- **Faces of length 20 to 24 from the R3 pairs alone.** -/
theorem t54m_face20to24_r3 (H : HK.HKData G)
    (hR3 : ∀ n, 20 ≤ n → n ≤ 24 → ∀ k1 k2, keyIsP k1 = true → keyIsP k2 = true → k1 ≤ k2 →
      R3PairAt H n k1 k2) : ∀ n, 20 ≤ n → n ≤ 24 → BoundMidLowAt H n :=
  t54m_face20to24 H hR3 (t54m_key2At20 H)

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.t54m_key2At20
#print axioms Erdos64.Planar.Top.T54M.t54m_face20to24_r3
