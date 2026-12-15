/-
Erdős Problem 64 for cubic planar graphs: R3 at face length 18 for the 63 pairs of `N1RestAt` (agent R3P, generated
by `R3P/scripts/r3p_asm18.py`).
-/
module

public import Erdos64.Planar.HK.S4.R3ShortTop
import Erdos64.Planar.HK.S4.R3S.R3S_1_11
import Erdos64.Planar.HK.S4.R3S.R3S_1_12
import Erdos64.Planar.HK.S4.R3S.R3E18_2_5
import Erdos64.Planar.HK.S4.R3S.R3E18_2_8
import Erdos64.Planar.HK.S4.R3S.R3P18_2_11
import Erdos64.Planar.HK.S4.R3S.R3S_2_12
import Erdos64.Planar.HK.S4.R3S.R3S_4_11
import Erdos64.Planar.HK.S4.R3S.R3S_4_12
import Erdos64.Planar.HK.S4.R3S.R3E18_5_5
import Erdos64.Planar.HK.S4.R3S.R3S_5_11
import Erdos64.Planar.HK.S4.R3S.R3S_5_12
import Erdos64.Planar.HK.S4.R3S.R3S_6_11
import Erdos64.Planar.HK.S4.R3S.R3S_6_12
import Erdos64.Planar.HK.S4.R3S.R3S_7_11
import Erdos64.Planar.HK.S4.R3S.R3P18_7_12
import Erdos64.Planar.HK.S4.R3S.R3S_8_11
import Erdos64.Planar.HK.S4.R3S.R3S_8_12
import Erdos64.Planar.HK.S4.R3S.R3S_9_11
import Erdos64.Planar.HK.S4.R3S.R3S_9_12
import Erdos64.Planar.HK.S4.R3S.R3S_10_11
import Erdos64.Planar.HK.S4.R3S.R3S_10_12
import Erdos64.Planar.HK.S4.R3S.R3P18_11_11
import Erdos64.Planar.HK.S4.R3S.R3P18_11_12
import Erdos64.Planar.HK.S4.R3S.R3S_11_13
import Erdos64.Planar.HK.S4.R3S.R3S_11_14
import Erdos64.Planar.HK.S4.R3S.R3S_11_15
import Erdos64.Planar.HK.S4.R3S.R3S_11_16
import Erdos64.Planar.HK.S4.R3S.R3S_11_17
import Erdos64.Planar.HK.S4.R3S.R3S_11_18
import Erdos64.Planar.HK.S4.R3S.R3S_11_19
import Erdos64.Planar.HK.S4.R3S.R3S_11_20
import Erdos64.Planar.HK.S4.R3S.R3S_11_21
import Erdos64.Planar.HK.S4.R3S.R3S_11_24
import Erdos64.Planar.HK.S4.R3S.R3S_11_27
import Erdos64.Planar.HK.S4.R3S.R3S_11_28
import Erdos64.Planar.HK.S4.R3S.R3S_11_29
import Erdos64.Planar.HK.S4.R3S.R3S_11_30
import Erdos64.Planar.HK.S4.R3S.R3S_11_31
import Erdos64.Planar.HK.S4.R3S.R3S_11_32
import Erdos64.Planar.HK.S4.R3S.R3S_11_33
import Erdos64.Planar.HK.S4.R3S.R3S_11_34
import Erdos64.Planar.HK.S4.R3S.R3S_11_35
import Erdos64.Planar.HK.S4.R3S.R3S_12_12
import Erdos64.Planar.HK.S4.R3S.R3S_12_13
import Erdos64.Planar.HK.S4.R3S.R3S_12_14
import Erdos64.Planar.HK.S4.R3S.R3S_12_15
import Erdos64.Planar.HK.S4.R3S.R3S_12_16
import Erdos64.Planar.HK.S4.R3S.R3S_12_17
import Erdos64.Planar.HK.S4.R3S.R3S_12_18
import Erdos64.Planar.HK.S4.R3S.R3S_12_19
import Erdos64.Planar.HK.S4.R3S.R3S_12_20
import Erdos64.Planar.HK.S4.R3S.R3S_12_21
import Erdos64.Planar.HK.S4.R3S.R3S_12_24
import Erdos64.Planar.HK.S4.R3S.R3S_12_27
import Erdos64.Planar.HK.S4.R3S.R3S_12_28
import Erdos64.Planar.HK.S4.R3S.R3S_12_29
import Erdos64.Planar.HK.S4.R3S.R3S_12_30
import Erdos64.Planar.HK.S4.R3S.R3S_12_31
import Erdos64.Planar.HK.S4.R3S.R3S_12_32
import Erdos64.Planar.HK.S4.R3S.R3S_12_33
import Erdos64.Planar.HK.S4.R3S.R3S_12_34
import Erdos64.Planar.HK.S4.R3S.R3S_12_35
import Erdos64.Planar.HK.S4.R3S.R3E18_28_30

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The 63 sorted `=F` pairs of `N1RestAt`: the pairs with key 11 or 12 and the 4 survivor pairs. -/
def n1RestList18 : List (ℕ × ℕ) := [(1, 11), (1, 12), (2, 5), (2, 8), (2, 11), (2, 12), (4, 11), (4, 12), (5, 5), (5, 11), (5, 12), (6, 11), (6, 12), (7, 11), (7, 12), (8, 11), (8, 12), (9, 11), (9, 12), (10, 11), (10, 12), (11, 11), (11, 12), (11, 13), (11, 14), (11, 15), (11, 16), (11, 17), (11, 18), (11, 19), (11, 20), (11, 21), (11, 24), (11, 27), (11, 28), (11, 29), (11, 30), (11, 31), (11, 32), (11, 33), (11, 34), (11, 35), (12, 12), (12, 13), (12, 14), (12, 15), (12, 16), (12, 17), (12, 18), (12, 19), (12, 20), (12, 21), (12, 24), (12, 27), (12, 28), (12, 29), (12, 30), (12, 31), (12, 32), (12, 33), (12, 34), (12, 35), (28, 30)]

/-- **R3 at face length 18 for the pairs of `n1RestList18`** (`R3PairAt H 18 k1 k2`, unfolded). -/
theorem r3N18 (H : HK.HKData G) (k1 k2 : ℕ) (hk : (k1, k2) ∈ n1RestList18) :
    ∀ (f : H.ρ.Face) (c1 c2 : Cluster H f) (o a : ℕ), o < 4 → c1.T = tdxT1 k1 o →
      c2.T = tdxT2 k2 o → H.ρ.faceLen f = 18 → tdxM k1 ≤ a → a + tdxM k2 ≤ 18 →
      c2.d₀ = H.ρ.fdart c1.d₀ a → c1 ∈ PiF H f → c2 ∈ PiF H f →
      ∀ (v : Fin c1.T.n) (w : Fin c2.T.n), c1.φ v = c2.φ w → c1.φ v ∈ H.ρ.faceVerts f := by
  simp only [n1RestList18, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hk
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact r3S_1_11_pair H 18 (by norm_num)
  · exact r3S_1_12_pair H 18 (by norm_num)
  · exact r3S_2_5_n18_pair H
  · exact r3S_2_8_n18_pair H
  · exact r3P18_2_11_pair H
  · exact r3S_2_12_n18_pair H
  · exact r3S_4_11_pair H 18 (by norm_num)
  · exact r3S_4_12_pair H 18 (by norm_num)
  · exact r3S_5_5_n18_pair H
  · exact r3S_5_11_n18_pair H
  · exact r3S_5_12_n18_pair H
  · exact r3S_6_11_pair H 18 (by norm_num)
  · exact r3S_6_12_pair H 18 (by norm_num)
  · exact r3S_7_11_n18_pair H
  · exact r3P18_7_12_pair H
  · exact r3S_8_11_n18_pair H
  · exact r3S_8_12_n18_pair H
  · exact r3S_9_11_n18_pair H
  · exact r3S_9_12_pair H 18 (by norm_num)
  · exact r3S_10_11_pair H 18 (by norm_num)
  · exact r3S_10_12_pair H 18 (by norm_num)
  · exact r3P18_11_11_pair H
  · exact r3P18_11_12_pair H
  · exact r3S_11_13_pair H 18 (by norm_num)
  · exact r3S_11_14_pair H 18 (by norm_num)
  · exact r3S_11_15_pair H 18 (by norm_num)
  · exact r3S_11_16_pair H 18 (by norm_num)
  · exact r3S_11_17_pair H 18 (by norm_num)
  · exact r3S_11_18_n18_pair H
  · exact r3S_11_19_pair H 18 (by norm_num)
  · exact r3S_11_20_pair H 18 (by norm_num)
  · exact r3S_11_21_pair H 18 (by norm_num)
  · exact r3S_11_24_pair H 18 (by norm_num)
  · exact r3S_11_27_n18_pair H
  · exact r3S_11_28_pair H 18 (by norm_num)
  · exact r3S_11_29_pair H 18 (by norm_num)
  · exact r3S_11_30_pair H 18 (by norm_num)
  · exact r3S_11_31_pair H 18 (by norm_num)
  · exact r3S_11_32_pair H 18 (by norm_num)
  · exact r3S_11_33_pair H 18 (by norm_num)
  · exact r3S_11_34_pair H 18 (by norm_num)
  · exact r3S_11_35_pair H 18 (by norm_num)
  · exact r3S_12_12_n18_pair H
  · exact r3S_12_13_pair H 18 (by norm_num)
  · exact r3S_12_14_pair H 18 (by norm_num)
  · exact r3S_12_15_pair H 18 (by norm_num)
  · exact r3S_12_16_pair H 18 (by norm_num)
  · exact r3S_12_17_pair H 18 (by norm_num)
  · exact r3S_12_18_pair H 18 (by norm_num)
  · exact r3S_12_19_pair H 18 (by norm_num)
  · exact r3S_12_20_pair H 18 (by norm_num)
  · exact r3S_12_21_pair H 18 (by norm_num)
  · exact r3S_12_24_pair H 18 (by norm_num)
  · exact r3S_12_27_pair H 18 (by norm_num)
  · exact r3S_12_28_pair H 18 (by norm_num)
  · exact r3S_12_29_pair H 18 (by norm_num)
  · exact r3S_12_30_pair H 18 (by norm_num)
  · exact r3S_12_31_pair H 18 (by norm_num)
  · exact r3S_12_32_pair H 18 (by norm_num)
  · exact r3S_12_33_pair H 18 (by norm_num)
  · exact r3S_12_34_pair H 18 (by norm_num)
  · exact r3S_12_35_pair H 18 (by norm_num)
  · exact r3S_28_30_n18_pair H

end Erdos64.Planar.HK.S3.Tree

end

#print axioms Erdos64.Planar.HK.S3.Tree.r3N18
