/-
Erdős Problem 64 for cubic planar graphs: the Table 5.4 inputs of keys 16 and 21 for BR10 (agent T54M, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.BR10Top2
public import Erdos64.Planar.Top.T54MK16
public import Erdos64.Planar.Top.T54MK21

/-!
# Keys 16 and 21 at the face length 33

`t54m_key16` and `t54m_key21` hold at every face length `≥ 11`, so the two named inputs `h16`, `h21` of
`br10_mid` / `br10_boundMidR10` (`Top/BR10Top2.lean`) are discharged: `t54m_br10_mid` and `t54m_br10_boundMidR10`
have the same conclusions without them.
-/

@[expose] public section

namespace Erdos64.Planar.Top.T54M

open SimpleGraph Finset HK.S5 HK.S3 Top.Brg L72 Top.BR10

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The input `h16` of BR10: key 16 at `16/3` at the face length 33. -/
theorem t54m_h16 (H : HK.HKData G) : ChfTableAt H 33 [16] (fun _ => 16 / 3) := by
  intro d₀ hd c hc k m hk hT
  rw [List.mem_singleton] at hk
  subst hk
  exact t54m_key16 H d₀ (by omega) c hc m hT

/-- The input `h21` of BR10: key 21 at `8/3` at the face length 33. -/
theorem t54m_h21 (H : HK.HKData G) : ChfTableAt H 33 [21] (fun _ => 8 / 3) := by
  intro d₀ hd c hc k m hk hT
  rw [List.mem_singleton] at hk
  subst hk
  exact t54m_key21 H d₀ (by omega) c hc m hT

/-- **`br10_mid` without the inputs `h16`, `h21`.** -/
theorem t54m_br10_mid (H : HK.HKData G) (hE : Exc10 H)
    (h27 : ∀ n, (25 ≤ n ∧ n ≤ 31) ∨ (50 ≤ n ∧ n ≤ 63) → TdxPairAt H n 27 27)
    (hR3 : ∀ n, (25 ≤ n ∧ n ≤ 31) ∨ (57 ≤ n ∧ n ≤ 63) → R3PairsAt H n)
    (hMW : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → MRowAtW H n)
    (hF : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27Fam H n)
    (hBA : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27BndA H n 2)
    (hBP : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27BndP H n (13 / 3))
    (hK1 : ∀ n, (33 ≤ n ∧ n ≤ 42) ∨ (65 ≤ n ∧ n ≤ 68) → Key1R10At H n)
    (hEnd33 : R10EndAt H 33 br10vm33) (hEnd34 : R10EndAt H 34 br10vm34) (hEnd35 : R10EndAt H 35 br10vm35)
    (hEnd36 : R10EndAt H 36 br10vm36) (hEnd37 : R10EndAt H 37 br10vm37) (hEnd38 : R10EndAt H 38 br10vm38)
    (hEnd39 : R10EndAt H 39 br10vm39) (hEnd65 : R10EndAt H 65 br10vm65) (hEnd66 : R10EndAt H 66 br10vm66)
    (hEnd67 : R10EndAt H 67 br10vm67) (hEnd68 : R10EndAt H 68 br10vm68) (hEnd69 : R10EndAt H 69 br10vm69)
    (hEnd70 : R10EndAt H 70 br10vm70) (hEnd71 : R10EndAt H 71 br10vm71) :
    ∀ n, 25 ≤ n → n ≤ 71 → BoundMidR10At H n :=
  br10_mid H hE h27 hR3 hMW hF hBA hBP hK1 hEnd33 hEnd34 hEnd35 hEnd36 hEnd37 hEnd38 hEnd39 hEnd65 hEnd66 hEnd67
    hEnd68 hEnd69 hEnd70 hEnd71 (t54m_h16 H) (t54m_h21 H)

/-- **`br10_boundMidR10` without the inputs `h16`, `h21`.** -/
theorem t54m_br10_boundMidR10 (H : HK.HKData G) (hE : Exc10 H)
    (h27 : ∀ n, (25 ≤ n ∧ n ≤ 31) ∨ (50 ≤ n ∧ n ≤ 63) → TdxPairAt H n 27 27)
    (hR3 : ∀ n, (25 ≤ n ∧ n ≤ 31) ∨ (57 ≤ n ∧ n ≤ 63) → R3PairsAt H n)
    (hMW : ∀ n, (33 ≤ n ∧ n ≤ 56) ∨ (65 ≤ n ∧ n ≤ 71) → MRowAtW H n)
    (hF : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27Fam H n)
    (hBA : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27BndA H n 2)
    (hBP : ∀ n, (33 ≤ n ∧ n ≤ 49) ∨ (65 ≤ n ∧ n ≤ 71) → Repl27BndP H n (13 / 3))
    (hK1 : ∀ n, (33 ≤ n ∧ n ≤ 42) ∨ (65 ≤ n ∧ n ≤ 68) → Key1R10At H n)
    (hEnd33 : R10EndAt H 33 br10vm33) (hEnd34 : R10EndAt H 34 br10vm34) (hEnd35 : R10EndAt H 35 br10vm35)
    (hEnd36 : R10EndAt H 36 br10vm36) (hEnd37 : R10EndAt H 37 br10vm37) (hEnd38 : R10EndAt H 38 br10vm38)
    (hEnd39 : R10EndAt H 39 br10vm39) (hEnd65 : R10EndAt H 65 br10vm65) (hEnd66 : R10EndAt H 66 br10vm66)
    (hEnd67 : R10EndAt H 67 br10vm67) (hEnd68 : R10EndAt H 68 br10vm68) (hEnd69 : R10EndAt H 69 br10vm69)
    (hEnd70 : R10EndAt H 70 br10vm70) (hEnd71 : R10EndAt H 71 br10vm71) :
    BoundMidR10 H :=
  br10_boundMidR10 H hE h27 hR3 hMW hF hBA hBP hK1 hEnd33 hEnd34 hEnd35 hEnd36 hEnd37 hEnd38 hEnd39 hEnd65 hEnd66
    hEnd67 hEnd68 hEnd69 hEnd70 hEnd71 (t54m_h16 H) (t54m_h21 H)

end Erdos64.Planar.Top.T54M

end

#print axioms Erdos64.Planar.Top.T54M.t54m_h16
#print axioms Erdos64.Planar.Top.T54M.t54m_h21
#print axioms Erdos64.Planar.Top.T54M.t54m_br10_mid
#print axioms Erdos64.Planar.Top.T54M.t54m_br10_boundMidR10
