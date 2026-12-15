/-
Erdős Problem 64 for cubic planar graphs: Lemma 5.2 for `3`-faces, the tables in the
flag-parametrized form.
-/
module

public import Erdos64.Planar.HK.S5.Three2

/-!
# Lemma 5.2 for `3`-faces: the direct table and the own amounts

`T3 p q r v4 P5` is `dir3` with the two geometric flags as parameters: `v4` is the value of
Rule 4(b) (used only when `10 ≤ p`), and `P5` is the Rule 5(b) condition (used only for
`9` and `≥ 11`). `dir3_eq_T3` identifies `dir3` with `T3`.

`ownVal_three_eq`: the own amount of a `3`-face vertex is `0` on the patterns `P12, P13, P14`
and `1/3` otherwise. It does not depend on the Rule 14(b) condition.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical

/-- The direct table of a `3`-face (the body of `dir3`), with the Rule 4(b) value `v4` and the
Rule 5(b) condition `P5` as parameters. `p, q, r` are the neighbour lengths read from the dart. -/
noncomputable def T3 (p q r : ℕ) (v4 : ℚ) (P5 : Prop) : ℚ :=
  if arr p q r (fun t => 11 ≤ t) (fun t => 11 ≤ t) (fun t => 11 ≤ t) ∨
      arr p q r (fun t => t = 10) (fun t => t = 10) (fun t => 10 ≤ t) then 1 / 3
  else if arr p q r (fun t => t = 10) (fun t => 11 ≤ t) (fun t => 11 ≤ t) then
    (if p = 10 then 1 / 5 else if 11 ≤ p then 2 / 5 else 0)
  else if arr p q r (fun t => t = 9) (fun t => 11 ≤ t) (fun t => 11 ≤ t) then
    (if 11 ≤ p then 1 / 2 else 0)
  else if arr p q r (fun t => t = 5) (fun t => 10 ≤ t) (fun t => 10 ≤ t) then
    (if 10 ≤ p then v4 else 0)
  else if arr p q r (fun t => t = 5) (fun t => t = 9) (fun t => 11 ≤ t) then
    (if P5 then (if p = 9 then 0 else if 11 ≤ p then 1 else 0)
      else (if p = 9 then 1 / 6 else if 11 ≤ p then 5 / 6 else 0))
  else if arr p q r (fun t => t = 6) (fun t => t = 9) (fun t => 11 ≤ t) then
    (if p = 9 then 1 / 6 else if 11 ≤ p then 5 / 6 else 0)
  else if arr p q r (fun t => t = 6) (fun t => 10 ≤ t) (fun t => 10 ≤ t) then
    (if 10 ≤ p then 1 / 2 else 0)
  else if arr p q r (fun t => t = 6) (fun t => t = 6) (fun t => 10 ≤ t) then
    (if 10 ≤ p then 4 / 3 else 0)
  else if arr p q r (fun t => t = 6) (fun t => t = 6) (fun t => t = 9) then
    (if p = 9 then 2 / 3 else 0)
  else 0

/-- `dir3` is `T3` at the neighbour lengths of the dart, with the Rule 4(b) value and the Rule 5(b)
condition read from the dart. -/
theorem dir3_eq_T3 (H : HK.HKData G) (d : G.Dart) :
    dir3 H d = T3 (nz H d 0) (nz H d 1) (nz H d 2)
      (if R4bcond H d then amt4b H d else 1 / 2) (R5bcond H d) := by
  unfold dir3 T3
  rfl

/-- The own amount of a `3`-face vertex: `1/3`, unless the two other faces at the vertex have
the sizes of the Rule 12–14 patterns (then `0`). The Rule 14(b) condition plays no role. -/
theorem ownVal_three_eq (b c : ℕ) (r : Prop) :
    ownVal 3 b c r =
      if (9 ≤ b ∧ 9 ≤ c) ∨ (b = 6 ∧ 9 ≤ c) ∨ (c = 6 ∧ 9 ≤ b) ∨ (b = 5 ∧ 9 ≤ c) ∨
          (c = 5 ∧ 9 ≤ b) then 0 else 1 / 3 := by
  unfold ownVal P12 P13 P14
  split_ifs <;> simp_all <;> omega

end Erdos64.Planar.HK.S5

end
