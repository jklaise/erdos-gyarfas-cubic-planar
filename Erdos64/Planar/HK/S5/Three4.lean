/-
Erdős Problem 64 for cubic planar graphs: Lemma 5.2 for `3`-faces, the arithmetic core.
-/
module

public import Erdos64.Planar.HK.S5.Three3

/-!
# Lemma 5.2 for `3`-faces: the arithmetic core

For a `3`-face with neighbour lengths `a, b, c` at positions `0, 1, 2`, the three direct tables
are `T3 a b c`, `T3 b c a`, `T3 c a b`, the three own amounts are `ownF a c`, `ownF b a`,
`ownF c b`, and the link legs are `la, lb, lc`. `three_arith` states that the charge
`1 - (outflows) + (own amounts)` is at most `0`, under the exclusions of `Three2` and the
link facts of `Three` and `Three2` (stated as hypotheses here).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

/-- The own amount of a `3`-face vertex, from the sizes `x, y` of the other two faces. -/
noncomputable def ownF (x y : ℕ) : ℚ :=
  if (9 ≤ x ∧ 9 ≤ y) ∨ (x = 6 ∧ 9 ≤ y) ∨ (y = 6 ∧ 9 ≤ x) ∨ (x = 5 ∧ 9 ≤ y) ∨
      (y = 5 ∧ 9 ≤ x) then 0 else 1 / 3

/-- A neighbour length of a `3`-face is `5`, `6`, `9`, `10`, or `11 + k`. -/
theorem three_class (x : ℕ) (h3 : 3 ≤ x) (h0 : x ≠ 3) (h4 : x ≠ 4) (h7 : x ≠ 7)
    (h8 : x ≠ 8) : x = 5 ∨ x = 6 ∨ x = 9 ∨ x = 10 ∨ ∃ k, x = 11 + k := by
  rcases (show x = 5 ∨ x = 6 ∨ x = 9 ∨ x = 10 ∨ 11 ≤ x by omega) with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x - 11, by omega⟩)))

set_option maxHeartbeats 1000000 in
/-- The arithmetic core of Lemma 5.2 for `3`-faces. -/
theorem three_arith (a b c : ℕ) (va vb vc la lb lc : ℚ) (P5 : Prop)
    (ha3 : 3 ≤ a) (ha0 : a ≠ 3) (ha4 : a ≠ 4) (ha7 : a ≠ 7) (ha8 : a ≠ 8)
    (hb3 : 3 ≤ b) (hb0 : b ≠ 3) (hb4 : b ≠ 4) (hb7 : b ≠ 7) (hb8 : b ≠ 8)
    (hc3 : 3 ≤ c) (hc0 : c ≠ 3) (hc4 : c ≠ 4) (hc7 : c ≠ 7) (hc8 : c ≠ 8)
    (hab : a + b ≠ 11) (hab' : a + b ≠ 19) (hbc : b + c ≠ 11) (hbc' : b + c ≠ 19)
    (hca : c + a ≠ 11) (hca' : c + a ≠ 19)
    (hab5 : ¬ (a = 5 ∧ b = 5)) (hab9 : ¬ (a = 9 ∧ b = 9))
    (hbc5 : ¬ (b = 5 ∧ c = 5)) (hbc9 : ¬ (b = 9 ∧ c = 9))
    (hca5 : ¬ (c = 5 ∧ a = 5)) (hca9 : ¬ (c = 9 ∧ a = 9))
    (h4a : a = 5 → 10 ≤ b → 10 ≤ c → vb + vc = 1)
    (h4b : b = 5 → 10 ≤ c → 10 ≤ a → vc + va = 1)
    (h4c : c = 5 → 10 ≤ a → 10 ≤ b → va + vb = 1)
    (hla : 0 ≤ la) (hlb : 0 ≤ lb) (hlc : 0 ≤ lc)
    (hl1 : a = 6 → b = 9 → c = 6 → 2 / 3 ≤ la)
    (hl2 : b = 6 → c = 9 → a = 6 → 2 / 3 ≤ lb)
    (hl3 : c = 6 → a = 9 → b = 6 → 2 / 3 ≤ lc)
    (hl4 : a = 6 → b = 6 → c = 6 → 2 ≤ la + lb + lc) :
    1 - (T3 a b c va P5 + la + (T3 b c a vb P5 + lb) + (T3 c a b vc P5 + lc)) +
      (ownF a c + ownF b a + ownF c b) ≤ 0 := by
  have h9 : ∀ k : ℕ, 9 ≤ 11 + k := fun k => by omega
  have h10 : ∀ k : ℕ, 10 ≤ 11 + k := fun k => by omega
  have h11 : ∀ k : ℕ, 11 ≤ 11 + k := fun k => by omega
  have n3 : ∀ k : ℕ, 11 + k ≠ 3 := fun k => by omega
  have n4 : ∀ k : ℕ, 11 + k ≠ 4 := fun k => by omega
  have n5 : ∀ k : ℕ, 11 + k ≠ 5 := fun k => by omega
  have n6 : ∀ k : ℕ, 11 + k ≠ 6 := fun k => by omega
  have n9 : ∀ k : ℕ, 11 + k ≠ 9 := fun k => by omega
  have n10 : ∀ k : ℕ, 11 + k ≠ 10 := fun k => by omega
  by_cases hP : P5
  · rcases three_class a ha3 ha0 ha4 ha7 ha8 with rfl | rfl | rfl | rfl | ⟨ka, rfl⟩ <;>
    rcases three_class b hb3 hb0 hb4 hb7 hb8 with rfl | rfl | rfl | rfl | ⟨kb, rfl⟩ <;>
    rcases three_class c hc3 hc0 hc4 hc7 hc8 with rfl | rfl | rfl | rfl | ⟨kc, rfl⟩ <;>
    simp only [T3, arr, ownF, hP, ite_true, ite_false, h9, h10, h11, n3, n4, n5, n6, n9,
      n10] at * <;>
    (try norm_num at *) <;> linarith
  · rcases three_class a ha3 ha0 ha4 ha7 ha8 with rfl | rfl | rfl | rfl | ⟨ka, rfl⟩ <;>
    rcases three_class b hb3 hb0 hb4 hb7 hb8 with rfl | rfl | rfl | rfl | ⟨kb, rfl⟩ <;>
    rcases three_class c hc3 hc0 hc4 hc7 hc8 with rfl | rfl | rfl | rfl | ⟨kc, rfl⟩ <;>
    simp only [T3, arr, ownF, hP, ite_true, ite_false, h9, h10, h11, n3, n4, n5, n6, n9,
      n10] at * <;>
    (try norm_num at *) <;> linarith

end Erdos64.Planar.HK.S5

end
