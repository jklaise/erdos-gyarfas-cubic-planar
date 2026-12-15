/-
Erdős Problem 64 for cubic planar graphs: the initial charges of [HK] Section 5.
-/
module

public import Erdos64.Planar.HK.Interface
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Initial charges and Lemma 5.1

Let `H` be a `HKData` structure on `G`. The initial charge of a vertex is `ch v = 4 - deg v = 1`,
and the initial charge of a face `f` is `ch f = 4 - |f|` (`RotationSystem.faceLen`).
Lemma 5.1 of [HK]: the initial charges add up to `8`. The proof uses Euler's formula, the
cubicity (the degree sum is `3 |V| = 2 |E|`) and the face lengths (their sum is `2 |E|`).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The initial charge: `1` for a vertex and `4 - |f|` for a face `f`. -/
noncomputable def ch (H : HK.HKData G) : V ⊕ H.ρ.Face → ℚ
  | Sum.inl _ => 1
  | Sum.inr f => 4 - (H.ρ.faceLen f : ℚ)

/-- [HK] 5.1: the initial charges of the vertices and faces add up to `8`. -/
theorem sum_ch (H : HK.HKData G) : ∑ x, ch H x = 8 := by
  rw [Fintype.sum_sum_type]
  have hE : ∑ f : H.ρ.Face, (H.ρ.faceLen f : ℚ) = 2 * (#G.edgeFinset : ℚ) := by
    exact_mod_cast H.ρ.sum_faceLen_eq_two_mul_card_edgeFinset
  have hdeg : ∑ v : V, G.degree v = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  have hcub : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    rw [Finset.sum_congr rfl (fun v _ => H.cubic v)]
    simp [mul_comm]
  have hEuler : Fintype.card V + Fintype.card H.ρ.Face = #G.edgeFinset + 2 := by
    rw [← H.ρ.numFaces_eq_card, G.edgeFinset_card]
    exact H.euler
  have hEq : (2 * #G.edgeFinset : ℚ) = 3 * Fintype.card V := by
    have : 2 * #G.edgeFinset = 3 * Fintype.card V := by omega
    exact_mod_cast this
  have hF : (Fintype.card V : ℚ) + Fintype.card H.ρ.Face = #G.edgeFinset + 2 := by
    exact_mod_cast hEuler
  have hV : ∑ v : V, ch H (Sum.inl v) = (Fintype.card V : ℚ) := by
    simp [ch]
  have hFs : ∑ f : H.ρ.Face, ch H (Sum.inr f) =
      4 * (Fintype.card H.ρ.Face : ℚ) - 2 * (#G.edgeFinset : ℚ) := by
    simp only [ch, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hE]
    ring
  rw [hV, hFs]
  linarith

end Erdos64.Planar.HK.S5

end
