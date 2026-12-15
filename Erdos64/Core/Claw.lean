/-
Erdős Problem 64, chord-diagram core: a diagram with no claw has a cycle of length `2 ^ k`.
This file does not use Mathlib.
-/
module

public import Erdos64.Core.Triples
public import Erdos64.Core.Root

/-!
# A diagram with no claw has a cycle of length `2 ^ k`

Source: `CORE_2026-11-12.md`, §5.4 (the corollary of Theorem H for claw-free cubic graphs).

`Erdos64.exists_isCyc_two_pow_of_clawFree`: a cycle with `V ≥ 4` vertices, one chord at each vertex
and no claw has a cycle of length `2 ^ k` with `k ≥ 2`.
-/

@[expose] public section

namespace Erdos64

/-- The Hamiltonian cycle of a diagram on `4` positions is a cycle of length `4`. -/
theorem isCyc_four (σ : Nat → Nat) : IsCyc (DAdj 4 σ) [0, 1, 2, 3] := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, trivial⟩ <;> unfold DAdj <;> omega
  · intro a b ha hb
    have ea : a = 0 := by simpa using ha.symm
    have eb : b = 3 := by simpa using hb.symm
    subst ea
    subst eb
    unfold DAdj
    omega

/-- A cycle with `V ≥ 4` vertices, one chord at each vertex and no claw has a cycle of length
`2 ^ k` with `k ≥ 2`. -/
theorem exists_isCyc_two_pow_of_clawFree {V : Nat} {σ : Nat → Nat} (hV : 4 ≤ V)
    (hd : IsDiagram V σ) (hn : ∀ i, i < V → σ i ≠ i) (hc : ClawFree V σ) :
    ∃ l, IsCyc (DAdj V σ) l ∧ ∃ k, 2 ≤ k ∧ l.length = 2 ^ k := by
  by_cases h4 : V = 4
  · subst h4
    exact ⟨[0, 1, 2, 3], isCyc_four σ, 2, Nat.le_refl 2, by decide⟩
  · rcases isTriples_rot_or_four_cycle (by omega) hd hn hc with ⟨l, hl, hlen⟩ | ⟨c, hcV, ht⟩
    · exact ⟨l, hl, 2, Nat.le_refl 2, hlen.trans (by decide)⟩
    · have hd' : IsDiagram V (rot V σ c) := rot_isDiagram hcV hd
      have hn' : ∀ i, i < V → rot V σ c i ≠ i := fun i hi e =>
        hn _ (addMod_lt hi (Nat.le_of_lt hcV)) ((rot_eq_self_iff hcV hd hi).1 e)
      obtain ⟨l, hl, k, hk, hlen⟩ := exists_isCyc_two_pow_of_isTriples (by omega) hd' hn' ht
      exact ⟨l.map fun i => addMod V i c, isCyc_of_rot hcV hd hl, k, hk, by
        rw [List.length_map]
        exact hlen⟩

end Erdos64
