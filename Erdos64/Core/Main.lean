/-
Erdős Problem 64, chord-diagram core: Theorem H for diagrams.
This file does not use Mathlib.
-/
module

public import Erdos64.Core.Cycles
public import Erdos64.Core.Short
public import Erdos64.Core.Long

/-!
# Theorem H for chord diagrams

`Erdos64.hasUCycle_of_noHole`: a cycle with `V ≥ 4` vertices and one chord at each vertex has a
cycle with its length in `U`. This is the diagram form of Theorem H of `CORE_2026-11-12.md`
(each Hamiltonian cubic graph has a `U`-cycle).
-/

@[expose] public section

namespace Erdos64

/-- The count of the proof of Theorem H: a diagram that satisfies `Setting` has a hole. -/
theorem Setting.false_of_noHole {V m t : Nat} {σ : Nat → Nat} (h : Setting V m t σ)
    (hn : ∀ i, i < V → σ i ≠ i) : False := by
  have h1 := h.short_main
  have h2 := h.long_main
  have h3 : (List.range V).countP (fun x => !shortCov V σ t x) ≤
      (List.range V).countP (fun x => isLongEnd V σ m t x) := by
    apply List.countP_mono_left
    intro x hx hs
    have hxV : x < V := List.mem_range.1 hx
    have hs' : shortCov V σ t x = false := by simpa using hs
    exact h.longEnd_of_not_shortCov hxV (hn x hxV) hs'
  have hV := h.hV
  have hmt := h.hmt
  by_cases hl : m + t ≤ 2 * cZone m - 4
  · have h4 := star_prod hmt hl
    omega
  · have h5 : (List.range V).countP (fun x => isLongEnd V σ m t x) = 0 := by
      rw [List.countP_eq_zero]
      intro x _
      simp [isLongEnd, IsLongLen, hl]
    omega

/-- Theorem H for diagrams: a cycle with `V ≥ 4` vertices and a chord at each vertex has a cycle
with its length in `U`. -/
theorem hasUCycle_of_noHole {V : Nat} {σ : Nat → Nat} (hV : 4 ≤ V) (hd : IsDiagram V σ)
    (hn : ∀ i, i < V → σ i ≠ i) : HasUCycle V σ := by
  refine Classical.byContradiction fun hU => ?_
  have hcons : ∀ c, c < V → Cons V (rot V σ c) := fun c hc =>
    cons_of_not_hasUCycle (by omega) (rot_isDiagram hc hd) (fun h => hU (hasUCycle_rot hc hd h))
  have hc0 : Cons V σ := cons_of_not_hasUCycle (by omega) hd hU
  have hVU : ¬ InU V := by
    have h0 := hc0.multi [] (by simp) (by simp)
    simpa [wsum] using h0
  obtain ⟨K, hK, hg⟩ := (inU_or_inGap (by omega : 3 ≤ V)).resolve_left hVU
  obtain ⟨t, hVt, ht1, ht⟩ := exists_of_inGap (by omega) hg
  by_cases hK4 : 4 ≤ K
  · exact Setting.false_of_noHole (m := 2 ^ (K - 1)) (t := t)
      ⟨hVt, ⟨K - 1, by omega, rfl⟩, ht1, ht, hd, hcons⟩ hn
  · have hK3 : K = 3 := by omega
    subst hK3
    have hV5 : V = 5 := by
      have h4 : (2 : Nat) ^ (3 - 1) = 4 := by decide
      omega
    subst hV5
    have h0 := hd.lt 0 (by omega)
    have h1 := hd.simple 0 (by omega)
    have h2 := hd.wrap
    have h3 := hn 0 (by omega)
    have hone := hc0.one 0 (σ 0) (by omega) h0 rfl
    have hU3 : InU 3 := by decide
    have h23 : σ 0 = 2 ∨ σ 0 = 3 := by omega
    rcases h23 with e | e
    · rw [e] at hone
      exact hone.1 hU3
    · rw [e] at hone
      exact hone.2 hU3

end Erdos64
