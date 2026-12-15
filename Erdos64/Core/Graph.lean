/-
Erdős Problem 64, chord-diagram core: the result for Hamiltonian claw-free cubic graphs.
This file does not use Mathlib.
-/
module

public import Erdos64.Core.Bridge
public import Erdos64.Core.Claw

/-!
# Hamiltonian claw-free cubic graphs

Source: `CORE_2026-11-12.md`, §5.4.

`Erdos64.IsHamCubic.exists_isCyc_two_pow`: a Hamiltonian cubic graph with no claw has a cycle of
length `2 ^ k` with `k ≥ 2`. This is the conclusion of the Erdős–Gyárfás conjecture for this family
of graphs only. It is a special case. This file does not prove the conjecture for all graphs with
minimum degree at least `3`. A graph is a relation on a type (see `Erdos64.IsHamCubic`).
-/

@[expose] public section

namespace Erdos64

universe u

/-- A Hamiltonian cubic graph with no claw has a cycle of length `2 ^ k` with `k ≥ 2`. The
assumption `hclaw` says: among each three different neighbours of a vertex, some two are adjacent
(the graph has no induced `K_{1,3}`). -/
theorem IsHamCubic.exists_isCyc_two_pow {α : Type u} {adj : α → α → Prop} {V : Nat} {f : Nat → α}
    (h : IsHamCubic adj V f)
    (hclaw : ∀ a x y z, adj a x → adj a y → adj a z → x ≠ y → x ≠ z → y ≠ z →
      adj x y ∨ adj x z ∨ adj y z) :
    ∃ l : List α, IsCyc adj l ∧ ∃ k, 2 ≤ k ∧ l.length = 2 ^ k := by
  obtain ⟨hV, σ, hd, hn, hσ⟩ := h.exists_diagram
  have hc : ClawFree V σ := by
    intro i x y z hx hy hz hxy hxz hyz
    have hi : i < V := hx.1
    have hxV : x < V := hx.2.1
    have hyV : y < V := hy.2.1
    have hzV : z < V := hz.2.1
    rcases hclaw (f i) (f x) (f y) (f z) ((hσ i x hi hxV).2 hx) ((hσ i y hi hyV).2 hy)
      ((hσ i z hi hzV).2 hz) (fun e => hxy (h.inj x y hxV hyV e))
      (fun e => hxz (h.inj x z hxV hzV e)) (fun e => hyz (h.inj y z hyV hzV e)) with h1 | h1 | h1
    · exact Or.inl ((hσ x y hxV hyV).1 h1)
    · exact Or.inr (Or.inl ((hσ x z hxV hzV).1 h1))
    · exact Or.inr (Or.inr ((hσ y z hyV hzV).1 h1))
  obtain ⟨l, hl, k, hk, hlen⟩ := exists_isCyc_two_pow_of_clawFree hV hd hn hc
  exact ⟨l.map f, h.isCyc_map hσ hl, k, hk, by
    rw [List.length_map]
    exact hlen⟩

end Erdos64
