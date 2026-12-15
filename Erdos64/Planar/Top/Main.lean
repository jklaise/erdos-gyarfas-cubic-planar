/-
Erdős Problem 64 for cubic planar graphs: the top level of the proof.
-/
module

public import Erdos64.Planar.CycleList
public import Erdos64.Planar.Decomp.Main
public import Erdos64.Planar.Top.CaseA

/-!
# The top level

`Erdos64.Planar.Top.cubic_planar_connected_of`: the statement of `cubic_planar_connected` in
`ChallengePlanar.lean` follows from two propositions that other parts of the proof establish:

* `Erdos64.Planar.Top.HKCoreStatement`: no graph satisfies the interface `HK.HKData` (the core of
  the proof of Heckman and Krakovski);
* `Erdos64.Planar.Top.NecklaceStatement`: if `R` is a `3`-edge-connected cubic planar graph with an
  edge `st` such that `R - st` has no cycle with length in `HK.U7`, then some graph satisfies the
  interface (the necklace built from `R` and `st`).

Proof: let `G` be a connected cubic planar graph without a cycle of length `2 ^ k`, `k ≥ 2`.
Then `G` has no cycle with length in `HK.U7`. If `G` is `3`-edge-connected, `G` itself satisfies
the interface (`HK.HKData.ofEdgeConnectedPlanar`). Otherwise the decomposition
(`Decomp.exists_threeEdgeConnected_piece`) gives `R` and `st`; a cycle of `R - st` maps to a cycle
of `G` of the same length, so `R - st` has no such cycle, and the necklace gives a graph that
satisfies the interface. Both cases contradict the core.
-/

@[expose] public section

universe u

namespace Erdos64.Planar.Top

open SimpleGraph

/-- The core of the proof of Heckman and Krakovski: no graph satisfies the interface. -/
def HKCoreStatement : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    HK.HKData G → False

/-- The necklace step: for a `3`-edge-connected cubic planar graph `R` and an edge `st` of `R` such
that `R - st` has no cycle with length in `HK.U7`, some graph satisfies the interface. -/
def NecklaceStatement : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] (R : SimpleGraph W) [DecidableRel R.Adj]
    (ρR : RotationSystem R) (s t : W),
    R.IsRegularOfDegree 3 → R.Connected → R.IsEdgeConnected 3 → R.Adj s t →
    Fintype.card W + ρR.numFaces = Fintype.card R.edgeSet + 2 →
    (∀ l : List W, Erdos64.IsCyc (fun x y => R.Adj x y ∧ s(x, y) ≠ s(s, t)) l →
      l.length ∉ HK.U7) →
    ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V) (N : SimpleGraph V)
      (_ : DecidableRel N.Adj), Nonempty (HK.HKData N)

/-- An injective map that sends related entries to related entries sends paths to paths. -/
theorem isPath_map {α β : Type*} {r : α → α → Prop} {r' : β → β → Prop} (φ : α → β)
    (hr : ∀ x y, r x y → r' (φ x) (φ y)) :
    ∀ l : List α, Erdos64.IsPath r l → Erdos64.IsPath r' (l.map φ)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, hp => by
      have hp' : r a b ∧ Erdos64.IsPath r (b :: l) := hp
      change r' (φ a) (φ b) ∧ Erdos64.IsPath r' (φ b :: l.map φ)
      exact ⟨hr a b hp'.1, isPath_map φ hr (b :: l) hp'.2⟩

/-- An injective map that sends related entries to related entries sends cycle lists to cycle
lists of the same length. -/
theorem isCyc_map {α β : Type*} {r : α → α → Prop} {r' : β → β → Prop} {φ : α → β}
    (hφ : Function.Injective φ) (hr : ∀ x y, r x y → r' (φ x) (φ y)) {l : List α}
    (hl : Erdos64.IsCyc r l) : Erdos64.IsCyc r' (l.map φ) := by
  obtain ⟨h3, hnd, hp, hc⟩ := hl
  refine ⟨by rw [List.length_map]; exact h3, hnd.map hφ, isPath_map φ hr l hp, ?_⟩
  intro a' b' ha hb
  rw [List.head?_map] at ha
  rw [List.getLast?_map] at hb
  obtain ⟨a, ha', rfl⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.1 hb
  exact hr b a (hc a b ha' hb')

/-- The statement of `cubic_planar_connected` follows from the core and the necklace step. -/
theorem cubic_planar_connected_of (hcore : HKCoreStatement.{u}) (hneck : NecklaceStatement.{u})
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hplanar : IsConnectedPlanar G) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  obtain ⟨hconn, hE | ⟨ρ, heuler⟩⟩ := hplanar
  · -- a nonempty `3`-regular graph has an edge
    exfalso
    obtain ⟨v⟩ := hconn.nonempty
    have hcard : (G.neighborFinset v).card = 3 := by
      rw [card_neighborFinset_eq_degree]
      exact hreg v
    obtain ⟨w, hw⟩ : (G.neighborFinset v).Nonempty := by
      rw [← Finset.card_pos]
      omega
    rw [mem_neighborFinset] at hw
    have hmem : s(v, w) ∈ G.edgeSet := (mem_edgeSet G).2 hw
    rw [hE] at hmem
    exact hmem
  · have heuler' : Fintype.card V + ρ.numFaces = Fintype.card G.edgeSet + 2 := by
      simpa [Nat.card_eq_fintype_card] using heuler
    by_contra hno
    -- no cycle of `G` has length in `U7`
    have hU7 : ∀ l : List V, Erdos64.IsCyc G.Adj l → l.length ∉ HK.U7 := by
      intro l hl hmem
      obtain ⟨v, c, hc, hlen⟩ := CycleList.exists_walk_isCycle_length hl
      apply hno
      simp only [HK.U7, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h
      · exact ⟨2, v, c, by decide, hc, by rw [hlen, h]; decide⟩
      · exact ⟨3, v, c, by decide, hc, by rw [hlen, h]; decide⟩
      · exact ⟨4, v, c, by decide, hc, by rw [hlen, h]; decide⟩
      · exact ⟨5, v, c, by decide, hc, by rw [hlen, h]; decide⟩
      · exact ⟨6, v, c, by decide, hc, by rw [hlen, h]; decide⟩
      · exact ⟨7, v, c, by decide, hc, by rw [hlen, h]; decide⟩
    by_cases h3 : G.IsEdgeConnected 3
    · -- Case A: `G` itself satisfies the interface
      exact hcore V G (HK.HKData.ofEdgeConnectedPlanar ρ hreg hconn h3 heuler' hU7)
    · -- Case B: the decomposition and the necklace
      obtain ⟨W, _, _, R, _, ρR, s, t, φ, hRreg, hRconn, hR3, hst, hReuler, hφ, hφadj⟩ :=
        Decomp.exists_threeEdgeConnected_piece hreg hconn ρ heuler' h3
      have hU7R : ∀ l : List W,
          Erdos64.IsCyc (fun x y => R.Adj x y ∧ s(x, y) ≠ s(s, t)) l → l.length ∉ HK.U7 := by
        intro l hl
        have := hU7 (l.map φ) (isCyc_map hφ (fun x y h => hφadj x y h.1 h.2) hl)
        rwa [List.length_map] at this
      obtain ⟨V', _, _, N, _, ⟨H⟩⟩ := hneck W R ρR s t hRreg hRconn hR3 hst hReuler hU7R
      exact hcore V' N H

end Erdos64.Planar.Top
