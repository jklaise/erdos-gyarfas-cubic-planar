/-
Erdős Problem 64 for cubic planar graphs: the necklace statement of the top level (Track N).
-/
module

public import Erdos64.Planar.Top.Main
public import Erdos64.Planar.Necklace.Data

/-!
# The necklace statement

`necklace_statement` proves `Erdos64.Planar.Top.NecklaceStatement`: for a `3`-edge-connected cubic
planar graph `R` with an edge `s t` such that `R` minus `st` has no cycle of length in `U7`, some
graph satisfies the interface. The witness is `necklace R s t 43` with its `necklaceData`.
The noU7 hypothesis of the top level is phrased with the relation `fun x y => R.Adj x y ∧ s(x, y) ≠
s(s, t)`; it agrees with `(R.deleteEdges {s(s, t)}).Adj` by `SimpleGraph.deleteEdges_adj`.
-/

@[expose] public section

universe u

namespace Erdos64.Planar.Necklace

open SimpleGraph

theorem necklace_statement : Erdos64.Planar.Top.NecklaceStatement.{u} := by
  unfold Erdos64.Planar.Top.NecklaceStatement
  intro W _ _ R _ ρR s t hreg hconn h3 hst heuler hnoU7
  have heuler' : Nat.card W + ρR.numFaces = Nat.card R.edgeSet + 2 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact heuler
  have hrel : (R.deleteEdges {s(s, t)}).Adj = fun x y => R.Adj x y ∧ s(x, y) ≠ s(s, t) := by
    funext x y
    simp [SimpleGraph.deleteEdges_adj]
  have hR : ∀ l : List W, Erdos64.IsCyc (R.deleteEdges {s(s, t)}).Adj l → l.length ∉ HK.U7 :=
    fun l hl => hnoU7 l (by rw [hrel] at hl; exact hl)
  exact ⟨W × ZMod 43, inferInstance, inferInstance, necklace R s t 43, inferInstance,
    ⟨necklaceData hreg h3 hst ρR heuler' hR (le_refl 43)⟩⟩

end Erdos64.Planar.Necklace
