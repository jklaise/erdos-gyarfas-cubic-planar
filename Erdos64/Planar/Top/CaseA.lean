/-
Erdős Problem 64 for cubic planar graphs: the interface for a 3-edge-connected graph (Case A).
-/
module

public import Erdos64.Planar.Connectivity
public import Erdos64.Planar.HK.Interface
public import Erdos64.Planar.Map.Consequences

/-!
# Case A: a `3`-edge-connected cubic planar graph satisfies the interface

Let `G` be `3`-regular, connected and `3`-edge-connected, with a rotation system that satisfies
Euler's formula, and with no cycle of length `4, 8, …, 128`. Then `G` satisfies the interface
`Erdos64.Planar.HK.HKData` with no exceptional face and one sheet:
`Erdos64.Planar.HK.HKData.ofEdgeConnected`.

Two of its fields come from the planar map theory (Track M): each face visits each vertex at most
once (`RotationSystem.tailsDistinct_of_cubic_bridgeless`), and Lemma 1.3 of Heckman–Krakovski
(`RotationSystem.common_edge_of_two_faces`). They are arguments of
`Erdos64.Planar.HK.HKData.ofEdgeConnected`, and `Erdos64.Planar.HK.HKData.ofEdgeConnectedPlanar`
supplies them. The other fields come from
`Erdos64.Planar.exists_walk_avoiding_of_isEdgeConnected_three`.
-/

@[expose] public section

namespace Erdos64.Planar.HK

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A `3`-edge-connected `3`-regular connected graph with a rotation system that satisfies Euler's
formula, whose faces visit each vertex at most once, which satisfies Lemma 1.3 for all pairs of
faces, and which has no cycle of length `4, 8, …, 128`, satisfies the interface with no exceptional
face and one sheet. -/
def HKData.ofEdgeConnected (ρ : RotationSystem G) (hreg : G.IsRegularOfDegree 3)
    (hconn : G.Connected) (h3 : G.IsEdgeConnected 3)
    (heuler : Fintype.card V + ρ.numFaces = Fintype.card G.edgeSet + 2)
    (hcyc : ∀ f : ρ.Face, ρ.TailsDistinct f)
    (h13 : ∀ f g : ρ.Face, f ≠ g → ∀ x y : V, x ≠ y →
      x ∈ ρ.faceVerts f → y ∈ ρ.faceVerts f → x ∈ ρ.faceVerts g → y ∈ ρ.faceVerts g →
      G.Adj x y ∧ s(x, y) ∈ ρ.faceEdges f ∧ s(x, y) ∈ ρ.faceEdges g)
    (hU7 : ∀ l : List V, Erdos64.IsCyc G.Adj l → l.length ∉ U7) : HKData G where
  ρ := ρ
  cubic := hreg
  connected := hconn
  euler := heuler
  faceCycle := hcyc
  exc := ∅
  exc_card := by simp
  exc_len := by simp
  lemma13 := fun f g hfg _ x y hxy hxf hyf hxg hyg => h13 f g hfg x y hxy hxf hyf hxg hyg
  sheet := fun _ => 0
  sheet_face := fun _ _ _ _ _ _ => rfl
  factS := fun _ _ _ _ _ hya hyb hy'a hy'b =>
    exists_walk_avoiding_of_isEdgeConnected_three hreg h3 hya hyb hy'a hy'b
  noCut := fun a y y' hya hy'a => by
    obtain ⟨p, hp⟩ := exists_walk_avoiding_of_isEdgeConnected_three hreg h3 (b := a) hya hya
      hy'a hy'a
    exact ⟨p, fun z hz => (hp z hz).1⟩
  poleCut := fun a b y y' hya hyb hy'a hy'b hsep => absurd
    (exists_walk_avoiding_of_isEdgeConnected_three hreg h3 hya hyb hy'a hy'b) hsep
  noU7 := hU7

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A `3`-edge-connected graph has no bridge. -/
theorem not_isBridge_of_isEdgeConnected_three (h3 : G.IsEdgeConnected 3) (d : G.Dart) :
    ¬ G.IsBridge d.edge := by
  intro hb
  exact hb.not_isEdgeReachable_two ((h3 d.fst d.snd).anti (by norm_num))

/-- Case A: a `3`-edge-connected `3`-regular connected graph with a rotation system that satisfies
Euler's formula, and with no cycle of length `4, 8, …, 128`, satisfies the interface with no
exceptional face and one sheet. -/
def HKData.ofEdgeConnectedPlanar (ρ : RotationSystem G) (hreg : G.IsRegularOfDegree 3)
    (hconn : G.Connected) (h3 : G.IsEdgeConnected 3)
    (heuler : Fintype.card V + ρ.numFaces = Fintype.card G.edgeSet + 2)
    (hU7 : ∀ l : List V, Erdos64.IsCyc G.Adj l → l.length ∉ U7) : HKData G :=
  have heuler' : Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2 := by
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  HKData.ofEdgeConnected ρ hreg hconn h3 heuler
    (fun f => ρ.tailsDistinct_of_cubic_bridgeless hreg hconn heuler'
      (not_isBridge_of_isEdgeConnected_three h3) f)
    (fun f g hfg _ _ hxy hxf hyf hxg hyg =>
      ρ.common_edge_of_two_faces hreg hconn heuler' h3 f g hfg hxy hxf hxg hyf hyg)
    hU7

end Erdos64.Planar.HK
