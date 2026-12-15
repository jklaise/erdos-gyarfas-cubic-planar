/-
Erdős Problem 64 for cubic planar graphs. Track M, target M4: consequences of the Jordan separation.
The two-edge cut lemma, faces of cubic bridgeless graphs are cycles, and Lemma 1.3 of
Heckman–Krakovski.
-/
module

public import Erdos64.Planar.Map.Jordan
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

/-!
# Consequences of the Jordan separation (M4)

Let `G` be connected, and let `ρ : RotationSystem G` satisfy Euler's formula.

* `RotationSystem.not_reachable_deleteEdges_of_two_faces`: two darts `d₁`, `d₂` of different edges
  with the same faces on both sides: the ends of `d₁.edge` are disconnected by removing
  the two edges.
* `RotationSystem.not_isEdgeConnected_three`: so `G` is not `3`-edge-connected.
* `RotationSystem.tailsDistinct_of_cubic_bridgeless`: in a cubic graph without bridges, the tails of
  the darts of each face are distinct (each face is a cycle).
* `RotationSystem.common_edge_of_two_faces`: Lemma 1.3 of Heckman–Krakovski. In a cubic
  `3`-edge-connected graph, two different faces with two different common vertices `x ≠ y` have the
  common edge `s(x, y)`.
-/

@[expose] public section

namespace Erdos64.Planar

open SimpleGraph Finset Function

namespace RotationSystem

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (ρ : RotationSystem G)

/-- **Two-edge cut lemma (M4).** Let `d₁`, `d₂` be darts of different edges, with the same face on
each side: `ρ.face d₁ = ρ.face d₂` and `ρ.face d₁.symm = ρ.face d₂.symm`. Then the ends of the edge
of `d₁` are not connected in `G` after the two edges are removed. -/
theorem not_reachable_deleteEdges_of_two_faces (hconn : G.Connected)
    (heuler : Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2) (d₁ d₂ : G.Dart)
    (hne : d₁.edge ≠ d₂.edge) (h1 : ρ.face d₁ = ρ.face d₂)
    (h2 : ρ.face d₁.symm = ρ.face d₂.symm) :
    ¬ (G.deleteEdges {d₁.edge, d₂.edge}).Reachable d₁.fst d₁.snd := by
  intro hr
  obtain ⟨q⟩ := hr
  have hP₀path : q.bypass.IsPath := q.bypass_isPath
  have hsub : q.bypass.edges ⊆ q.edges := q.edges_bypass_subset_edges
  have havoid : ∀ e ∈ q.bypass.edges, e ∉ ({d₁.edge, d₂.edge} : Set (Sym2 V)) := by
    intro e he hmem
    have hq : e ∈ (G.deleteEdges {d₁.edge, d₂.edge}).edgeSet :=
      q.edges_subset_edgeSet (hsub he)
    rw [edgeSet_deleteEdges] at hq
    exact hq.2 hmem
  let P : G.Walk d₁.fst d₁.snd := q.bypass.mapLe (deleteEdges_le _)
  have hPpath : P.IsPath := (Walk.isPath_mapLe (deleteEdges_le _)).2 hP₀path
  have hPedges : P.edges = q.bypass.edges := by
    simp [P, Walk.edges_mapLe_eq_edges]
  have hcyc : (Walk.cons d₁.adj P.reverse).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hPpath.reverse, ?_⟩
    rw [Walk.edges_reverse, List.mem_reverse, hPedges]
    exact fun h => havoid _ h (Set.mem_insert _ _)
  obtain ⟨S, hS⟩ := exists_faceSet_of_cycle ρ hconn heuler ⟨d₁.edge, d₁.edge_mem⟩ hcyc
  have hin : d₁.edge ∈ (Walk.cons d₁.adj P.reverse).edges := by
    simp [Walk.edges_cons]
  have hout : d₂.edge ∉ (Walk.cons d₁.adj P.reverse).edges := by
    rw [Walk.edges_cons, List.mem_cons]
    rintro (h | h)
    · exact hne h.symm
    · rw [Walk.edges_reverse, List.mem_reverse, hPedges] at h
      exact havoid _ h (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hA := (hS d₁).1 hin
  have hB : ¬ (ρ.face d₂ ∈ S ↔ ρ.face d₂.symm ∉ S) := fun h => hout ((hS d₂).2 h)
  rw [← h1, ← h2] at hB
  exact hB hA

/-- The two-edge cut lemma: a graph with two darts of different edges having the same faces on both
sides is not `3`-edge-connected. -/
theorem not_isEdgeConnected_three (hconn : G.Connected)
    (heuler : Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2) (d₁ d₂ : G.Dart)
    (hne : d₁.edge ≠ d₂.edge) (h1 : ρ.face d₁ = ρ.face d₂)
    (h2 : ρ.face d₁.symm = ρ.face d₂.symm) : ¬ G.IsEdgeConnected 3 := by
  intro hK
  have hlt : ({d₁.edge, d₂.edge} : Set (Sym2 V)).encard < 3 := by
    rw [Set.encard_pair hne]
    norm_num
  exact not_reachable_deleteEdges_of_two_faces ρ hconn heuler d₁ d₂ hne h1 h2
    (hK d₁.fst d₁.snd hlt)

/-- In a `3`-edge-connected graph, two darts with the same faces on both sides have the
same edge. -/
theorem edge_eq_of_faces_eq (hEC : G.IsEdgeConnected 3) (hconn : G.Connected)
    (heuler : Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2) (E₁ E₂ : G.Dart)
    (h1 : ρ.face E₁ = ρ.face E₂) (h2 : ρ.face E₁.symm = ρ.face E₂.symm) :
    E₁.edge = E₂.edge := by
  by_contra hne
  exact not_isEdgeConnected_three ρ hconn heuler E₁ E₂ hne h1 h2 hEC

/-- **Faces are cycles (M4).** In a cubic graph without bridges, the tails of the darts of each face
are distinct. -/
theorem tailsDistinct_of_cubic_bridgeless (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected)
    (heuler : Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2)
    (hbridgeless : ∀ d : G.Dart, ¬ G.IsBridge d.edge) (f : ρ.Face) : ρ.TailsDistinct f := by
  intro d hd e he hde
  by_contra hne
  rw [mem_darts] at hd he
  rcases eq_rot_or_eq_rot_of_fst_eq ρ hreg d e hde.symm (fun h => hne h.symm) with h1 | h1
  · have key : ρ.face d = ρ.face d.symm := by
      rw [hd, ← he, h1, ρ.face_rot]
    exact hbridgeless d (isBridge_of_face_eq ρ hconn heuler d key)
  · have key : ρ.face e = ρ.face e.symm := by
      calc ρ.face e = f := he
        _ = ρ.face d := hd.symm
        _ = ρ.face (ρ.rot e) := congrArg ρ.face h1
        _ = ρ.face e.symm := ρ.face_rot e
    exact hbridgeless e (isBridge_of_face_eq ρ hconn heuler e key)

/-- A dart with the two faces `f`, `g` on its two sides, in one of the two orders, can be turned
into a dart with `f` on its left side and `g` on its right side, with the same edge. -/
theorem exists_dart_of_faces (d : G.Dart) (f g : ρ.Face)
    (h : (ρ.face d = f ∧ ρ.face d.symm = g) ∨ (ρ.face d = g ∧ ρ.face d.symm = f)) :
    ∃ E : G.Dart, ρ.face E = f ∧ ρ.face E.symm = g ∧ E.edge = d.edge := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨d, h1, h2, rfl⟩
  · exact ⟨d.symm, h2, by rw [Dart.symm_symm]; exact h1, Dart.edge_symm d⟩

/-- **Lemma 1.3 of Heckman–Krakovski (M4).** Let `G` be connected, cubic, Euler-planar with the
rotation system `ρ`, and `3`-edge-connected. If two different faces `f ≠ g` have two different
common vertices `x ≠ y`, then `x` and `y` are adjacent, and the edge `s(x, y)` lies on
both faces. -/
theorem common_edge_of_two_faces (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected)
    (heuler : Nat.card V + ρ.numFaces = Nat.card G.edgeSet + 2) (hEC : G.IsEdgeConnected 3)
    (f g : ρ.Face) (hfg : f ≠ g) {x y : V} (hxy : x ≠ y)
    (hxf : x ∈ ρ.faceVerts f) (hxg : x ∈ ρ.faceVerts g)
    (hyf : y ∈ ρ.faceVerts f) (hyg : y ∈ ρ.faceVerts g) :
    G.Adj x y ∧ s(x, y) ∈ ρ.faceEdges f ∧ s(x, y) ∈ ρ.faceEdges g := by
  rw [faceVerts, Finset.mem_image] at hxf hxg hyf hyg
  obtain ⟨a₁, ha₁, ha₁x⟩ := hxf
  obtain ⟨b₁, hb₁, hb₁x⟩ := hxg
  obtain ⟨a₂, ha₂, ha₂y⟩ := hyf
  obtain ⟨b₂, hb₂, hb₂y⟩ := hyg
  rw [mem_darts] at ha₁ hb₁ ha₂ hb₂
  have hfa₁b₁ : ρ.face a₁ ≠ ρ.face b₁ := by
    rw [ha₁, hb₁]
    exact hfg
  have hfa₂b₂ : ρ.face a₂ ≠ ρ.face b₂ := by
    rw [ha₂, hb₂]
    exact hfg
  obtain ⟨d₁, hd₁x, hd₁⟩ := exists_dart_faces ρ hreg a₁ b₁ (ha₁x.trans hb₁x.symm) hfa₁b₁
  obtain ⟨d₂, hd₂y, hd₂⟩ := exists_dart_faces ρ hreg a₂ b₂ (ha₂y.trans hb₂y.symm) hfa₂b₂
  rw [ha₁, hb₁] at hd₁
  rw [ha₂, hb₂] at hd₂
  obtain ⟨E₁, hE₁f, hE₁g, hE₁e⟩ := exists_dart_of_faces ρ d₁ f g hd₁
  obtain ⟨E₂, hE₂f, hE₂g, hE₂e⟩ := exists_dart_of_faces ρ d₂ f g hd₂
  have hedge : E₁.edge = E₂.edge :=
    edge_eq_of_faces_eq ρ hEC hconn heuler E₁ E₂ (hE₁f.trans hE₂f.symm)
      (hE₁g.trans hE₂g.symm)
  have hd₁fst : d₁.fst = x := hd₁x.trans ha₁x
  have hd₂fst : d₂.fst = y := hd₂y.trans ha₂y
  have e1 : d₁.edge = s(x, d₁.snd) := congrArg (fun a => s(a, d₁.snd)) hd₁fst
  have e2 : d₂.edge = s(y, d₂.snd) := congrArg (fun a => s(a, d₂.snd)) hd₂fst
  have hdd : d₁.edge = d₂.edge := hE₁e.symm.trans (hedge.trans hE₂e)
  have hsym : s(x, d₁.snd) = s(y, d₂.snd) := e1.symm.trans (hdd.trans e2)
  have hsnd : d₁.snd = y := by
    rcases Sym2.eq_iff.1 hsym with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1 hxy
    · exact h2
  have hd₁edge : d₁.edge = s(x, y) := e1.trans (by rw [hsnd])
  refine ⟨?_, ?_, ?_⟩
  · have hadj : G.Adj d₁.fst d₁.snd := d₁.adj
    rw [hd₁fst, hsnd] at hadj
    exact hadj
  · rw [faceEdges, Finset.mem_image]
    exact ⟨E₁, (mem_darts ρ).2 hE₁f, (hE₁e.trans hd₁edge)⟩
  · rw [faceEdges, Finset.mem_image]
    exact ⟨E₁.symm, (mem_darts ρ).2 hE₁g, ((Dart.edge_symm E₁).trans (hE₁e.trans hd₁edge))⟩

/-- A connected cubic graph has an edge: a vertex has three neighbours. -/
theorem edgeSet_nonempty_of_regular (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3) :
    G.edgeSet.Nonempty := by
  obtain ⟨v⟩ := hconn.nonempty
  have hdeg : 0 < G.degree v := by
    rw [hreg v]
    norm_num
  obtain ⟨w, hw⟩ := (degree_pos_iff_exists_adj G v).1 hdeg
  exact ⟨s(v, w), (SimpleGraph.mem_edgeSet G).2 hw⟩

end RotationSystem

end Erdos64.Planar
