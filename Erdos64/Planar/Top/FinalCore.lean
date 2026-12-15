/-
Erdős Problem 64 for cubic planar graphs: the core of Heckman and Krakovski as a theorem, and the theorem of
Heckman and Krakovski for `3`-edge-connected cubic planar graphs (coordinator, 2026-12-15).
-/
module

public import Erdos64.Planar.Top.FinalPh17
public import Erdos64.Planar.Top.R10FFinal17
public import Erdos64.Planar.Top.RP27Eng17
public import Erdos64.Planar.Top.CoordTop1
public import Erdos64.Planar.Top.CoordTop2
public import Erdos64.Planar.Top.CoordTop3
public import Erdos64.Planar.Top.CoordTop4
public import Erdos64.Planar.Top.CoordTop5
public import Erdos64.Planar.Top.R10FTop9
public import Erdos64.Planar.Top.R10FTop
public import Erdos64.Planar.Top.R10FExcLe
public import Erdos64.Planar.Top.LgiLarge
public import Erdos64.Planar.Top.CnsLarge
public import Erdos64.Planar.Top.R10Assembly
public import Erdos64.Planar.Top.Core
public import Erdos64.Planar.Top.Final
public import Erdos64.Planar.Top.CaseA
public import Erdos64.Planar.CycleList

/-!
# The core of Heckman–Krakovski, and their theorem

* `hkCore : HKCoreStatement`: no graph satisfies the interface `HK.HKData`. The term composes the per-graph steps
  of the chain `cubic_planar_top_ph` → … → `cubic_planar_of_face_bounds` under `phObl17_proved`, and ends with
  `core_of_face_bounds`.
* `heckman_krakovski`: a `3`-edge-connected cubic planar graph has a cycle of length `2 ^ k` with `2 ≤ k ≤ 7`
  (Case A of `Top/Main.lean`: the graph satisfies the interface by `HK.HKData.ofEdgeConnectedPlanar`).
-/

public section

universe u

namespace Erdos64.Planar.Top.Final

open SimpleGraph

/-- **The core of Heckman–Krakovski**: no graph satisfies the interface `HK.HKData`. -/
theorem hkCore : HKCoreStatement.{u} :=
  core_of_face_bounds <| faceBound_of_inputsR fun _ _ _ _ _ H =>
    faceInputsR_of_RS H <| cns_faceInputsRS_of_B H <|
      (fun I : LgiFaceInputsB H =>
        (⟨I.low, I.rcv, I.mid, I.exc, lgi_cnsLargeB H I.large⟩ : CnsFaceInputsB H)) <|
      lgiFaceInputsB_of_B10 H <| R10F.lgiFaceInputsB10_top H <| R10F.topInputs_of9 H <|
      Coord.topInputs9_of5 H <| Coord.topInputs5_of4 H <| Coord.topInputs4_of3 H <|
      Coord.topInputs3_of2 H <| Coord.topInputs2_of1 H <| RP27.boundMidLowAt17_eng H <|
      R10F.Arr17C.arr17ClosedR_proved H (phObl17_proved H)

variable {V : Type*} {G : SimpleGraph V}

/-- **The theorem of Heckman and Krakovski** (Electron. J. Combin. 20(2) (2013) #P7): a `3`-edge-connected
`3`-regular planar graph (for cubic graphs, `3`-edge-connected is the same as `3`-connected) has a cycle of
length `2 ^ k` with `2 ≤ k ≤ 7`. -/
theorem heckman_krakovski [Fintype V] [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hplanar : IsConnectedPlanar G) (h3 : G.IsEdgeConnected 3) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ k ≤ 7 ∧ c.IsCycle ∧ c.length = 2 ^ k := by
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
      · exact ⟨2, v, c, by decide, by decide, hc, by rw [hlen, h]; decide⟩
      · exact ⟨3, v, c, by decide, by decide, hc, by rw [hlen, h]; decide⟩
      · exact ⟨4, v, c, by decide, by decide, hc, by rw [hlen, h]; decide⟩
      · exact ⟨5, v, c, by decide, by decide, hc, by rw [hlen, h]; decide⟩
      · exact ⟨6, v, c, by decide, by decide, hc, by rw [hlen, h]; decide⟩
      · exact ⟨7, v, c, by decide, by decide, hc, by rw [hlen, h]; decide⟩
    exact hkCore V G (HK.HKData.ofEdgeConnectedPlanar ρ hreg hconn h3 heuler' hU7)

end Erdos64.Planar.Top.Final

end

#print axioms Erdos64.Planar.Top.Final.hkCore
#print axioms Erdos64.Planar.Top.Final.heckman_krakovski
