/-
Erdős Problem 64 for cubic planar graphs: the core from the face bounds of the discharging.
-/
module

public import Erdos64.Planar.HK.S5.Rules
public import Erdos64.Planar.Top.Final

/-!
# The core from the face bounds

The discharging of [HK] Section 5 (`HK/S5/Rules.lean`) keeps the total charge `8`
(`HK.S5.sum_chStar`) and sends every vertex to `0` (`HK.S5.chStar_inl`), for any direct and link
amounts `dir`, `lnk`. So, if every face ends with charge at most `0`, the total is at most `0`,
which is false.

* `Erdos64.Planar.Top.FaceBoundStatement`: for every graph with the interface `HK.HKData`, there
  are amounts `dir`, `lnk` such that every face ends with charge at most `0` ([HK] Lemmas 5.2,
  5.5, 5.6 and 5.7, with the tables of Rules 1–11).
* `Erdos64.Planar.Top.core_of_face_bounds`: the face bound gives `Top.HKCoreStatement`.
* `Erdos64.Planar.Top.cubic_planar_of_face_bounds`: the face bound gives the statement of
  `cubic_planar` (`ChallengePlanar.lean`).
-/

@[expose] public section

universe u

namespace Erdos64.Planar.Top

open SimpleGraph

/-- The face bound of [HK] Section 5: for every graph with the interface, some direct and link
amounts make every face end with charge at most `0`. -/
def FaceBoundStatement : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : HK.HKData G), ∃ dir lnk : G.Dart → ℚ,
      ∀ f : H.ρ.Face, HK.S5.chStar H dir lnk (Sum.inr f) ≤ 0

/-- If every face ends with charge at most `0`, the total charge `8` gives a contradiction. -/
theorem false_of_face_bounds {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (H : HK.HKData G) (dir lnk : G.Dart → ℚ)
    (hf : ∀ f : H.ρ.Face, HK.S5.chStar H dir lnk (Sum.inr f) ≤ 0) : False := by
  have h8 := HK.S5.sum_chStar H dir lnk
  rw [Fintype.sum_sum_type] at h8
  have h0 : ∑ v : V, HK.S5.chStar H dir lnk (Sum.inl v) = 0 :=
    Finset.sum_eq_zero fun v _ => HK.S5.chStar_inl H dir lnk v
  have hle : ∑ f : H.ρ.Face, HK.S5.chStar H dir lnk (Sum.inr f) ≤ 0 :=
    Finset.sum_nonpos fun f _ => hf f
  linarith

/-- The face bound gives the core statement. -/
theorem core_of_face_bounds (h : FaceBoundStatement.{u}) : HKCoreStatement.{u} := by
  intro V _ _ G _ H
  obtain ⟨dir, lnk, hf⟩ := h V G H
  exact false_of_face_bounds H dir lnk hf

/-- The Erdős–Gyárfás conjecture for cubic planar graphs, from the face bound. -/
theorem cubic_planar_of_face_bounds (h : FaceBoundStatement.{u}) :
    Controls.PlanarStatement.{u} :=
  cubic_planar_of_core (core_of_face_bounds h)

end Erdos64.Planar.Top
