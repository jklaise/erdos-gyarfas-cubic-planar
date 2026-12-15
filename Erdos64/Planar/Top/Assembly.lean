/-
Erdős Problem 64 for cubic planar graphs: the face bound assembled by face size.
-/
module

public import Erdos64.Planar.HK.S5.Five2
public import Erdos64.Planar.HK.S5.Sole
public import Erdos64.Planar.HK.S5.Three9
public import Erdos64.Planar.HK.S5.Large
public import Erdos64.Planar.Top.Core

/-!
# The face bound by face size

This file collects the face bounds of [HK] Section 5 for the concrete tables `HK.S5.dir`,
`HK.S5.lnk` of Rules 1–11, by the length `n` of the face:

* `n = 3`: `HK.S5.chStar_three_holds` (proved; `HK/S5/Three*.lean`);
* `n = 5`: `HK.S5.chStar_five` (proved);
* `n = 6`: `HK.S5.chStar_six_tables` (proved);
* `n = 7`: `HK.S5.chStar_seven_holds` (proved; `HK/S5/{Delta0,Distinct7,Sole}.lean`);
* `9 ≤ n ≤ 71`: [HK] Lemmas 5.6 and 5.7, open (`BoundMid`);
* `n ≥ 72`: [HK] Lemma 5.5, `HK.S5.chStar_le_zero`, from the Section 3 inputs and the Table 5.4
  bound (`LargeInputs`);
* `n ∈ {4, 8}` and `n < 3` do not occur (`HK.HKData.faceLen_notMem_U7`, `three_le_faceLen`).

`FaceInputs H` is the conjunction of the open inputs for one graph.
`face_bound_of_inputs` gives the face bound from them, and `cubic_planar_of_inputs` gives the
statement of `cubic_planar` (`ChallengePlanar.lean`) from `FaceInputs` for every graph with the
interface.
-/

@[expose] public section

universe u

namespace Erdos64.Planar.Top

open SimpleGraph HK.S5

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- [HK] Lemma 5.2 for faces of length `3` (proved: `bound3_holds`). -/
def Bound3 (H : HK.HKData G) : Prop :=
  ∀ d₀ : G.Dart, H.ρ.faceLen (H.ρ.face d₀) = 3 →
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0

/-- `Bound3` holds for every graph with the interface. -/
theorem bound3_holds (H : HK.HKData G) : Bound3 H := fun d₀ h => chStar_three_holds H d₀ h

/-- [HK] Lemmas 5.6 and 5.7: faces of length `9` to `71` (open). -/
def BoundMid (H : HK.HKData G) : Prop :=
  ∀ d₀ : G.Dart, 9 ≤ H.ρ.faceLen (H.ρ.face d₀) → H.ρ.faceLen (H.ρ.face d₀) ≤ 71 →
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0

/-- The inputs of [HK] Lemma 5.5 for a face of length at least `72`: a finite family of clusters
with disjoint paths (3.4(1)), that covers the direct senders (5.3(1)), outside of which every
vertex sends at most `1/3` (5.3(5)), and whose charges satisfy the Table 5.4 bound `17/18`. -/
def LargeInputs (H : HK.HKData G) : Prop :=
  ∀ d₀ : G.Dart, 72 ≤ H.ρ.faceLen (H.ρ.face d₀) →
    ∃ R : Finset (HK.S3.Cluster H (H.ρ.face d₀)),
      (∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) ∧
      (∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → dir H d.symm ≠ 0 →
        ∃ c ∈ R, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i) ∧
      (∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → (∀ c ∈ R, d.fst ∉ c.pathVerts) →
        ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3) ∧
      (∀ c ∈ R, chf H c ≤ 17 / 18 * (c.T.path.length : ℚ))

/-- The open inputs of the face bound for one graph with the interface. -/
structure FaceInputs (H : HK.HKData G) : Prop where
  mid : BoundMid H
  large : LargeInputs H

/-- The face bound from the open inputs. -/
theorem face_bound_of_inputs (H : HK.HKData G) (hI : FaceInputs H) (f : H.ρ.Face) :
    chStar H (dir H) (lnk H) (Sum.inr f) ≤ 0 := by
  obtain ⟨d₀, rfl⟩ := Quotient.exists_rep f
  change chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0
  have h3 := H.three_le_faceLen (H.ρ.face d₀)
  have hU := H.faceLen_notMem_U7 (H.ρ.face d₀)
  simp only [HK.U7, Finset.mem_insert, Finset.mem_singleton, not_or] at hU
  obtain ⟨h4, h8, -, -, -, -⟩ := hU
  by_cases hsmall : H.ρ.faceLen (H.ρ.face d₀) ≤ 8
  · have hcases : H.ρ.faceLen (H.ρ.face d₀) = 3 ∨ H.ρ.faceLen (H.ρ.face d₀) = 5 ∨
        H.ρ.faceLen (H.ρ.face d₀) = 6 ∨ H.ρ.faceLen (H.ρ.face d₀) = 7 := by omega
    rcases hcases with h | h | h | h
    · exact chStar_three_holds H d₀ h
    · exact chStar_five H d₀ h
    · exact (chStar_six_tables H d₀ h).le
    · exact chStar_seven_holds H d₀ h
  · by_cases hmid : H.ρ.faceLen (H.ρ.face d₀) ≤ 71
    · exact hI.mid d₀ (by omega) hmid
    · obtain ⟨R, hdisj, hcover, hvs, hfr⟩ := hI.large d₀ (by omega)
      exact chStar_le_zero H d₀ (by omega) R hdisj hcover hvs hfr

/-- The face bound statement from the open inputs for every graph with the interface. -/
theorem faceBound_of_inputs
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : HK.HKData G), FaceInputs H) : FaceBoundStatement.{u} :=
  fun V _ _ G _ H => ⟨dir H, lnk H, face_bound_of_inputs H (h V G H)⟩

/-- The Erdős–Gyárfás conjecture for cubic planar graphs, from the open inputs. -/
theorem cubic_planar_of_inputs
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : HK.HKData G), FaceInputs H) : Controls.PlanarStatement.{u} :=
  cubic_planar_of_face_bounds (faceBound_of_inputs h)

end Erdos64.Planar.Top
