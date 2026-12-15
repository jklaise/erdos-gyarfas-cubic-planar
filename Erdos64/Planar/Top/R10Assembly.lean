/-
Erdős Problem 64 for cubic planar graphs: the face bound with rule R10, assembled by face size
(agent R10D).
-/
module

public import Erdos64.Planar.Top.Assembly
public import Erdos64.Planar.HK.S5.R10Bound
public import Erdos64.Planar.HK.S5.R10Split

/-!
# The face bound with rule R10

The witness amounts are `dirR H = dir H + r10 H` (`HK/S5/R10Rule.lean`) and `lnk H`. By face length:

* `3, 5, 6, 7`: unchanged (`chStar_dirR_eq_small`), so the proved theorems apply;
* `9` and `11..24`: unchanged, named input `BoundMidLow` (the old tables);
* `10`: `chStar_R10_ten` from the named input `Rcv10`;
* `25..71`: named input `BoundMidR10` (the R10 receipts included; evidence: the DP of the R10D report);
* `≥ 72`: `chStar_le_zero_R10` from the named input `LargeInputsR`.

`FaceInputsR H` collects the named inputs. `faceBound_of_inputsR` gives `FaceBoundStatement` and
`cubic_planar_of_inputsR` the statement of `cubic_planar`, as `Top/Assembly.lean` does for
`FaceInputs`. Every open item is a named `Prop`; nothing is assumed by `sorry` or by an axiom.

With the even split (`HK/S5/R10Split.lean`) the input at `≥ 72` becomes `LargeInputsSplit` (the old
Section 3 inputs and the per-cluster bound I-72 for the even-split weights) plus `R10ExcLe`
(`largeInputsR_of_split`). `FaceInputsRS` collects these inputs, and `cubic_planar_of_inputsRS` gives
the statement of `cubic_planar` from them.
-/

@[expose] public section

universe u

namespace Erdos64.Planar.Top

open SimpleGraph HK.S5

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Named input: faces of length `9` and `11` to `24` under the old tables. R10 does not change
their modified charge (`chStar_dirR_eq_small`). -/
def BoundMidLow (H : HK.HKData G) : Prop :=
  ∀ d₀ : G.Dart, 9 ≤ H.ρ.faceLen (H.ρ.face d₀) → H.ρ.faceLen (H.ρ.face d₀) ≤ 24 →
    H.ρ.faceLen (H.ρ.face d₀) ≠ 10 → chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0

/-- Named input: faces of length `25` to `71` with the R10 receipts. -/
def BoundMidR10 (H : HK.HKData G) : Prop :=
  ∀ d₀ : G.Dart, 25 ≤ H.ρ.faceLen (H.ρ.face d₀) → H.ρ.faceLen (H.ρ.face d₀) ≤ 71 →
    chStar H (dirR H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0

/-- Named input: the inputs of `chStar_le_zero_R10` for every face of length at least `72`: a family
of clusters with disjoint paths (3.4(1)), covering the direct senders (5.3(1)), with at most `1/3` on
every vertex off the paths (5.3(5)), and a weight on the positions that covers the R10 receipts, is at
most `11/18` off the paths, and keeps every cluster within `17/18` of its path vertices. -/
def LargeInputsR (H : HK.HKData G) : Prop :=
  ∀ d₀ : G.Dart, 72 ≤ H.ρ.faceLen (H.ρ.face d₀) →
    ∃ R : Finset (HK.S3.Cluster H (H.ρ.face d₀)), ∃ w : ℕ → ℚ,
      (∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) ∧
      (∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → dir H d.symm ≠ 0 →
        ∃ c ∈ R, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i) ∧
      (∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → (∀ c ∈ R, d.fst ∉ c.pathVerts) →
        ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3) ∧
      (∑ j ∈ Finset.range (H.ρ.faceLen (H.ρ.face d₀)), r10 H (H.ρ.fdart d₀ j).symm ≤
        ∑ j ∈ Finset.range (H.ρ.faceLen (H.ρ.face d₀)), w j) ∧
      (∀ v ∈ Finset.range (H.ρ.faceLen (H.ρ.face d₀)),
        (∀ c ∈ R, v ∉ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀))) →
          w v ≤ 11 / 18) ∧
      (∀ c ∈ R, chf H c +
        ∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)), w v ≤
          17 / 18 * (c.T.path.length : ℚ))

/-- The named inputs of the face bound with R10, for one graph with the interface. -/
structure FaceInputsR (H : HK.HKData G) : Prop where
  low : BoundMidLow H
  rcv : Rcv10 H
  mid : BoundMidR10 H
  large : LargeInputsR H

/-- The face bound with R10 from the named inputs. -/
theorem face_bound_of_inputsR (H : HK.HKData G) (hI : FaceInputsR H) (f : H.ρ.Face) :
    chStar H (dirR H) (lnk H) (Sum.inr f) ≤ 0 := by
  obtain ⟨d₀, rfl⟩ := Quotient.exists_rep f
  change chStar H (dirR H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0
  have h3 := H.three_le_faceLen (H.ρ.face d₀)
  have hU := H.faceLen_notMem_U7 (H.ρ.face d₀)
  simp only [HK.U7, Finset.mem_insert, Finset.mem_singleton, not_or] at hU
  obtain ⟨h4, h8, -, -, -, -⟩ := hU
  by_cases hsmall : H.ρ.faceLen (H.ρ.face d₀) ≤ 8
  · rw [chStar_dirR_eq_small H d₀ (by omega) (by omega)]
    have hcases : H.ρ.faceLen (H.ρ.face d₀) = 3 ∨ H.ρ.faceLen (H.ρ.face d₀) = 5 ∨
        H.ρ.faceLen (H.ρ.face d₀) = 6 ∨ H.ρ.faceLen (H.ρ.face d₀) = 7 := by omega
    rcases hcases with h | h | h | h
    · exact chStar_three_holds H d₀ h
    · exact chStar_five H d₀ h
    · exact (chStar_six_tables H d₀ h).le
    · exact chStar_seven_holds H d₀ h
  · by_cases h10 : H.ρ.faceLen (H.ρ.face d₀) = 10
    · exact chStar_R10_ten H hI.rcv d₀ h10
    · by_cases hlow : H.ρ.faceLen (H.ρ.face d₀) ≤ 24
      · rw [chStar_dirR_eq_small H d₀ (by omega) h10]
        exact hI.low d₀ (by omega) hlow h10
      · by_cases hmid : H.ρ.faceLen (H.ρ.face d₀) ≤ 71
        · exact hI.mid d₀ (by omega) hmid
        · obtain ⟨R, w, hdisj, hcover, hvs, hin, hw, hfr⟩ := hI.large d₀ (by omega)
          exact chStar_le_zero_R10 H d₀ (by omega) R hdisj hcover hvs w hin hw hfr

/-- The face bound statement from the named R10 inputs for every graph with the interface. -/
theorem faceBound_of_inputsR
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : HK.HKData G), FaceInputsR H) : FaceBoundStatement.{u} :=
  fun V _ _ G _ H => ⟨dirR H, lnk H, face_bound_of_inputsR H (h V G H)⟩

/-- The Erdős–Gyárfás conjecture for cubic planar graphs, from the named R10 inputs. -/
theorem cubic_planar_of_inputsR
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : HK.HKData G), FaceInputsR H) : Controls.PlanarStatement.{u} :=
  cubic_planar_of_face_bounds (faceBound_of_inputsR h)

/-- Named input I-72 with the even split: for every face of length at least `72`, the old Section 3
inputs and the per-cluster bound `chf c + (even-split weights of P(c)) ≤ 17/18 |P(c)|`. -/
def LargeInputsSplit (H : HK.HKData G) : Prop :=
  ∀ d₀ : G.Dart, 72 ≤ H.ρ.faceLen (H.ρ.face d₀) →
    ∃ R : Finset (HK.S3.Cluster H (H.ρ.face d₀)),
      (∀ c ∈ R, ∀ c' ∈ R, c ≠ c' → ∀ x ∈ c.pathVerts, x ∉ c'.pathVerts) ∧
      (∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → dir H d.symm ≠ 0 →
        ∃ c ∈ R, ∃ i, i + 1 < c.T.path.length ∧ d = H.ρ.fdart c.d₀ i) ∧
      (∀ d : G.Dart, H.ρ.face d = H.ρ.face d₀ → (∀ c ∈ R, d.fst ∉ c.pathVerts) →
        ownAmt H d + lnk H (H.ρ.rot d).symm ≤ 1 / 3) ∧
      (∀ c ∈ R, chf H c +
        ∑ v ∈ blockV (startOf H d₀ c) c.T.path.length (H.ρ.faceLen (H.ρ.face d₀)),
          r10Split H d₀ v ≤ 17 / 18 * (c.T.path.length : ℚ))

/-- The even split gives `LargeInputsR` from `LargeInputsSplit` and `R10ExcLe`. -/
theorem largeInputsR_of_split (H : HK.HKData G) (hE : R10ExcLe H) (h : LargeInputsSplit H) :
    LargeInputsR H := by
  intro d₀ hn
  obtain ⟨R, hdisj, hcover, hvs, hfr⟩ := h d₀ hn
  exact ⟨R, r10Split H d₀, hdisj, hcover, hvs, le_of_eq (sum_r10Split H d₀).symm,
    fun v _ _ => (r10Split_le H hE d₀ v).trans (by norm_num), hfr⟩

/-- The named inputs with the even split. -/
structure FaceInputsRS (H : HK.HKData G) : Prop where
  low : BoundMidLow H
  rcv : Rcv10 H
  mid : BoundMidR10 H
  exc : R10ExcLe H
  large : LargeInputsSplit H

theorem faceInputsR_of_RS (H : HK.HKData G) (h : FaceInputsRS H) : FaceInputsR H :=
  ⟨h.low, h.rcv, h.mid, largeInputsR_of_split H h.exc h.large⟩

/-- The Erdős–Gyárfás conjecture for cubic planar graphs, from the named R10 inputs with the even
split. -/
theorem cubic_planar_of_inputsRS
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : HK.HKData G), FaceInputsRS H) : Controls.PlanarStatement.{u} :=
  cubic_planar_of_inputsR fun V _ _ G _ H => faceInputsR_of_RS H (h V G H)

#print axioms Erdos64.Planar.Top.face_bound_of_inputsR
#print axioms Erdos64.Planar.Top.faceBound_of_inputsR
#print axioms Erdos64.Planar.Top.cubic_planar_of_inputsR
#print axioms Erdos64.Planar.Top.largeInputsR_of_split
#print axioms Erdos64.Planar.Top.cubic_planar_of_inputsRS

end Erdos64.Planar.Top
