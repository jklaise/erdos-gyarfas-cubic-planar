/-
Erdős Problem 64 for cubic planar graphs: the named input `R10ExcLe` from `Exc10` and the other face inputs
(agent R10F, 2026-12-03).
-/
module

public import Erdos64.Planar.Top.LgiLarge
public import Erdos64.Planar.Top.L72Exc

/-!
# `R10ExcLe` is not a separate input

`R10ExcLe H` (`HK/S5/R10Rule.lean`) bounds the R10 excess `r10Exc H f = max 0 (chStar (dir) f)` of EVERY face by
`1/3`. Only the faces of length `10` need the size-10 analysis (`Exc10`, `Top/L72Exc.lean`). Every other face has
`chStar` with the old tables at most `0`, given the other inputs of the face bound:

* lengths `3, 5, 6, 7`: the proved theorems `chStar_three_holds`, `chStar_five`, `chStar_six_tables`,
  `chStar_seven_holds`;
* lengths `9, 11..24`: `BoundMidLow`;
* lengths `25..71`: `BoundMidR10` and `chStar (dir) = chStar (dirR) - receipts` (a face of length other than `10`
  sends nothing, `r10_out_zero`; the receipts are nonnegative);
* lengths `≥ 72`: `LargeInputsSplit` gives `chf c ≤ 17/18 |P(c)|` (the even-split weights are nonnegative,
  `cns_chf_le_of_I72`), and the old `chStar_le_zero` applies. `largeInputsR_of_split` (which takes `R10ExcLe`) is
  not used, so there is no circle.

* `chStar_dir_le_zero_of_inputs`: `chStar (dir) ≤ 0` for every face of length other than `10`.
* `r10ExcLe_of_exc10`: `R10ExcLe` from `Exc10`, `BoundMidLow`, `BoundMidR10`, `LargeInputsSplit`.
* `LgiFaceInputsA10`, `LgiFaceInputsB10`: the inputs of `LgiFaceInputsA` / `LgiFaceInputsB` with `Exc10` in place of
  `R10ExcLe`; `lgi_cubic_planar_A10`, `lgi_cubic_planar_B10`: the statement of `cubic_planar` from them.
-/

@[expose] public section

universe u

namespace Erdos64.Planar.Top

open SimpleGraph Finset HK.S5

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The old-table charge of every face of length other than `10` is at most `0`**, given `BoundMidLow`,
`BoundMidR10` and `LargeInputsSplit`. -/
theorem chStar_dir_le_zero_of_inputs (H : HK.HKData G) (hL : BoundMidLow H) (hM : BoundMidR10 H)
    (hS : LargeInputsSplit H) (d₀ : G.Dart) (h10 : H.ρ.faceLen (H.ρ.face d₀) ≠ 10) :
    chStar H (dir H) (lnk H) (Sum.inr (H.ρ.face d₀)) ≤ 0 := by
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
  · by_cases hlow : H.ρ.faceLen (H.ρ.face d₀) ≤ 24
    · exact hL d₀ (by omega) hlow h10
    · by_cases hmid : H.ρ.faceLen (H.ρ.face d₀) ≤ 71
      · have hR := hM d₀ (by omega) hmid
        rw [chStar_dirR_face, r10_out_zero H d₀ h10] at hR
        have hin : 0 ≤ ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), r10 H (H.ρ.fdart d₀ j).symm :=
          Finset.sum_nonneg (fun j _ => r10_nonneg H _)
        linarith
      · obtain ⟨R, hdisj, hcover, hvs, hfr⟩ := hS d₀ (by omega)
        exact chStar_le_zero H d₀ (by omega) R hdisj hcover hvs
          (fun c hc => cns_chf_le_of_I72 H d₀ c (hfr c hc))

/-- **`R10ExcLe` from `Exc10` and the other face inputs.** -/
theorem r10ExcLe_of_exc10 (H : HK.HKData G) (hE : L72.Exc10 H) (hL : BoundMidLow H) (hM : BoundMidR10 H)
    (hS : LargeInputsSplit H) : R10ExcLe H := by
  intro f
  obtain ⟨d₀, rfl⟩ := Quotient.exists_rep f
  change r10Exc H (H.ρ.face d₀) ≤ 1 / 3
  by_cases h10 : H.ρ.faceLen (H.ρ.face d₀) = 10
  · exact hE _ h10
  · have h := chStar_dir_le_zero_of_inputs H hL hM hS d₀ h10
    unfold r10Exc
    exact max_le (by norm_num) (by linarith)

/-- The inputs of `LgiFaceInputsA` with `Exc10` in place of `R10ExcLe`. -/
structure LgiFaceInputsA10 (H : HK.HKData G) : Prop where
  low : BoundMidLow H
  rcv : Rcv10 H
  mid : BoundMidR10 H
  exc10 : L72.Exc10 H
  large : LgiLargeA H

/-- The inputs of `LgiFaceInputsB` with `Exc10` in place of `R10ExcLe`. -/
structure LgiFaceInputsB10 (H : HK.HKData G) : Prop where
  low : BoundMidLow H
  rcv : Rcv10 H
  mid : BoundMidR10 H
  exc10 : L72.Exc10 H
  large : LgiLargeB H

theorem lgiFaceInputsA_of_A10 (H : HK.HKData G) (h : LgiFaceInputsA10 H) : LgiFaceInputsA H :=
  ⟨h.low, h.rcv, h.mid, r10ExcLe_of_exc10 H h.exc10 h.low h.mid (lgi_largeInputsSplit_A H h.large), h.large⟩

theorem lgiFaceInputsB_of_B10 (H : HK.HKData G) (h : LgiFaceInputsB10 H) : LgiFaceInputsB H :=
  ⟨h.low, h.rcv, h.mid, r10ExcLe_of_exc10 H h.exc10 h.low h.mid (lgi_largeInputsSplit_B H h.large), h.large⟩

/-- The Erdős–Gyárfás conjecture for cubic planar graphs from the inputs of route A with `Exc10`. -/
theorem lgi_cubic_planar_A10
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : HK.HKData G), LgiFaceInputsA10 H) : Controls.PlanarStatement.{u} :=
  lgi_cubic_planar_A fun V _ _ G _ H => lgiFaceInputsA_of_A10 H (h V G H)

/-- The Erdős–Gyárfás conjecture for cubic planar graphs from the inputs of route B with `Exc10`. -/
theorem lgi_cubic_planar_B10
    (h : ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (H : HK.HKData G), LgiFaceInputsB10 H) : Controls.PlanarStatement.{u} :=
  lgi_cubic_planar_B fun V _ _ G _ H => lgiFaceInputsB_of_B10 H (h V G H)

#print axioms chStar_dir_le_zero_of_inputs
#print axioms r10ExcLe_of_exc10
#print axioms lgi_cubic_planar_A10
#print axioms lgi_cubic_planar_B10

end Erdos64.Planar.Top
