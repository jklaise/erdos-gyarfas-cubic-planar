/-
Erdős Problem 64 for cubic planar graphs: the modified charge of a face ([HK] Lemma 5.2).
-/
module

public import Erdos64.Planar.HK.S5.Rules

/-!
# Faces: the modified charge in local coordinates, and Lemma 5.2 for `|f| = 6`

For a face `f = face d₀` of length `n`, the darts of `f` are `fdart d₀ j` (`j < n`), the spoke at the
`j`-th vertex is `spoke d₀ j = rot (fdart d₀ j)`, and `(spoke d₀ j).symm` is the dart whose link
arrives at `f`. `chStar_face` writes the modified charge of `f` as a sum over these `n` positions.
`chStar_six` is Lemma 5.2 for `|f| = 6`; it uses only the size gates of the transfer tables
(hypotheses `hdir`, `hdir'`, `hlnk`, `hlnk'`, stated as properties of the tables of Rules 1–11).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S5

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open scoped Classical

/-- The darts of the face of `d₀`, in the order of the face. -/
theorem sum_darts (H : HK.HKData G) (d₀ : G.Dart) (φ : G.Dart → ℚ) :
    ∑ d ∈ H.ρ.darts (H.ρ.face d₀), φ d =
      ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), φ (H.ρ.fdart d₀ j) := by
  have hset : H.ρ.darts (H.ρ.face d₀) =
      (range (H.ρ.faceLen (H.ρ.face d₀))).image (H.ρ.fdart d₀) := by
    ext d
    rw [RotationSystem.mem_darts, mem_image]
    constructor
    · intro h
      obtain ⟨j, hj, hjd⟩ := H.ρ.exists_fdart_eq d₀ h
      exact ⟨j, mem_range.2 hj, hjd⟩
    · rintro ⟨j, -, rfl⟩
      exact H.ρ.face_fdart d₀ j
  rw [hset, Finset.sum_image]
  intro i hi j hj h
  exact H.ρ.fdart_injOn d₀ (mem_range.1 hi) (mem_range.1 hj) h

theorem sum_eq_face (H : HK.HKData G) (d₀ : G.Dart) (φ : G.Dart → ℚ) :
    ∑ d : G.Dart, (if H.ρ.face d₀ = H.ρ.face d then φ d else 0) =
      ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), φ (H.ρ.fdart d₀ j) := by
  simp only [eq_comm (a := H.ρ.face d₀)]
  rw [← sum_darts H d₀ φ, ← Finset.sum_filter]
  rfl

theorem sum_eq_sender (H : HK.HKData G) (d₀ : G.Dart) (ψ : G.Dart → ℚ) :
    ∑ d : G.Dart, (if H.ρ.face d₀ = H.ρ.face (H.ρ.rot (H.ρ.rot d)) then ψ d else 0) =
      ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), ψ (H.ρ.spoke d₀ j) := by
  have h := Equiv.sum_comp H.ρ.rot
    (fun d => if H.ρ.face d₀ = H.ρ.face (H.ρ.rot (H.ρ.rot d)) then ψ d else 0)
  simp only [H.ρ.rot_rot_rot H.cubic] at h
  rw [← h, sum_eq_face H d₀ (fun d => ψ (H.ρ.rot d))]
  rfl

/-- The involution of darts `d ↦ d.symm`. -/
def symmE : G.Dart ≃ G.Dart :=
  ⟨Dart.symm, Dart.symm, Dart.symm_symm, Dart.symm_symm⟩

theorem sum_eq_symm (H : HK.HKData G) (d₀ : G.Dart) (φ : G.Dart → ℚ) :
    ∑ d : G.Dart, (if H.ρ.face d₀ = H.ρ.face d.symm then φ d else 0) =
      ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), φ (H.ρ.fdart d₀ j).symm := by
  rw [Fintype.sum_equiv symmE (fun d => if H.ρ.face d₀ = H.ρ.face d.symm then φ d else 0)
    (fun d => if H.ρ.face d₀ = H.ρ.face d then φ d.symm else 0)
    (fun d => by simp only [symmE, Equiv.coe_fn_mk, Dart.symm_symm])]
  exact sum_eq_face H d₀ (fun d => φ d.symm)

theorem sum_eq_recv (H : HK.HKData G) (d₀ : G.Dart) (ψ : G.Dart → ℚ) :
    ∑ d : G.Dart, (if H.ρ.face d₀ = H.ρ.face (H.ρ.rot (H.ρ.rot d.symm)) then ψ d else 0) =
      ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), ψ (H.ρ.spoke d₀ j).symm := by
  rw [Fintype.sum_equiv symmE
    (fun d => if H.ρ.face d₀ = H.ρ.face (H.ρ.rot (H.ρ.rot d.symm)) then ψ d else 0)
    (fun d => if H.ρ.face d₀ = H.ρ.face (H.ρ.rot (H.ρ.rot d)) then ψ d.symm else 0)
    (fun d => by simp only [symmE, Equiv.coe_fn_mk, Dart.symm_symm])]
  exact sum_eq_sender H d₀ (fun d => ψ d.symm)

/-- The vertex and link sends into a face (the `inr` column of `send`). -/
theorem sum_send_to_inr (H : HK.HKData G) (dir lnk : G.Dart → ℚ) (f : H.ρ.Face) :
    ∑ y, send H dir lnk y (Sum.inr f) =
      ∑ d : G.Dart, ((if f = H.ρ.face d then ownAmt H d else 0) +
        (if f = H.ρ.face d.symm then dir d else 0) +
        (if f = H.ρ.face (H.ρ.rot (H.ρ.rot d.symm)) then lnk d else 0)) := by
  unfold send
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  simp only [Finset.sum_add_distrib, sum_ite_and_right, sum_ite_and_left, Sum.inr.injEq,
    reduceCtorEq, ↓reduceIte, add_zero, zero_add, false_and, and_false, Finset.sum_const_zero]

/-- The sends out of a face (the `inr` row of `send`). -/
theorem sum_send_inr (H : HK.HKData G) (dir lnk : G.Dart → ℚ) (f : H.ρ.Face) :
    ∑ y, send H dir lnk (Sum.inr f) y =
      ∑ d : G.Dart, ((if f = H.ρ.face d then dir d else 0) +
        (if f = H.ρ.face (H.ρ.rot (H.ρ.rot d)) then lnk d else 0)) := by
  unfold send
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  simp only [Finset.sum_add_distrib, sum_ite_and_right, sum_ite_and_left, Sum.inr.injEq,
    reduceCtorEq, ↓reduceIte, add_zero, zero_add, false_and, and_false, Finset.sum_const_zero]

/-- The modified charge of a face in local coordinates: the `n` darts `fdart d₀ j` of the face
send the direct legs `dir (fdart d₀ j)` and the link legs `lnk (spoke d₀ j)`, and receive the own
amounts `ownAmt (fdart d₀ j)`, the direct legs `dir (fdart d₀ j).symm` and the links
`lnk (spoke d₀ j).symm`. -/
theorem chStar_face (H : HK.HKData G) (dir lnk : G.Dart → ℚ) (d₀ : G.Dart) :
    chStar H dir lnk (Sum.inr (H.ρ.face d₀)) =
      (4 - (H.ρ.faceLen (H.ρ.face d₀) : ℚ)) -
        ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)), (dir (H.ρ.fdart d₀ j) + lnk (H.ρ.spoke d₀ j)) +
        ∑ j ∈ range (H.ρ.faceLen (H.ρ.face d₀)),
          (ownAmt H (H.ρ.fdart d₀ j) + dir (H.ρ.fdart d₀ j).symm +
            lnk (H.ρ.spoke d₀ j).symm) := by
  unfold chStar
  rw [sum_send_inr, sum_send_to_inr]
  simp only [ch, Finset.sum_add_distrib]
  rw [sum_eq_face H d₀ dir, sum_eq_sender H d₀ lnk, sum_eq_face H d₀ (ownAmt H),
    sum_eq_symm H d₀ dir, sum_eq_recv H d₀ lnk]

/-- The own amount of a vertex of a `6`-face is `1/3` ([HK] Rule 13/15). -/
theorem ownVal_six (b c : ℕ) (r : Prop) : ownVal 6 b c r = 1 / 3 := by
  unfold ownVal
  have h12 : ¬ P12 6 b c := by unfold P12; omega
  have h14 : ¬ P14 6 b c := by unfold P14; omega
  rw [if_neg h12]
  by_cases h13 : P13 6 b c
  · rw [if_pos h13]
    norm_num
  · rw [if_neg h13, if_neg h14]

theorem ownAmt_six (H : HK.HKData G) (d : G.Dart) (h6 : H.ρ.faceLen (H.ρ.face d) = 6) :
    ownAmt H d = 1 / 3 := by
  unfold ownAmt
  rw [h6, ownVal_six]

/-- [HK] Lemma 5.2 for `|f| = 6`: a `6`-face ends with modified charge `0`. The transfer tables
send nothing out of a face of length other than `3` or `5` (`hdir`, `hlnk`), and send to a face
only if its length is at least `7` (`hdir'`, `hlnk'`). -/
theorem chStar_six (H : HK.HKData G) (dir lnk : G.Dart → ℚ)
    (hdir : ∀ d : G.Dart, H.ρ.faceLen (H.ρ.face d) ≠ 3 → H.ρ.faceLen (H.ρ.face d) ≠ 5 →
      dir d = 0)
    (hdir' : ∀ d : G.Dart, H.ρ.faceLen (H.ρ.face d.symm) < 7 → dir d = 0)
    (hlnk : ∀ d : G.Dart, H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) ≠ 3 →
      H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) ≠ 5 → lnk d = 0)
    (hlnk' : ∀ d : G.Dart, H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d.symm))) < 7 → lnk d = 0)
    (d₀ : G.Dart) (h6 : H.ρ.faceLen (H.ρ.face d₀) = 6) :
    chStar H dir lnk (Sum.inr (H.ρ.face d₀)) = 0 := by
  rw [chStar_face, h6]
  have hout : ∀ j ∈ range 6, dir (H.ρ.fdart d₀ j) + lnk (H.ρ.spoke d₀ j) = 0 := by
    intro j _
    have hf : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ j)) = 6 := by
      rw [H.ρ.face_fdart, h6]
    have hs : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d₀ j)))) = 6 := by
      have : H.ρ.rot (H.ρ.rot (H.ρ.spoke d₀ j)) = H.ρ.fdart d₀ j := by
        unfold RotationSystem.spoke
        exact H.ρ.rot_rot_rot H.cubic _
      rw [this, hf]
    rw [hdir _ (by omega) (by omega), hlnk _ (by omega) (by omega)]
    ring
  have hin : ∀ j ∈ range 6, ownAmt H (H.ρ.fdart d₀ j) + dir (H.ρ.fdart d₀ j).symm +
      lnk (H.ρ.spoke d₀ j).symm = 1 / 3 := by
    intro j _
    have hf : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ j)) = 6 := by
      rw [H.ρ.face_fdart, h6]
    have h1 : dir (H.ρ.fdart d₀ j).symm = 0 := by
      apply hdir'
      rw [Dart.symm_symm, hf]
      norm_num
    have h2 : lnk (H.ρ.spoke d₀ j).symm = 0 := by
      apply hlnk'
      have : H.ρ.rot (H.ρ.rot (H.ρ.spoke d₀ j).symm.symm) = H.ρ.fdart d₀ j := by
        rw [Dart.symm_symm]
        unfold RotationSystem.spoke
        exact H.ρ.rot_rot_rot H.cubic _
      rw [this, hf]
      norm_num
    rw [ownAmt_six H _ hf, h1, h2]
    ring
  rw [Finset.sum_congr rfl hout, Finset.sum_congr rfl hin]
  simp
  norm_num

/-- The own amount of a vertex of a `7`-face is `1/3` ([HK] Rule 15). -/
theorem ownVal_seven (b c : ℕ) (r : Prop) : ownVal 7 b c r = 1 / 3 := by
  unfold ownVal
  have h12 : ¬ P12 7 b c := by unfold P12; omega
  have h13 : ¬ P13 7 b c := by unfold P13; omega
  have h14 : ¬ P14 7 b c := by unfold P14; omega
  rw [if_neg h12, if_neg h13, if_neg h14]

theorem ownAmt_seven (H : HK.HKData G) (d : G.Dart) (h7 : H.ρ.faceLen (H.ρ.face d) = 7) :
    ownAmt H d = 1 / 3 := by
  unfold ownAmt
  rw [h7, ownVal_seven]

/-- [HK] Lemma 5.2 for `|f| = 7`, reduced to the bound on the charge entering `f`: the seven
vertices send `1/3` each, the tables send nothing out of `f` (`hdir`, `hlnk`), and what enters `f`
through its neighbours and links is at most `2/3` (`hin`; this is the content of [HK] 5.2 for
`|f| = 7`: at most two `5`-neighbours, each sending at most `1/3` by Rule 9, and at most one
`(6,6,9)`-link, which excludes a `5`-neighbour by 2.11 and 2.3(0)). -/
theorem chStar_seven (H : HK.HKData G) (dir lnk : G.Dart → ℚ)
    (hdir : ∀ d : G.Dart, H.ρ.faceLen (H.ρ.face d) ≠ 3 → H.ρ.faceLen (H.ρ.face d) ≠ 5 →
      dir d = 0)
    (hlnk : ∀ d : G.Dart, H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) ≠ 3 →
      H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot d))) ≠ 5 → lnk d = 0)
    (d₀ : G.Dart) (h7 : H.ρ.faceLen (H.ρ.face d₀) = 7)
    (hin : ∑ j ∈ range 7, (dir (H.ρ.fdart d₀ j).symm + lnk (H.ρ.spoke d₀ j).symm) ≤ 2 / 3) :
    chStar H dir lnk (Sum.inr (H.ρ.face d₀)) ≤ 0 := by
  rw [chStar_face, h7]
  have hout : ∀ j ∈ range 7, dir (H.ρ.fdart d₀ j) + lnk (H.ρ.spoke d₀ j) = 0 := by
    intro j _
    have hf : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ j)) = 7 := by
      rw [H.ρ.face_fdart, h7]
    have hs : H.ρ.faceLen (H.ρ.face (H.ρ.rot (H.ρ.rot (H.ρ.spoke d₀ j)))) = 7 := by
      have : H.ρ.rot (H.ρ.rot (H.ρ.spoke d₀ j)) = H.ρ.fdart d₀ j := by
        unfold RotationSystem.spoke
        exact H.ρ.rot_rot_rot H.cubic _
      rw [this, hf]
    rw [hdir _ (by omega) (by omega), hlnk _ (by omega) (by omega)]
    ring
  have hown : ∀ j ∈ range 7, ownAmt H (H.ρ.fdart d₀ j) + dir (H.ρ.fdart d₀ j).symm +
      lnk (H.ρ.spoke d₀ j).symm = 1 / 3 + (dir (H.ρ.fdart d₀ j).symm +
        lnk (H.ρ.spoke d₀ j).symm) := by
    intro j _
    have hf : H.ρ.faceLen (H.ρ.face (H.ρ.fdart d₀ j)) = 7 := by
      rw [H.ρ.face_fdart, h7]
    rw [ownAmt_seven H _ hf]
    ring
  rw [Finset.sum_congr rfl hout, Finset.sum_congr rfl hown, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_const_zero]
  norm_num
  linarith

end Erdos64.Planar.HK.S5

end
