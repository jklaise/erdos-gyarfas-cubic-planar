/-
Erdős Problem 64 for cubic planar graphs: item 2.5 (1) for the face `g_1` (by rotation of the
configuration; track H2b1).
-/
module

public import Erdos64.Planar.HK.S2.Item25
public import Erdos64.Planar.HK.S2.Rotate

/-!
# Item 2.5 (1) for `g_1`

The face `g_1 = gFace H d₀ 1` is the face `g_0` of the rotated configuration `fdart d₀ 1`
(`gFace_fdart_one`), and the labels are permuted by `sigmaW` (`W_fdart_one`). So the labelled
vertices on `g_1` are `W 4, W 8, W 7` (`y_1`, `p^1_1`, `p^0_2`), and the positional form holds.
-/

@[expose] public section

namespace Erdos64.Planar.HK.S2

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Dg_fdart_one (H : HK.HKData G) (d₀ : G.Dart) :
    Dg H (H.ρ.fdart d₀ 1) 0 = Dg H d₀ 1 := by
  unfold Dg
  rw [ed_fdart_one]

/-- **Item 2.5 (1) for `g_1`.** If `|g_1| ≤ 18`, the labelled vertices on `g_1` are `W 4, W 7,`
  `W 8`. -/
theorem item25_one_1 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀)
    (hL : H.ρ.faceLen (gFace H d₀ 1) ≤ 18) (c : Fin 12)
    (hc : W H d₀ c ∈ H.ρ.faceVerts (gFace H d₀ 1)) : c = 4 ∨ c = 8 ∨ c = 7 := by
  obtain ⟨c', hc'⟩ := sigmaW_surj c
  have hS' := conf_fdart_one hS
  have hL' : H.ρ.faceLen (gFace H (H.ρ.fdart d₀ 1) 0) ≤ 18 := by
    rw [gFace_fdart_one]
    exact hL
  have hc'' : W H (H.ρ.fdart d₀ 1) c' ∈ H.ρ.faceVerts (gFace H (H.ρ.fdart d₀ 1) 0) := by
    rw [W_fdart_one hS, hc', gFace_fdart_one]
    exact hc
  rcases item25_one hS' hL' c' hc'' with h | h | h
  · rw [← hc', h]
    left
    rfl
  · rw [← hc', h]
    right
    left
    rfl
  · rw [← hc', h]
    right
    right
    rfl

/-- **Item 2.5 (1), positional form for `g_1`.** -/
theorem item25_one_pos_1 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀)
    (hL : H.ρ.faceLen (gFace H d₀ 1) ≤ 18) (p : ℕ) (hp3 : 3 ≤ p)
    (hpL : p < H.ρ.faceLen (H.ρ.face (Dg H d₀ 1))) (c : Fin 12) :
    H.ρ.fvert (Dg H d₀ 1) p ≠ W H d₀ c := by
  have hS' := conf_fdart_one hS
  have hL' : H.ρ.faceLen (gFace H (H.ρ.fdart d₀ 1) 0) ≤ 18 := by
    rw [gFace_fdart_one]
    exact hL
  have hpL' : p < H.ρ.faceLen (H.ρ.face (Dg H (H.ρ.fdart d₀ 1) 0)) := by
    rw [Dg_fdart_one]
    exact hpL
  obtain ⟨c', hc'⟩ := sigmaW_surj c
  intro h
  apply item25_one_pos hS' hL' p hp3 hpL' c'
  rw [Dg_fdart_one, W_fdart_one hS, hc']
  exact h

/-- **Item 2.5 (1) for `g_2`.** If `|g_2| ≤ 18`, the labelled vertices on `g_2` are `W 5, W 9, W
  10`. -/
theorem item25_one_2 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀)
    (hL : H.ρ.faceLen (gFace H d₀ 2) ≤ 18) (c : Fin 12)
    (hc : W H d₀ c ∈ H.ρ.faceVerts (gFace H d₀ 2)) : c = 5 ∨ c = 10 ∨ c = 9 := by
  obtain ⟨c', hc'⟩ := sigmaW_surj c
  have hS' := conf_fdart_one hS
  have hL' : H.ρ.faceLen (gFace H (H.ρ.fdart d₀ 1) 1) ≤ 18 := hL
  have hc'' : W H (H.ρ.fdart d₀ 1) c' ∈ H.ρ.faceVerts (gFace H (H.ρ.fdart d₀ 1) 1) := by
    rw [W_fdart_one hS, hc']
    exact hc
  rcases item25_one_1 hS' hL' c' hc'' with h | h | h
  · rw [← hc', h]
    left
    rfl
  · rw [← hc', h]
    right
    left
    rfl
  · rw [← hc', h]
    right
    right
    rfl

/-- **Item 2.5 (1), positional form for `g_2`.** -/
theorem item25_one_pos_2 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀)
    (hL : H.ρ.faceLen (gFace H d₀ 2) ≤ 18) (p : ℕ) (hp3 : 3 ≤ p)
    (hpL : p < H.ρ.faceLen (H.ρ.face (Dg H d₀ 2))) (c : Fin 12) :
    H.ρ.fvert (Dg H d₀ 2) p ≠ W H d₀ c := by
  have hS' := conf_fdart_one hS
  have hL' : H.ρ.faceLen (gFace H (H.ρ.fdart d₀ 1) 1) ≤ 18 := hL
  have hDg : Dg H (H.ρ.fdart d₀ 1) 1 = Dg H d₀ 2 := rfl
  have hpL' : p < H.ρ.faceLen (H.ρ.face (Dg H (H.ρ.fdart d₀ 1) 1)) := by
    rw [hDg]
    exact hpL
  obtain ⟨c', hc'⟩ := sigmaW_surj c
  intro h
  apply item25_one_pos_1 hS' hL' p hp3 hpL' c'
  rw [W_fdart_one hS, hc']
  exact h

/-- The labelled vertices at the first three positions of `g_2`. -/
theorem walk2 {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    H.ρ.fvert (Dg H d₀ 2) 0 = W H d₀ 10 ∧ H.ρ.fvert (Dg H d₀ 2) 1 = W H d₀ 5 ∧
      H.ρ.fvert (Dg H d₀ 2) 2 = W H d₀ 9 := by
  have e : ed H d₀ (2 + 2) = ed H d₀ 1 := ed_add_three hS 1
  have hlen : H.ρ.faceLen (H.ρ.face (ed H d₀ (2 + 2))) = 6 := by
    rw [e]
    exact hS.len6₁
  refine ⟨fvert_Dg_zero H d₀ 2, ?_, ?_⟩
  · rw [fvert_Dg_one, fvert_ed_two]
    rfl
  · rw [fvert_Dg_two hS 2 hlen, e]
    rfl

end Erdos64.Planar.HK.S2
