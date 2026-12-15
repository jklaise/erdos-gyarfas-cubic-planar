/-
Erdős Problem 64 for cubic planar graphs: the rotation of the configuration S666 (track H2b1).
The darts `fdart d₀ 1` gives the same configuration with the indices shifted by one.
-/
module

public import Erdos64.Planar.HK.S2.Setup666Faces

/-!
# Rotation of the configuration S666

Let `Conf H d₀`. The dart `d₁ = fdart d₀ 1` satisfies `Conf H d₁` (`conf_fdart_one`), and every
named object of index `j` for `d₁` is the object of index `j + 1` for `d₀`: `ed`, `spoke`, `fvert`,
`nbr`, `gFace`, `hFace` (`ed_fdart_one`, `spoke_fdart_one`, `fvert_fdart_one`, `gFace_fdart_one`,
`hFace_fdart_one`). The labels transform by the permutation `sigmaW`:
`W (fdart d₀ 1) c = W d₀ (sigmaW c)` (`W_fdart_one`).
-/

@[expose] public section

namespace Erdos64.Planar.HK.S2

open SimpleGraph Finset Erdos64.Planar

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The iterates of the face permutation from `fdart d₀ 1`. -/
theorem fdart_fdart_one (H : HK.HKData G) (d₀ : G.Dart) (k : ℕ) :
    H.ρ.fdart (H.ρ.fdart d₀ 1) k = H.ρ.fdart d₀ (k + 1) := by
  unfold RotationSystem.fdart
  rw [← Function.iterate_add_apply]

theorem nbr_fdart_one (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    H.ρ.nbr (H.ρ.fdart d₀ 1) j = H.ρ.nbr d₀ (j + 1) := by
  unfold RotationSystem.nbr
  rw [fdart_fdart_one]

theorem ed_fdart_one (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    ed H (H.ρ.fdart d₀ 1) j = ed H d₀ (j + 1) := by
  unfold ed
  rw [fdart_fdart_one]

theorem spoke_fdart_one (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    H.ρ.spoke (H.ρ.fdart d₀ 1) j = H.ρ.spoke d₀ (j + 1) := by
  unfold RotationSystem.spoke
  rw [fdart_fdart_one]

theorem fvert_fdart_one (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    H.ρ.fvert (H.ρ.fdart d₀ 1) j = H.ρ.fvert d₀ (j + 1) := by
  unfold RotationSystem.fvert
  rw [fdart_fdart_one]

theorem gFace_fdart_one (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    gFace H (H.ρ.fdart d₀ 1) j = gFace H d₀ (j + 1) := by
  unfold gFace
  rw [ed_fdart_one]

theorem hFace_fdart_one (H : HK.HKData G) (d₀ : G.Dart) (j : ℕ) :
    hFace H (H.ρ.fdart d₀ 1) j = hFace H d₀ (j + 1) := by
  unfold hFace
  rw [ed_fdart_one]

/-- The rotated configuration is a configuration. -/
theorem conf_fdart_one {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) :
    Conf H (H.ρ.fdart d₀ 1) where
  len3 := by
    rw [H.ρ.face_fdart]
    exact hS.len3
  len6₀ := by
    rw [nbr_fdart_one]
    exact hS.len6₁
  len6₁ := by
    rw [nbr_fdart_one]
    exact hS.len6₂
  len6₂ := by
    rw [nbr_fdart_one]
    have e : H.ρ.nbr d₀ (2 + 1) = H.ρ.nbr d₀ 0 := nbr_add_three hS 0
    rw [e]
    exact hS.len6₀

/-- The permutation of the labels under the rotation: `x_j ↦ x_{j+1}`, `y_j ↦ y_{j+1}`,
`p^j_k ↦ p^{j+1}_k`. -/
def sigmaW : Fin 12 → Fin 12 := ![1, 2, 0, 4, 5, 3, 8, 9, 10, 11, 6, 7]

theorem sigmaW_surj : ∀ c : Fin 12, ∃ c' : Fin 12, sigmaW c' = c := by decide

/-- The labels of the rotated configuration are the labels of `d₀` permuted by `sigmaW`. -/
theorem W_fdart_one {H : HK.HKData G} {d₀ : G.Dart} (hS : Conf H d₀) (c : Fin 12) :
    W H (H.ρ.fdart d₀ 1) c = W H d₀ (sigmaW c) := by
  fin_cases c
  · change H.ρ.fvert (H.ρ.fdart d₀ 1) 0 = H.ρ.fvert d₀ 1
    rw [fvert_fdart_one]
  · change H.ρ.fvert (H.ρ.fdart d₀ 1) 1 = H.ρ.fvert d₀ 2
    rw [fvert_fdart_one]
  · change H.ρ.fvert (H.ρ.fdart d₀ 1) 2 = H.ρ.fvert d₀ 0
    rw [fvert_fdart_one]
    exact fvert_three hS
  · change (H.ρ.spoke (H.ρ.fdart d₀ 1) 0).snd = (H.ρ.spoke d₀ 1).snd
    rw [spoke_fdart_one]
  · change (H.ρ.spoke (H.ρ.fdart d₀ 1) 1).snd = (H.ρ.spoke d₀ 2).snd
    rw [spoke_fdart_one]
  · change (H.ρ.spoke (H.ρ.fdart d₀ 1) 2).snd = (H.ρ.spoke d₀ 0).snd
    rw [spoke_fdart_one]
    exact congrArg (fun d : G.Dart => d.snd) (spoke_three hS)
  · change H.ρ.fvert (ed H (H.ρ.fdart d₀ 1) 0) 3 = H.ρ.fvert (ed H d₀ 1) 3
    rw [ed_fdart_one]
  · change H.ρ.fvert (ed H (H.ρ.fdart d₀ 1) 0) 4 = H.ρ.fvert (ed H d₀ 1) 4
    rw [ed_fdart_one]
  · change H.ρ.fvert (ed H (H.ρ.fdart d₀ 1) 1) 3 = H.ρ.fvert (ed H d₀ 2) 3
    rw [ed_fdart_one]
  · change H.ρ.fvert (ed H (H.ρ.fdart d₀ 1) 1) 4 = H.ρ.fvert (ed H d₀ 2) 4
    rw [ed_fdart_one]
  · change H.ρ.fvert (ed H (H.ρ.fdart d₀ 1) 2) 3 = H.ρ.fvert (ed H d₀ 0) 3
    rw [ed_fdart_one]
    exact congrArg (fun e : G.Dart => H.ρ.fvert e 3) (ed_add_three hS 0)
  · change H.ρ.fvert (ed H (H.ρ.fdart d₀ 1) 2) 4 = H.ρ.fvert (ed H d₀ 0) 4
    rw [ed_fdart_one]
    exact congrArg (fun e : G.Dart => H.ρ.fvert e 4) (ed_add_three hS 0)

end Erdos64.Planar.HK.S2
